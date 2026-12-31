"""What this browser keeps on disk, how big it is, and how to clear it.

    about:cache                          sizes and a Clear link for each kind of data
    python main.py --cache               the same table in the terminal
    python main.py --clear-cache [WHAT]  clear from the command line (WHAT: media partial logs session cookies storage history,
                                         or the groups  cache = media partial logs session   data = cookies storage history   all)

Kinds of data
    media    videos and audio fetched to play them (the big one: it can grow to gigabytes)
    partial  downloads that were stopped half way
    logs     error.log and the live-stream debug log
    session  things held in memory: the mail sign-in, the list of live streams, background downloads
    cookies  sign-ins on websites          storage  what pages saved with localStorage          history  pages visited
Never touched: bookmarks, and your Downloads folder (files you saved, mail attachments).

The video cache also looks after itself: at start-up and after each download it removes files older than
TUIBROWSER_CACHE_DAYS (default 30; 0 = never) and then the oldest ones until it is under TUIBROWSER_CACHE_MB (default 2048; 0 = no limit).
"""
import os
import shutil
import tempfile
import time
import urllib.parse
from pathlib import Path

DEFAULT_MB = 2048
DEFAULT_DAYS = 30
PARTIAL_SUFFIXES = (".part", ".ytdl", ".temp")

KINDS = (
    ("media", "Downloaded videos and audio", "Kept so a video you watched can start at once and be skipped through. Clearing them only means they are downloaded again."),
    ("partial", "Unfinished downloads", "Left behind when a download was cancelled or failed."),
    ("logs", "Logs", "error.log and the live-stream debug log: useful when something doesn't play, otherwise safe to delete."),
    ("session", "Memory", "The mail sign-in, the list of live streams and background downloads. Clearing signs you out of mail."),
    ("cookies", "Cookies", "What keeps you signed in to websites. Clearing them signs you out everywhere."),
    ("storage", "Site storage", "What pages saved with localStorage (settings, drafts, offline data)."),
    ("history", "History", "The pages you visited (the address bar suggests from it)."),
)
GROUPS = {"cache": ("media", "partial", "logs", "session"), "data": ("cookies", "storage", "history"),
          "all": ("media", "partial", "logs", "session", "cookies", "storage", "history")}
NEEDS_CONFIRMING = {"cookies", "storage", "history", "data", "all"}


def fmt_size(n):
    n = float(n)
    for unit in ("B", "KB", "MB", "GB"):
        if n < 1024 or unit == "GB":
            return f"{int(n)} B" if unit == "B" else f"{n:.1f} {unit}"
        n /= 1024
    return f"{n:.1f} GB"


def _limits():
    def number(name, default):
        try:
            return float(os.environ.get(name, default))
        except ValueError:
            return float(default)
    return number("TUIBROWSER_CACHE_MB", DEFAULT_MB), number("TUIBROWSER_CACHE_DAYS", DEFAULT_DAYS)


def media_folder(profile):
    return Path(profile.cache) / "media"


def touch(path):
    """Note that a cached file was just used (so the oldest-unused ones are removed first)."""
    try:
        os.utime(path, None)
    except OSError:
        pass


def _is_partial(p):
    return p.suffix in PARTIAL_SUFFIXES


def _media_files(profile):
    folder = media_folder(profile)
    try:
        return [p for p in folder.iterdir() if p.is_file() and not _is_partial(p)]
    except OSError:
        return []


def _partial_files(profile):
    folder = media_folder(profile)
    out = []
    try:
        out += [p for p in folder.iterdir() if p.is_file() and _is_partial(p)]
        tmp = folder / ".tmp"
        if tmp.is_dir():
            out += [p for p in tmp.rglob("*") if p.is_file()]
    except OSError:
        pass
    return out


def _log_files(profile):
    paths = [Path(profile.dir) / "error.log", Path(profile.dir) / "live-debug.log", Path(tempfile.gettempdir()) / "tuibrowser-live.log"]
    return [p for p in paths if p.is_file()]


def _size(p):
    try:
        return p.stat().st_size
    except OSError:
        return 0


def _storage_files(profile):
    folder = Path(profile.dir) / "localstorage"
    try:
        return [p for p in folder.glob("*.json")] if folder.is_dir() else []
    except OSError:
        return []


def _session_items():
    """How many things are held in memory (and what they are, for the page)."""
    items = []
    try:
        import mail
        if mail.SESSION.signed_in:
            items.append("mail sign-in")
    except Exception:
        pass
    try:
        import live
        if live.REGISTRY:
            items.append(f"{len(live.REGISTRY)} live stream{'s' if len(live.REGISTRY) != 1 else ''}")
    except Exception:
        pass
    try:
        import youtube
        running = [j for j in youtube._JOBS.values() if j.thread is not None and j.thread.is_alive()]
        if running:
            items.append(f"{len(running)} background download{'s' if len(running) != 1 else ''}")
    except Exception:
        pass
    return items


class Entry:
    def __init__(self, kind, label, desc, size, count, note=""):
        self.kind, self.label, self.desc, self.size, self.count, self.note = kind, label, desc, size, count, note


def info(profile, loader=None):
    """[Entry] for every kind of data."""
    by_kind = {k: (label, desc) for k, label, desc in KINDS}
    out = []
    media = _media_files(profile)
    out.append(Entry("media", *by_kind["media"], sum(map(_size, media)), len(media)))
    partial = _partial_files(profile)
    out.append(Entry("partial", *by_kind["partial"], sum(map(_size, partial)), len(partial)))
    logs = _log_files(profile)
    out.append(Entry("logs", *by_kind["logs"], sum(map(_size, logs)), len(logs)))
    held = _session_items()
    out.append(Entry("session", *by_kind["session"], 0, len(held), ", ".join(held)))
    cookie_file = Path(profile.dir) / "cookies.lwp"
    try:
        n_cookies = len(loader.jar) if loader is not None else 0
    except Exception:
        n_cookies = 0
    out.append(Entry("cookies", *by_kind["cookies"], _size(cookie_file) if cookie_file.is_file() else 0, n_cookies))
    storage = _storage_files(profile)
    out.append(Entry("storage", *by_kind["storage"], sum(map(_size, storage)), len(storage)))
    history_file = Path(profile.dir) / "history.json"
    out.append(Entry("history", *by_kind["history"], _size(history_file) if history_file.is_file() else 0, len(getattr(profile, "history", []))))
    return out


# ---------------------------------------------------------------------------------------------- clearing
class Report:
    def __init__(self):
        self.rows = []                      # (kind, files removed, bytes freed, files kept because they are in use)

    def add(self, kind, removed, freed, kept=0):
        self.rows.append((kind, removed, freed, kept))

    @property
    def freed(self):
        return sum(r[2] for r in self.rows)

    @property
    def kept(self):
        return sum(r[3] for r in self.rows)

    def sentence(self):
        parts = []
        for kind, removed, freed, kept in self.rows:
            label = dict((k, l) for k, l, _d in KINDS)[kind].lower()
            if removed or freed:
                parts.append(f"{label}: {removed} item{'s' if removed != 1 else ''}, {fmt_size(freed)}")
        text = "Cleared " + ("; ".join(parts) if parts else "nothing (it was already empty)") + "."
        if self.kept:
            text += f" {self.kept} file{'s were' if self.kept != 1 else ' was'} in use and kept (close the video and try again)."
        return text


def _remove_file(path):
    """(removed?, bytes)"""
    size = _size(path)
    try:
        path.unlink()
        return True, size
    except FileNotFoundError:
        return False, 0
    except OSError:
        return False, -1                    # in use (Windows), or not allowed


def _remove_all(paths):
    removed = freed = kept = 0
    for p in paths:
        ok, size = _remove_file(p)
        if ok:
            removed += 1
            freed += size
        elif size == -1:
            kept += 1
    return removed, freed, kept


def _stop_background_downloads():
    try:
        import youtube
        for job in youtube._JOBS.values():
            job.cancel = True
        for job in list(youtube._JOBS.values()):
            if job.thread is not None and job.thread.is_alive():
                job.thread.join(2)
        youtube._JOBS.clear()
    except Exception:
        pass


def expand(names):
    """Group names ('cache', 'data', 'all') and kind names to a list of kinds, in a sensible order, no duplicates."""
    out = []
    for name in names:
        for k in GROUPS.get(name, (name,)):
            if k in dict((k2, 0) for k2, _l, _d in KINDS) and k not in out:
                out.append(k)
    return out


def clear(profile, names, loader=None, older_than_days=None):
    """Clear the named kinds (or groups). Returns a Report. `older_than_days` limits 'media' to files not used for that long."""
    report = Report()
    kinds = expand(names if not isinstance(names, str) else [names])
    if "media" in kinds or "partial" in kinds:
        _stop_background_downloads()
    for kind in kinds:
        if kind == "media":
            files = _media_files(profile)
            if older_than_days:
                cutoff = time.time() - float(older_than_days) * 86400
                files = [p for p in files if _mtime(p) < cutoff]
            report.add(kind, *_remove_all(files))
        elif kind == "partial":
            removed, freed, kept = _remove_all(_partial_files(profile))
            tmp = media_folder(profile) / ".tmp"
            if tmp.is_dir():
                shutil.rmtree(tmp, ignore_errors=True)
            report.add(kind, removed, freed, kept)
        elif kind == "logs":
            report.add(kind, *_remove_all(_log_files(profile)))
        elif kind == "session":
            held = len(_session_items())
            _clear_memory()
            report.add(kind, held, 0)
        elif kind == "cookies":
            n = 0
            if loader is not None:
                try:
                    n = len(loader.jar)
                    loader.jar.clear()
                    loader.save_cookies(True)
                except Exception:
                    pass
            f = Path(profile.dir) / "cookies.lwp"
            if f.is_file():
                if loader is None:
                    ok, size = _remove_file(f)
                    report.add(kind, 1 if ok else 0, size if ok else 0)
                else:
                    report.add(kind, n, _size(f))
            else:
                report.add(kind, n, 0)
        elif kind == "storage":
            files = _storage_files(profile)
            size = sum(map(_size, files))
            profile.clear_storage("all")
            report.add(kind, len(files), size)
        elif kind == "history":
            n = len(getattr(profile, "history", []))
            profile.clear_history()
            report.add(kind, n, 0)
    return report


def _mtime(p):
    try:
        return p.stat().st_mtime
    except OSError:
        return time.time()


def _clear_memory():
    try:
        import mail
        try:
            if mail.SESSION.imap is not None:
                mail.SESSION.imap.logout()
        except Exception:
            pass
        mail.SESSION.reset()
    except Exception:
        pass
    try:
        import live
        live.REGISTRY.clear()
    except Exception:
        pass
    try:
        import youtube
        youtube._VERSION.clear()
        youtube._GOOD_ATTEMPT[0] = 0
    except Exception:
        pass
    _stop_background_downloads()


# ---------------------------------------------------------------------------------------------- looking after itself
def prune_media_folder(folder, max_mb=None, max_days=None, protect=()):
    """Remove cached media older than the age limit, then the least recently used until under the size limit. Never raises.
    Returns the bytes freed. `protect` are paths that must stay (what was just downloaded or is playing)."""
    try:
        default_mb, default_days = _limits()
        max_mb = default_mb if max_mb is None else max_mb
        max_days = default_days if max_days is None else max_days
        folder = Path(folder)
        if not folder.is_dir():
            return 0
        keep = {Path(p).resolve() for p in protect}
        freed = 0
        now = time.time()
        stale = [p for p in folder.iterdir() if p.is_file() and _is_partial(p) and now - _mtime(p) > 86400]     # a day-old unfinished download is dead
        tmp = folder / ".tmp"
        if tmp.is_dir():
            stale += [p for p in tmp.rglob("*") if p.is_file() and now - _mtime(p) > 86400]
        for p in stale:
            ok, size = _remove_file(p)
            freed += size if ok else 0
        files = [p for p in folder.iterdir() if p.is_file() and not _is_partial(p) and p.resolve() not in keep]
        if max_days:
            for p in [p for p in files if now - _mtime(p) > max_days * 86400]:
                ok, size = _remove_file(p)
                if ok:
                    freed += size
                    files.remove(p)
        if max_mb:
            limit = max_mb * 1024 * 1024
            held = sum(_size(p) for p in files) + sum(_size(p) for p in folder.iterdir() if p.is_file() and not _is_partial(p) and p.resolve() in keep)
            for p in sorted(files, key=_mtime):                        # least recently used first
                if held <= limit:
                    break
                ok, size = _remove_file(p)
                if ok:
                    held -= size
                    freed += size
        return freed
    except Exception:
        return 0


def prune(profile, protect=()):
    return prune_media_folder(media_folder(profile), protect=protect)


# ---------------------------------------------------------------------------------------------- the about:cache page
_NOTE = [""]


def _e(text):
    import html
    return html.escape(str(text), quote=True)


def page(loader, url, query):
    """The router's entry for about:cache. `query` is urllib's parse_qs of the address."""
    import router
    profile = loader.profile
    q = {k: v[0] for k, v in query.items()}
    what = q.get("clear")
    if what:
        names = what.split(",")
        if (set(names) & NEEDS_CONFIRMING) and q.get("yes") != "1":
            return router.Resource(url, redirect="about:cache?confirm=" + urllib.parse.quote(what))
        days = q.get("older")
        report = clear(profile, names, loader, float(days) if days and days.replace(".", "", 1).isdigit() else None)
        _NOTE[0] = report.sentence()
        return router.Resource(url, redirect="about:cache")
    if q.get("confirm"):
        names = q["confirm"].split(",")
        kinds = expand(names)
        labels = dict((k, (l, d)) for k, l, d in KINDS)
        items = "".join(f"<li><b>{_e(labels[k][0])}</b>: {_e(labels[k][1])}</li>" for k in kinds)
        body = ("<h1>Clear this?</h1><ul>" + items + "</ul>"
                '<p class="dim">Bookmarks and your Downloads folder are not touched.</p>'
                f'<p><a href="about:cache?clear={urllib.parse.quote(q["confirm"])}&amp;yes=1">[Yes, clear it]</a> | <a href="about:cache">[No, go back]</a></p>')
        return router.Resource(url, router._page("Clear this?", body), "Clear this?")
    entries = info(profile, loader)
    mb, days = _limits()
    rows = []
    for e in entries:
        size = fmt_size(e.size) if e.size else ("in memory" if e.kind == "session" else "empty")
        count = f"{e.count} item{'s' if e.count != 1 else ''}" if e.count else ""
        extra = f" ({_e(e.note)})" if e.note else ""
        links = f'<a href="about:cache?clear={e.kind}">[clear]</a>'
        if e.kind == "media" and e.count:
            links += f' <a href="about:cache?clear=media&amp;older=7">[clear older than 7 days]</a>'
        rows.append(f"<li><h3>{_e(e.label)} <span class=dim>- {size}{', ' + count if count else ''}{extra}</span></h3>"
                    f"<p class=dim>{_e(e.desc)}</p><p>{links}</p></li>")
    flash = f'<p style="color: lightgreen">{_e(_NOTE[0])}</p>' if _NOTE[0] else ""
    _NOTE[0] = ""
    total = sum(e.size for e in entries)
    body = ("<h1>Cache and stored data</h1>" + flash +
            f"<p class=dim>{_e(profile.dir)} - {fmt_size(total)} in all. Bookmarks and your Downloads folder ({_e(profile.downloads)}) are never touched.</p>"
            "<p><a href=\"about:cache?clear=cache\">[Clear the cache: videos, unfinished downloads, logs, memory]</a><br>"
            "<a href=\"about:cache?confirm=data\">[Clear cookies, site storage and history]</a><br>"
            "<a href=\"about:cache?confirm=all\">[Clear everything]</a></p>"
            f"<ul>{''.join(rows)}</ul>"
            "<p class=dim>The video cache keeps itself tidy: "
            + (f"files unused for {int(days)} days are removed" if days else "files are not removed for age")
            + (f", then the oldest until it is under {int(mb)} MB. " if mb else ", and there is no size limit. ")
            + "Change that with TUIBROWSER_CACHE_DAYS and TUIBROWSER_CACHE_MB (0 = no limit).</p>"
            '<p><a href="about:cookies">cookies in detail</a> | <a href="about:storage">site storage in detail</a> | <a href="about:history">history</a> | <a href="about:home">home</a></p>')
    return router.Resource(url, router._page("Cache", body), "Cache")


# ---------------------------------------------------------------------------------------------- the command line
def table(profile, loader=None):
    lines = [f"{profile.dir}", ""]
    for e in info(profile, loader):
        size = fmt_size(e.size) if e.size else ("memory" if e.kind == "session" else "-")
        lines.append(f"  {e.kind:8s} {e.label:30s} {size:>10s}  {e.count} item{'s' if e.count != 1 else ''}" + (f" ({e.note})" if e.note else ""))
    lines += ["", f"  Never touched: bookmarks, and {profile.downloads}"]
    return "\n".join(lines)


def cli(argv, profile=None):
    """--cache  /  --clear-cache [WHAT ...] [--older-than DAYS] [--yes]. Returns an exit code."""
    import router
    profile = profile or router.Profile()
    if "--clear-cache" not in argv:
        print(table(profile))
        return 0
    rest = argv[argv.index("--clear-cache") + 1:]
    days = None
    names = []
    i = 0
    while i < len(rest):
        if rest[i] == "--older-than" and i + 1 < len(rest):
            try:
                days = float(rest[i + 1])
            except ValueError:
                print("--older-than needs a number of days")
                return 2
            i += 2
            continue
        if rest[i].startswith("--"):
            i += 1
            continue
        names.append(rest[i])
        i += 1
    names = names or ["cache"]
    unknown = [n for n in names if n not in GROUPS and n not in dict((k, 0) for k, _l, _d in KINDS)]
    if unknown:
        print(f"Unknown: {', '.join(unknown)}. Choose from: " + ", ".join(list(dict((k, 0) for k, _l, _d in KINDS)) + list(GROUPS)))
        return 2
    if set(names) & NEEDS_CONFIRMING and "--yes" not in rest:
        print("This signs you out of websites and/or forgets your history: " + ", ".join(expand(names)))
        try:
            answer = input("Type y to go on: ")
        except EOFError:                                      # no keyboard (a script): don't guess
            answer = ""
        if answer.strip().lower() not in ("y", "yes"):
            print("Nothing cleared.")
            return 1
    print(clear(profile, names, None, days).sentence())
    return 0
