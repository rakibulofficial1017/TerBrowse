"""Checks cache sizes, clearing, automatic trimming, about:cache and the command line.   Run:  python test_cache.py"""
import os, subprocess, sys, tempfile, textwrap, time, urllib.parse
from pathlib import Path
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import helper, router, cache, mail, live, youtube

ok = True
def check(name, cond, extra=""):
    global ok; ok &= bool(cond); print(("PASS " if cond else "FAIL ") + name + (f"   [{str(extra)[:300]}]" if extra and not cond else ""))

DAY = 86400
def age(path, days):
    t = time.time() - days * DAY
    os.utime(path, (t, t))

def make_profile():
    d = tempfile.mkdtemp()
    os.environ["TUIBROWSER_DOWNLOADS"] = os.path.join(d, "MyDownloads")
    os.makedirs(os.environ["TUIBROWSER_DOWNLOADS"])
    (Path(os.environ["TUIBROWSER_DOWNLOADS"]) / "keep-me.pdf").write_bytes(b"precious")
    profile = router.Profile(os.path.join(d, "profile"))
    media = profile.cache / "media"; (media / ".tmp").mkdir(parents=True)
    files = {"new.mp4": (1000, 0), "week.mp4": (2000, 10), "old.mp4": (4000, 40), "ancient.webm": (8000, 100)}
    for name, (size, days) in files.items():
        (media / name).write_bytes(b"x" * size); age(media / name, days)
    (media / "half.mp4.part").write_bytes(b"p" * 300)
    (media / ".tmp" / "yt_x.f137.mp4").write_bytes(b"t" * 700)
    (profile.dir / "error.log").write_text("boom\n" * 20)
    (profile.dir / "live-debug.log").write_text("details\n" * 10)
    (profile.dir / "localstorage").mkdir(exist_ok=True)
    (profile.dir / "localstorage" / "https_example.com.json").write_text('{"k": "v"}')
    profile.visit("https://example.com/", "Example"); profile.visit("https://example.org/", "Org")
    profile.toggle_bookmark("https://keep.example/", "Keep")
    return profile, d
def make_loader(profile):
    import http.cookiejar
    loader = router.Loader(profile)
    c = http.cookiejar.Cookie(0, "sid", "123", None, False, "example.com", True, False, "/", True, False, int(time.time()) + 3600, False, None, None, {})
    loader.jar.set_cookie(c); loader.save_cookies(True)
    return loader

# ===================================================================== sizes
profile, d = make_profile(); loader = make_loader(profile)
by = {e.kind: e for e in cache.info(profile, loader)}
check("media: the four videos, summed", by["media"].count == 4 and by["media"].size == 15000, (by["media"].count, by["media"].size))
check("partial: the .part file and the temp folder's file", by["partial"].count == 2 and by["partial"].size == 1000)
check("logs: both", by["logs"].count == 2 and by["logs"].size > 0)
check("storage, history, cookies", by["storage"].count == 1 and by["history"].count == 2 and by["cookies"].count == 1 and by["cookies"].size > 0)
check("session: nothing held yet", by["session"].count == 0)
check("sizes read well", cache.fmt_size(5) == "5 B" and cache.fmt_size(1536) == "1.5 KB" and cache.fmt_size(5 * 1024 * 1024) == "5.0 MB" and cache.fmt_size(3 * 1024 ** 3) == "3.0 GB")
check("table() lists every kind and what is never touched", all(k in cache.table(profile, loader) for k, _l, _d in cache.KINDS) and "keep-me" not in cache.table(profile) and "Never touched" in cache.table(profile))

# ===================================================================== clearing
rep = cache.clear(profile, ["media"], loader, older_than_days=30)
left = sorted(p.name for p in (profile.cache / "media").iterdir() if p.is_file())
check("older than 30 days: only the old ones go", "old.mp4" not in left and "ancient.webm" not in left and "new.mp4" in left and "week.mp4" in left, left)
check("...and the report counts them", rep.rows[0][1] == 2 and rep.rows[0][2] == 12000 and "2 items" in rep.sentence() and "11.7 KB" in rep.sentence(), rep.sentence())
rep = cache.clear(profile, ["media"], loader)
check("media: all the rest go", not any(p.suffix == ".mp4" and p.name != "half.mp4.part" for p in (profile.cache / "media").iterdir()) and rep.rows[0][1] == 2)
check("media: leaves everything else alone", (profile.cache / "media" / "half.mp4.part").exists() and (profile.dir / "error.log").exists() and profile.history and profile.bookmarks)
rep = cache.clear(profile, ["partial"], loader)
check("partial: the .part file and the temp folder", not (profile.cache / "media" / "half.mp4.part").exists() and not (profile.cache / "media" / ".tmp").exists() and rep.rows[0][1] == 2)
rep = cache.clear(profile, ["logs"], loader)
check("logs: both files", not (profile.dir / "error.log").exists() and not (profile.dir / "live-debug.log").exists() and rep.rows[0][1] == 2)
rep = cache.clear(profile, ["media"], loader)
check("clearing what is empty says so", "nothing" in rep.sentence())

# memory
mail.SESSION.user, mail.SESSION.password = "me@gmail.com", "pw"
live.register("https://x/live", hls="https://x/a.m3u8")
class Job:
    cancel = False; thread = None
job = Job(); youtube._JOBS["yt_abc"] = job
youtube._VERSION["v"] = "2026.01.01"
held = {e.kind: e for e in cache.info(profile, loader)}["session"]
check("session: shows what is held", held.count == 2 and "mail sign-in" in held.note and "1 live stream" in held.note, (held.count, held.note))
cache.clear(profile, ["session"], loader)
check("session: mail signed out, streams forgotten, background jobs cancelled, version forgotten",
      not mail.SESSION.signed_in and not live.REGISTRY and job.cancel and not youtube._JOBS and "v" not in youtube._VERSION)

# cookies, storage, history
cache.clear(profile, ["cookies"], loader)
check("cookies: the jar and its file are emptied", len(loader.jar) == 0 and "sid" not in (profile.dir / "cookies.lwp").read_text())
cache.clear(profile, ["storage"], loader)
check("storage: the files go", not list((profile.dir / "localstorage").glob("*.json")))
cache.clear(profile, ["history"], loader)
check("history: emptied in memory and on disk", profile.history == [] and (profile.dir / "history.json").read_text().strip() in ("[]", "[ ]"))
check("bookmarks and the Downloads folder were never touched", profile.bookmarks and (Path(os.environ["TUIBROWSER_DOWNLOADS"]) / "keep-me.pdf").read_bytes() == b"precious")

# groups
profile, d = make_profile(); loader = make_loader(profile)
check("group names expand", cache.expand(["cache"]) == ["media", "partial", "logs", "session"] and cache.expand(["data"]) == ["cookies", "storage", "history"] and cache.expand(["media", "cache"])[0] == "media" and len(cache.expand(["all"])) == 7 and cache.expand(["bogus"]) == [])
cache.clear(profile, ["cache"], loader)
check("'cache' clears videos, partials, logs, memory - not cookies, storage, history", not list((profile.cache / "media").glob("*.mp4")) and not (profile.dir / "error.log").exists() and len(loader.jar) == 1 and profile.history and list((profile.dir / "localstorage").glob("*.json")))
cache.clear(profile, ["data"], loader)
check("'data' clears cookies, storage, history", len(loader.jar) == 0 and profile.history == [] and not list((profile.dir / "localstorage").glob("*.json")))
profile, d = make_profile(); loader = make_loader(profile)
cache.clear(profile, ["all"], loader)
check("'all' clears everything but bookmarks and Downloads", not list((profile.cache / "media").glob("*.mp4")) and len(loader.jar) == 0 and profile.history == [] and profile.bookmarks and (Path(os.environ["TUIBROWSER_DOWNLOADS"]) / "keep-me.pdf").exists())

# a file in use (Windows won't delete a video that is playing)
profile, d = make_profile()
busy = profile.cache / "media" / "new.mp4"
real_unlink = Path.unlink
def picky(self, *a, **k):
    if self == busy: raise PermissionError("in use")
    return real_unlink(self, *a, **k)
Path.unlink = picky
try: rep = cache.clear(profile, ["media"])
finally: Path.unlink = real_unlink
check("a file in use is kept and reported, the rest are cleared", busy.exists() and rep.kept == 1 and "in use and kept" in rep.sentence() and not (profile.cache / "media" / "old.mp4").exists(), rep.sentence())

# ===================================================================== trimming itself
profile, d = make_profile()
folder = profile.cache / "media"
(folder / "half.mp4.part").write_bytes(b"p"); (folder / ".tmp" / "stale.bin").write_bytes(b"s")
age(folder / "half.mp4.part", 3); age(folder / ".tmp" / "stale.bin", 3)
(folder / "fresh.mp4.part").write_bytes(b"f")
freed = cache.prune_media_folder(folder, max_mb=0, max_days=30)
left = {p.name for p in folder.iterdir() if p.is_file()}
check("by age: older than 30 days go, newer stay", "old.mp4" not in left and "ancient.webm" not in left and "new.mp4" in left and "week.mp4" in left)
check("day-old unfinished downloads go, a fresh one stays", "half.mp4.part" not in left and not (folder / ".tmp" / "stale.bin").exists() and "fresh.mp4.part" in left)
check("it reports what it freed", freed >= 12000, freed)
profile, d = make_profile(); folder = profile.cache / "media"
cache.prune_media_folder(folder, max_mb=0.0065, max_days=0)          # ~6.8 KB: of 1000 + 2000 + 4000 + 8000, the least recently used go first
left = {p.name for p in folder.iterdir() if p.is_file() and p.suffix != ".part"}
check("by size: oldest first until it fits", left == {"new.mp4", "week.mp4"}, left)
profile, d = make_profile(); folder = profile.cache / "media"
cache.prune_media_folder(folder, max_mb=0.001, max_days=0, protect=(folder / "ancient.webm",))
left = {p.name for p in folder.iterdir() if p.is_file() and p.suffix != ".part"}
check("a protected file (just downloaded / playing) is never removed", "ancient.webm" in left and "old.mp4" not in left and "new.mp4" not in left, left)
profile, d = make_profile(); folder = profile.cache / "media"
cache.touch(folder / "ancient.webm")
cache.prune_media_folder(folder, max_mb=0.0095, max_days=0)
left = {p.name for p in folder.iterdir() if p.is_file() and p.suffix != ".part"}
check("using a file saves it: touched files are the last to be trimmed", "ancient.webm" in left and "old.mp4" not in left, left)
profile, d = make_profile(); folder = profile.cache / "media"
before = sorted(p.name for p in folder.iterdir())
cache.prune_media_folder(folder, max_mb=0, max_days=0)
check("0 and 0 mean no limits", sorted(p.name for p in folder.iterdir()) == before)
os.environ["TUIBROWSER_CACHE_DAYS"], os.environ["TUIBROWSER_CACHE_MB"] = "5", "0"
cache.prune(profile)
check("the environment sets the limits", not (folder / "week.mp4").exists() and (folder / "new.mp4").exists())
os.environ["TUIBROWSER_CACHE_DAYS"] = "junk"
check("a nonsense limit falls back to the default instead of crashing", cache._limits()[1] == cache.DEFAULT_DAYS)
del os.environ["TUIBROWSER_CACHE_DAYS"], os.environ["TUIBROWSER_CACHE_MB"]
check("a missing folder is fine", cache.prune_media_folder(Path(d) / "nope") == 0)

# ===================================================================== downloads use it
profile, d = make_profile(); loader = router.Loader(profile); folder = profile.cache / "media"
V = "https://www.youtube.com/watch?v=dQw4w9WgXcQ"
f = folder / "yt_dQw4w9WgXcQ.mp4"; f.write_bytes(b"video"); age(f, 20)
before = f.stat().st_mtime
check("a cache hit counts as use (its time moves up)", youtube.cached(loader, V) == str(f) and f.stat().st_mtime > before + 10 * DAY)
fake = os.path.join(d, "fake_ytdlp.py")
open(fake, "w").write(textwrap.dedent('''
    import sys
    a = sys.argv[1:]; out = a[a.index("-o") + 1]; folder = a[a.index("-P") + 1]
    print("[download] 100.0% of 1MiB"); open(folder + "/" + out.replace("%(ext)s", "mp4"), "w").write("data")
'''))
calls = []
real_prune = cache.prune_media_folder
cache.prune_media_folder = lambda folder, **kw: calls.append((str(folder), [str(p) for p in kw.get("protect", ())])) or 0
youtube._ytdlp_commands = lambda: [[sys.executable, fake]]
path = youtube.download(loader, "https://www.youtube.com/watch?v=aaaaaaaaaaa")
check("a finished video download trims the cache, protecting the new file", calls and calls[0][0] == str(folder) and calls[0][1] == [path], calls)
cache.prune_media_folder = real_prune
class Resp:
    def __init__(self): self.headers = {"Content-Length": "6"}; self.status = 200; self._d = [b"abc", b"def", b""]
    def read(self, n=-1): return self._d.pop(0)
    def __enter__(self): return self
    def __exit__(self, *a): return False
loader._open = lambda *a, **k: Resp()
cache.prune_media_folder = lambda folder, **kw: calls.append(("generic", [str(p) for p in kw.get("protect", ())])) or 0
del calls[:]
got = loader.fetch_media("https://cdn.example/clip.mp4")
check("a plain media download trims the cache too", calls and calls[0][0] == "generic" and calls[0][1] == [got] and Path(got).read_bytes() == b"abcdef", calls)
age(Path(got), 15); t0 = Path(got).stat().st_mtime
loader._open = lambda *a, **k: (_ for _ in ()).throw(AssertionError("must not download twice"))
check("...and a repeat is served from the cache and counts as use", loader.fetch_media("https://cdn.example/clip.mp4") == got and Path(got).stat().st_mtime > t0 + 10 * DAY)
cache.prune_media_folder = real_prune

# ===================================================================== about:cache
profile, d = make_profile(); loader = make_loader(profile)
res = loader.load("about:cache")
h = res.html
check("page: title, location, total, safe-folders note", res.title == "Cache" and str(profile.dir) in h and "never touched" in h and "MyDownloads" in h)
check("page: every kind with its size and a Clear link", all(f'about:cache?clear={k}' in h for k, _l, _d in cache.KINDS) and "14.6 KB" in h and "4 items" in h)
check("page: older-than option for videos", "about:cache?clear=media&amp;older=7" in h)
check("page: the three bulk links", "about:cache?clear=cache" in h and "about:cache?confirm=data" in h and "about:cache?confirm=all" in h)
check("page: says how it trims itself and how to change it", "TUIBROWSER_CACHE_MB" in h and "2048 MB" in h and "30 days" in h)
helper.STYLES.clear(); helper.set_viewport(110, 50)
t = "\n".join(helper.visible(l).rstrip() for l in str(helper.parse_html_to_terminal(h)).split("\n"))
check("page: draws readably", "Cache and stored data" in t.title() or "CACHE AND STORED DATA" in t.upper(), t[:300])
res = loader.load("about:cache?clear=partial")
check("clearing redirects back (so reload doesn't clear again)", res.redirect == "about:cache" and not (profile.cache / "media" / ".tmp").exists())
page = loader.load("about:cache").html
check("the next view says what was cleared, once", "Cleared unfinished downloads: 2 items" in page and "Cleared" not in loader.load("about:cache").html)
res = loader.load("about:cache?clear=media&older=30")
loader.load("about:cache"); 
check("older than N days from the page", not (profile.cache / "media" / "old.mp4").exists() and (profile.cache / "media" / "week.mp4").exists())
res = loader.load("about:cache?clear=cookies")
check("cookies can't be cleared by a bare link: a confirmation comes first", res.redirect == "about:cache?confirm=cookies" and len(loader.jar) == 1)
conf = loader.load("about:cache?confirm=cookies")
check("the confirmation says what it means", "Clear this?" in conf.html and "signs you out" in conf.html.lower() or "Signs you out" in conf.html or "signed out" in conf.html.lower(), conf.html[:400])
check("...and offers yes / no", "clear=cookies&amp;yes=1" in conf.html and "No, go back" in conf.html)
res = loader.load("about:cache?clear=cookies&yes=1")
check("confirming clears them", res.redirect == "about:cache" and len(loader.jar) == 0)
conf = loader.load("about:cache?confirm=all")
check("'everything' confirmation lists every kind but promises bookmarks and Downloads stay", all(l in conf.html for _k, l, _d in cache.KINDS) and "Bookmarks and your Downloads folder are not touched" in conf.html)
loader.load("about:cache?clear=all&yes=1")
check("confirmed 'everything'", profile.history == [] and not list((profile.cache / "media").glob("*.*")) and profile.bookmarks and (Path(os.environ["TUIBROWSER_DOWNLOADS"]) / "keep-me.pdf").exists())
check("the home page and help link to it", "about:cache" in loader.load("about:home").html and "about:cache" in loader.load("about:help").html and "--clear-cache" in loader.load("about:help").html)

# ===================================================================== the command line
def run_cli(*args, home, stdin=""):
    env = dict(os.environ, TUIBROWSER_HOME=home)
    return subprocess.run([sys.executable, os.path.join(os.path.dirname(os.path.abspath(__file__)), "main.py"), *args], capture_output=True, text=True, env=env, input=stdin, timeout=60)
profile, d = make_profile(); home = str(profile.dir)
r = run_cli("--cache", home=home)
check("--cache prints the table", r.returncode == 0 and "media" in r.stdout and "Downloaded videos and audio" in r.stdout and "Never touched" in r.stdout, r.stdout + r.stderr)
r = run_cli("--clear-cache", "media", "--older-than", "30", home=home)
check("--clear-cache media --older-than 30", r.returncode == 0 and "Cleared" in r.stdout and not (profile.cache / "media" / "old.mp4").exists() and (profile.cache / "media" / "week.mp4").exists(), r.stdout + r.stderr)
r = run_cli("--clear-cache", home=home)
check("--clear-cache alone clears the cache group", r.returncode == 0 and not list((profile.cache / "media").glob("*.mp4")) and not (profile.dir / "error.log").exists())
r = run_cli("--clear-cache", "history", home=home)
check("history needs a yes: with none given nothing is cleared", r.returncode == 1 and "Nothing cleared" in r.stdout and (profile.dir / "history.json").read_text().strip() not in ("[]",))
r = run_cli("--clear-cache", "history", home=home, stdin="y\n")
check("...and with y it is", r.returncode == 0 and (profile.dir / "history.json").read_text().strip() in ("[]", "[ ]"), r.stdout)
r = run_cli("--clear-cache", "all", "--yes", home=home)
check("--yes skips the question; bookmarks survive", r.returncode == 0 and profile.bookmarks and (profile.dir / "bookmarks.json").read_text().count("keep.example") == 1, r.stdout + r.stderr)
r = run_cli("--clear-cache", "bogus", home=home)
check("an unknown name is refused and the choices are listed", r.returncode == 2 and "Unknown: bogus" in r.stdout and "media" in r.stdout and "all" in r.stdout)
r = run_cli("--clear-cache", "media", "--older-than", "soon", home=home)
check("a bad --older-than is refused", r.returncode == 2 and "number of days" in r.stdout)
print("\nALL PASSED" if ok else "\nSOME FAILED"); sys.exit(0 if ok else 1)
