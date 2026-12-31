"""Google's apps, as pages a terminal can read (used by sites.py). Mail is separate: see mail.py (about:mail).

Google's own pages are JavaScript apps, mostly behind a sign-in. What works without either:

    Docs, Sheets, Slides   anything shared as "anyone with the link" (or published): read through Google's export addresses.
                           Documents that need a sign-in say so; there is no way around that from here.
    Drive                  a shared file (image / video / audio / anything: shown or offered for download) and shared folders (listed)
    Calendar               any iCal feed: your calendar's "secret address in iCal format" (Settings > Integrate calendar) or a
                           public calendar. Recurring events are expanded. Paste the address into calendar.google.com's box here.
    Translate              translate.google.com/?sl=auto&tl=fr&text=... through Google's public translation endpoint
    News                   news.google.com, its sections, topics and search, read from its RSS feeds

Not possible here: Maps, Photos, Keep, Meet, Forms (they need a full browser), and anything private without a sign-in.
These pages use Google's export / feed / translation addresses, which Google can change; if one stops working the page says so.
"""
import base64
import csv
import datetime as dt
import html as _html
import io
import json
import re
import urllib.parse
import xml.etree.ElementTree as ET

HOSTS = {"docs.google.com", "drive.google.com", "calendar.google.com", "translate.google.com", "news.google.com", "sheets.google.com",
         "slides.google.com", "translate.google.co.uk"}
MAX_ROWS, MAX_COLS = 300, 26
MAX_BYTES = 6_000_000

CSS = """<style>
html { color: #e6e6e6; }
h1 { color: cyan; } h2 { color: gold; } h3 { color: lightblue; }
a { color: #7fb4ff; }
.dim { color: gray; } .bad { color: red; font-weight: bold; } .good { color: lightgreen; } .tag { color: orange; } .now { color: lightgreen; font-weight: bold; }
table { border: 1px solid gray; } th { color: gold; }
input { color: white; background: #3b4261; width: 50; } textarea { color: white; background: #3b4261; } select { color: white; background: #3b4261; }
button { color: black; background: lightgreen; font-weight: bold; }
</style>"""


def _e(text):
    return _html.escape(str(text if text is not None else ""), quote=True)


def _page(title, body):
    return f"<!DOCTYPE html><html><head><title>{_e(title)}</title>{CSS}</head><body>{body}</body></html>"


def _resource(url, title, body):
    import router
    return router.Resource(url, _page(title, body), title)


def _get(loader, url, headers=None, timeout=30):
    """(status, final address, response headers, body bytes) - never raises for an HTTP error status."""
    resp = loader._open(url, "GET", None, headers or {}, None, "document", timeout=timeout)
    with resp:
        status = getattr(resp, "status", None) or resp.code
        final = resp.geturl()
        head = getattr(resp, "headers", {}) or {}
        body = loader._read(resp)
    body = body if isinstance(body, (bytes, bytearray)) else str(body).encode()
    return status, final, head, bytes(body[:MAX_BYTES])


def _text(body):
    return body.decode("utf-8", "replace")


PRIVATE = ("This one isn't shared with 'anyone with the link', so Google wants a sign-in, which this browser can't do. "
           "Ask the owner to share it by link (Share > Anyone with the link), or open it in a normal browser.")


def _needs_sign_in(status, final, body_text=""):
    host = urllib.parse.urlsplit(final or "").hostname or ""
    return status in (401, 403, 404) or host.startswith("accounts.google.") or "ServiceLogin" in (final or "") or (
        status == 200 and "accounts.google.com/ServiceLogin" in body_text[:4000])


# ---------------------------------------------------------------------------------------------- Docs / Sheets / Slides
def _doc_id(path):
    m = re.search(r"/d/(?:e/)?([\w-]{15,})", path)
    return m.group(1) if m else None


def _unwrap_google_links(markup):
    """Links in an exported document go through google.com/url?q=...: use the real address."""
    return re.sub(r'https://www\.google\.com/url\?q=([^&"\']+)[^"\']*', lambda m: urllib.parse.unquote(m.group(1)), markup)


def _clean_markup(markup):
    import mail
    return mail.sanitize_html(_unwrap_google_links(markup), images=True)[0]


def _title_of(markup, default):
    m = re.search(r"<title>(.*?)</title>", markup, re.S | re.I)
    t = _html.unescape(m.group(1)).strip() if m else ""
    return re.sub(r"\s*-\s*Google (Docs|Sheets|Slides)$", "", t) or default


def _doc(loader, url, parts):
    doc_id = _doc_id(parts.path)
    if not doc_id:
        return None
    published = "/d/e/" in parts.path
    src = (f"https://docs.google.com/document/d/e/{doc_id}/pub" if published else f"https://docs.google.com/document/d/{doc_id}/export?format=html")
    status, final, _h, body = _get(loader, src)
    text = _text(body)
    if _needs_sign_in(status, final, text) or not text.strip():
        return _resource(url, "Google Docs", f'<h1>Google Docs</h1><p class="bad">{_e(PRIVATE)}</p>')
    title = _title_of(text, "Document")
    inner = _clean_markup(text)
    base = f"https://docs.google.com/document/d/{doc_id}"
    foot = "" if published else (f'<hr><p class="dim">Download: <a href="{base}/export?format=pdf">PDF</a> | <a href="{base}/export?format=docx">Word</a> | '
                                 f'<a href="{base}/export?format=txt">text</a></p>')
    return _resource(url, title, f"<h1>{_e(title)}</h1>" + inner + foot)


def parse_csv(text):
    rows = list(csv.reader(io.StringIO(text)))
    while rows and not any(c.strip() for c in rows[-1]):
        rows.pop()
    width = max((len(r) for r in rows), default=0)
    while width and not any((r[width - 1].strip() if len(r) >= width else "") for r in rows):
        width -= 1
    return [r[:width] + [""] * (width - len(r[:width])) for r in rows]


def sheet_tabs(markup):
    """[(gid, name)] from a spreadsheet's htmlview page (best effort: it only exists for shared sheets)."""
    return [(g, _html.unescape(re.sub(r"<[^>]+>", "", n)).strip())
            for g, n in re.findall(r'sheet-button-(\d+)"[^>]*>(.*?)</li>', markup, re.S)][:40]


def render_sheet(title, rows, tabs, gid, base):
    out = f"<h1>{_e(title)}</h1>"
    if tabs:
        out += '<p class="dim">Sheets: ' + " | ".join(
            (f"<b>{_e(n)}</b>" if str(g) == str(gid) else f'<a href="{_e(base)}?gid={g}">{_e(n)}</a>') for g, n in tabs) + "</p>"
    if not rows:
        return out + '<p class="dim">This sheet is empty.</p>'
    shown = [r[:MAX_COLS] for r in rows[:MAX_ROWS]]
    head, body = shown[0], shown[1:]
    out += "<table><tr>" + "".join(f"<th>{_e(c)}</th>" for c in head) + "</tr>"
    out += "".join("<tr>" + "".join(f"<td>{_e(c)}</td>" for c in r) + "</tr>" for r in body) + "</table>"
    notes = []
    if len(rows) > MAX_ROWS:
        notes.append(f"{len(rows) - MAX_ROWS:,} more rows")
    if len(rows[0]) > MAX_COLS:
        notes.append(f"{len(rows[0]) - MAX_COLS} more columns")
    if notes:
        out += f'<p class="dim">Not shown: {", ".join(notes)}. <a href="{_e(base)}/export?format=csv{"&amp;gid=" + str(gid) if gid else ""}">Download the whole sheet (CSV)</a></p>'
    return out


def _sheet(loader, url, parts):
    doc_id = _doc_id(parts.path)
    if not doc_id:
        return None
    q = urllib.parse.parse_qs(parts.query)
    gid = (q.get("gid") or [""])[0]
    base = f"https://docs.google.com/spreadsheets/d/{doc_id}"
    src = f"{base}/export?format=csv" + (f"&gid={urllib.parse.quote(gid)}" if gid else "")
    status, final, _h, body = _get(loader, src)
    text = _text(body)
    if _needs_sign_in(status, final, text) or (status == 200 and text.lstrip().lower().startswith("<!doctype html")):
        return _resource(url, "Google Sheets", f'<h1>Google Sheets</h1><p class="bad">{_e(PRIVATE)}</p>')
    title, tabs = "Spreadsheet", []
    try:
        s2, _f2, _h2, view = _get(loader, f"{base}/htmlview", timeout=15)
        if s2 == 200:
            view_text = _text(view)
            title, tabs = _title_of(view_text, title), sheet_tabs(view_text)
    except Exception:
        pass
    return _resource(url, title, render_sheet(title, parse_csv(text), tabs, gid, base + "/edit") +
                     f'<hr><p class="dim">Download: <a href="{base}/export?format=xlsx">Excel</a> | <a href="{base}/export?format=pdf">PDF</a></p>')


def _slides(loader, url, parts):
    doc_id = _doc_id(parts.path)
    if not doc_id:
        return None
    base = f"https://docs.google.com/presentation/d/{doc_id}"
    text = ""
    for src in (f"{base}/export/txt", f"{base}/export?format=txt"):
        status, final, _h, body = _get(loader, src)
        text = _text(body)
        if status == 200 and not _needs_sign_in(status, final, text) and not text.lstrip().lower().startswith("<!doctype"):
            break
        text = ""
    if not text.strip():
        return _resource(url, "Google Slides", f'<h1>Google Slides</h1><p class="bad">{_e(PRIVATE)}</p>')
    blocks = [b.strip() for b in re.split(r"\n\s*\n", text.replace("\r\n", "\n")) if b.strip()]
    body = "".join("<p>" + "<br>".join(_e(ln) for ln in b.split("\n")) + "</p>" for b in blocks)
    return _resource(url, "Google Slides", "<h1>Presentation text</h1>"
                     '<p class="dim">Only the text of the slides is shown (no pictures or layout).</p>' + body +
                     f'<hr><p class="dim">Download: <a href="{base}/export/pptx">PowerPoint</a> | <a href="{base}/export/pdf">PDF</a></p>')


# ---------------------------------------------------------------------------------------------- Drive
def _drive_file(loader, url, file_id):
    direct = f"https://drive.usercontent.google.com/download?id={urllib.parse.quote(file_id)}&export=download&confirm=t"
    try:
        resp = loader._open(direct, "GET", None, {}, None, "document", timeout=30)
        with resp:
            status = getattr(resp, "status", None) or resp.code
            head = getattr(resp, "headers", {}) or {}
            ctype = (head.get("Content-Type") or "").split(";")[0].strip().lower()
            disp = head.get("Content-Disposition") or ""
            size = head.get("Content-Length") or ""
    except Exception as exc:
        return _resource(url, "Google Drive", f'<h1>Google Drive</h1><p class="bad">Could not reach Google Drive: {_e(exc)}</p>')
    if status != 200 or ctype == "text/html":
        return _resource(url, "Google Drive", f'<h1>Google Drive</h1><p class="bad">{_e(PRIVATE)}</p>'
                         '<p class="dim">(Very large files may also need a confirmation that only a normal browser can give.)</p>')
    m = re.search(r"filename\*=UTF-8''([^;]+)", disp) or re.search(r'filename="?([^";]+)"?', disp)
    name = urllib.parse.unquote(m.group(1)) if m else file_id
    meta = f'<p class="dim">{_e(ctype or "unknown type")}' + (f", {int(size) / 1024 / 1024:.1f} MB" if size.isdigit() else "") + "</p>"
    if ctype.startswith("image/"):
        shown = f'<p><img src="{_e(direct)}" alt="{_e(name)}"></p>'
    elif ctype.startswith("video/"):
        shown = f'<p><video src="{_e(direct)}" controls></video></p>'
    elif ctype.startswith("audio/"):
        shown = f'<p><audio src="{_e(direct)}" controls></audio></p>'
    else:
        shown = ""
    return _resource(url, name, f"<h1>{_e(name)}</h1>{meta}{shown}<p><a href=\"{_e(direct)}\">Download {_e(name)}</a></p>")


def parse_folder(markup):
    """[(id, name, address, is_folder)] from a shared folder's embedded view."""
    out = []
    for m in re.finditer(r'<div class="flip-entry" id="entry-([\w-]+)".*?<a href="([^"]+)".*?<div class="flip-entry-title">(.*?)</div>', markup, re.S):
        href = _html.unescape(m.group(2))
        out.append((m.group(1), _html.unescape(re.sub(r"<[^>]+>", "", m.group(3))).strip(), href, "/folders/" in href))
    return out


def _drive_folder(loader, url, folder_id):
    status, final, _h, body = _get(loader, f"https://drive.google.com/embeddedfolderview?id={urllib.parse.quote(folder_id)}")
    text = _text(body)
    if _needs_sign_in(status, final, text):
        return _resource(url, "Google Drive", f'<h1>Google Drive</h1><p class="bad">{_e(PRIVATE)}</p>')
    title = _title_of(text, "Shared folder")
    entries = parse_folder(text)
    items = "".join(f'<li>{"[folder] " if folder else ""}<a href="{_e(href)}">{_e(name)}</a></li>' for _i, name, href, folder in entries)
    return _resource(url, title, f"<h1>{_e(title)}</h1>" + (f"<ul>{items}</ul>" if items else '<p class="dim">Nothing in this folder (or it is not shared).</p>'))


def _drive(loader, url, parts):
    m = re.search(r"/file/d/([\w-]+)", parts.path) or re.search(r"/folders/([\w-]+)", parts.path)
    q = urllib.parse.parse_qs(parts.query)
    ident = m.group(1) if m else (q.get("id") or [""])[0]
    if not ident:
        return None
    if "/folders/" in parts.path or "/drive/folders" in parts.path:
        return _drive_folder(loader, url, ident)
    return _drive_file(loader, url, ident)


# ---------------------------------------------------------------------------------------------- Calendar (iCal)
WEEKDAYS = ["MO", "TU", "WE", "TH", "FR", "SA", "SU"]


def _unfold(text):
    return re.sub(r"\r?\n[ \t]", "", text.replace("\r\n", "\n")).split("\n")


def _unescape(v):
    return v.replace("\\n", "\n").replace("\\N", "\n").replace("\\,", ",").replace("\\;", ";").replace("\\\\", "\\")


def _parse_dt(value, params):
    """(naive local datetime, all_day)."""
    value = value.strip()
    if params.get("VALUE") == "DATE" or re.fullmatch(r"\d{8}", value):
        d = dt.datetime.strptime(value[:8], "%Y%m%d")
        return d, True
    fmt = "%Y%m%dT%H%M%S" if len(value.rstrip("Z")) >= 15 else "%Y%m%dT%H%M"
    d = dt.datetime.strptime(value.rstrip("Z"), fmt)
    if value.endswith("Z"):
        return d.replace(tzinfo=dt.timezone.utc).astimezone().replace(tzinfo=None), False
    tzid = params.get("TZID")
    if tzid:
        try:
            import zoneinfo
            return d.replace(tzinfo=zoneinfo.ZoneInfo(tzid.strip('"'))).astimezone().replace(tzinfo=None), False
        except Exception:
            pass                                             # unknown zone name or no tz database: take it as local time
    return d, False


def _split_prop(line):
    head, _, value = line.partition(":")
    name, *rest = head.split(";")
    params = {}
    for p in rest:
        k, _, v = p.partition("=")
        params[k.upper()] = v
    return name.upper(), params, value


def parse_ics(text):
    """(calendar name, [event dict]). Events: start, end, all_day, summary, location, description, rrule (dict), exdates, uid, recurrence_id."""
    name, events, cur = "", [], None
    for line in _unfold(text):
        if line == "BEGIN:VEVENT":
            cur = {"exdates": [], "summary": "", "location": "", "description": "", "rrule": None, "uid": "", "recurrence_id": None,
                   "status": "", "start": None, "end": None, "duration": None, "all_day": False}
            continue
        if line == "END:VEVENT":
            if cur and cur["start"] is not None:
                if cur["end"] is None:
                    cur["end"] = cur["start"] + (cur["duration"] or (dt.timedelta(days=1) if cur["all_day"] else dt.timedelta(0)))
                events.append(cur)
            cur = None
            continue
        if ":" not in line:
            continue
        prop, params, value = _split_prop(line)
        if cur is None:
            if prop == "X-WR-CALNAME":
                name = _unescape(value)
            continue
        try:
            if prop == "DTSTART":
                cur["start"], cur["all_day"] = _parse_dt(value, params)
            elif prop == "DTEND":
                cur["end"], _ = _parse_dt(value, params)
            elif prop == "DURATION":
                m = re.fullmatch(r"P(?:(\d+)W)?(?:(\d+)D)?(?:T(?:(\d+)H)?(?:(\d+)M)?(?:(\d+)S)?)?", value.strip())
                if m:
                    w, d, h, mi, s = (int(x or 0) for x in m.groups())
                    cur["duration"] = dt.timedelta(weeks=w, days=d, hours=h, minutes=mi, seconds=s)
            elif prop == "SUMMARY":
                cur["summary"] = _unescape(value)
            elif prop == "LOCATION":
                cur["location"] = _unescape(value)
            elif prop == "DESCRIPTION":
                cur["description"] = _unescape(value)
            elif prop == "UID":
                cur["uid"] = value.strip()
            elif prop == "STATUS":
                cur["status"] = value.strip().upper()
            elif prop == "RRULE":
                cur["rrule"] = dict(p.split("=", 1) for p in value.split(";") if "=" in p)
            elif prop == "EXDATE":
                cur["exdates"] += [_parse_dt(v, params)[0] for v in value.split(",") if v.strip()]
            elif prop == "RECURRENCE-ID":
                cur["recurrence_id"] = _parse_dt(value, params)[0]
        except (ValueError, KeyError):
            continue
    return name, events


def _add_months(d, n):
    y, m = divmod(d.month - 1 + n, 12)
    return d.year + y, m + 1


def _nth_weekday(year, month, weekday, n):
    """The n-th (1.., or -1 = last) given weekday (0 = Monday) of a month, as a day number, or None."""
    import calendar
    days = [d for d in range(1, calendar.monthrange(year, month)[1] + 1) if dt.date(year, month, d).weekday() == weekday]
    try:
        return days[n - 1] if n > 0 else days[n]
    except IndexError:
        return None


def occurrences(ev, window_start, window_end, limit=20000):
    """Start times of an event (with its recurrences) that begin before window_end, by the rules of its RRULE."""
    rule, start = ev["rrule"], ev["start"]
    if not rule:
        return [start]
    freq = rule.get("FREQ", "")
    interval = max(int(rule.get("INTERVAL", "1") or 1), 1)
    count = int(rule["COUNT"]) if rule.get("COUNT", "").isdigit() else None
    until = None
    if rule.get("UNTIL"):
        try:
            until = _parse_dt(rule["UNTIL"], {})[0]
            if len(rule["UNTIL"]) == 8:
                until += dt.timedelta(days=1) - dt.timedelta(seconds=1)
        except ValueError:
            pass
    byday = [x for x in rule.get("BYDAY", "").split(",") if x]
    bymonthday = [int(x) for x in rule.get("BYMONTHDAY", "").split(",") if re.fullmatch(r"-?\d+", x)]
    bymonth = [int(x) for x in rule.get("BYMONTH", "").split(",") if x.isdigit()]
    t = start.time()
    out, made, steps = [], 0, 0

    def accept(d):
        nonlocal made
        if d < start:
            return True
        if until is not None and d > until:
            return False
        if count is not None and made >= count:
            return False
        made += 1
        out.append(d)
        return d < window_end

    if freq == "DAILY":
        d = start
        while steps < limit:
            steps += 1
            if (not bymonth or d.month in bymonth) and (not byday or WEEKDAYS[d.weekday()] in [x[-2:] for x in byday]):
                if not accept(d):
                    break
            d += dt.timedelta(days=interval)
            if d > window_end and (count is None):
                break
    elif freq == "WEEKLY":
        days = sorted({WEEKDAYS.index(x[-2:]) for x in byday if x[-2:] in WEEKDAYS}) or [start.weekday()]
        week0 = start - dt.timedelta(days=start.weekday())
        k = 0
        while steps < limit:
            steps += 1
            week = week0 + dt.timedelta(weeks=k * interval)
            stop = False
            for wd in days:
                d = dt.datetime.combine((week + dt.timedelta(days=wd)).date(), t)
                if d >= start and not accept(d):
                    stop = True
                    break
            if stop or week > window_end:
                break
            k += 1
    elif freq == "MONTHLY":
        k = 0
        while steps < limit:
            steps += 1
            y, m = _add_months(start, k * interval)
            cands = []
            if bymonthday:
                import calendar
                last = calendar.monthrange(y, m)[1]
                cands = [d if d > 0 else last + 1 + d for d in bymonthday]
            elif byday:
                for x in byday:
                    mm = re.fullmatch(r"(-?\d+)?([A-Z]{2})", x)
                    if mm and mm.group(2) in WEEKDAYS and mm.group(1):
                        day = _nth_weekday(y, m, WEEKDAYS.index(mm.group(2)), int(mm.group(1)))
                        if day:
                            cands.append(day)
            else:
                cands = [start.day]
            first = dt.datetime(y, m, 1)
            stop = False
            for day in sorted(set(cands)):
                try:
                    d = dt.datetime.combine(dt.date(y, m, day), t)
                except ValueError:
                    continue                                   # a month without a 31st
                if d >= start and not accept(d):
                    stop = True
                    break
            if stop or first > window_end:
                break
            k += 1
    elif freq == "YEARLY":
        k = 0
        while steps < limit:
            steps += 1
            y = start.year + k * interval
            months = bymonth or [start.month]
            days = bymonthday or ([start.day] if not byday else [])
            stop = False
            for m in months:
                for day in sorted(days):
                    try:
                        d = dt.datetime.combine(dt.date(y, m, day), t)
                    except ValueError:
                        continue
                    if d >= start and not accept(d):
                        stop = True
                        break
                if stop:
                    break
            if stop or dt.datetime(y, 1, 1) > window_end:
                break
            k += 1
    else:
        return [start]
    return out


def expand_events(events, window_start, window_end):
    """[(start, end, event)] overlapping the window, recurrences expanded, cancelled and replaced ones removed."""
    overridden = {(e["uid"], e["recurrence_id"]) for e in events if e["recurrence_id"] is not None}
    out = []
    for ev in events:
        if ev["status"] == "CANCELLED":
            continue
        length = ev["end"] - ev["start"]
        for s in occurrences(ev, window_start, window_end):
            if ev["rrule"] and ((ev["uid"], s) in overridden or any(abs((s - x).total_seconds()) < 1 or (ev["all_day"] and s.date() == x.date()) for x in ev["exdates"])):
                continue
            e = s + length
            if e >= window_start and s < window_end and not (e == s and s < window_start):
                out.append((s, e, ev))
    out.sort(key=lambda x: (x[0], x[2]["summary"]))
    return out


def render_agenda(name, items, window_start, window_end, base_url, now=None):
    now = now or dt.datetime.now()
    out = f"<h1>{_e(name or 'Calendar')}</h1>"
    days = max((window_end - window_start).days, 1)
    sep = "&amp;" if "?" in base_url else "?"
    links = " | ".join(f'<a href="{_e(base_url)}{sep}days={n}">{n} days</a>' for n in (7, 14, 30, 90))
    out += f'<p class="dim">{window_start:%a %b %d} to {(window_end - dt.timedelta(seconds=1)):%a %b %d} ({days} days): {links}</p>'
    if not items:
        return out + '<p class="dim">Nothing in this time.</p>'
    current = None
    for i, (s, e, ev) in enumerate(items):
        day = s.date()
        if day != current:
            if current is not None:
                out += "</ul>"
            current = day
            out += f"<h3>{day:%A %b %d}{' (today)' if day == now.date() else ''}</h3><ul>"
        when = "all day" if ev["all_day"] else (f"{s:%H:%M}" + (f"-{e:%H:%M}" if e > s and e.date() == s.date() else ""))
        if ev["all_day"] and (e - s).days > 1:
            when += f" until {(e - dt.timedelta(days=1)):%b %d}"
        mark = ' <span class="now">(now)</span>' if (s <= now < e and not ev["all_day"]) else ""
        detail = ""
        if ev["location"]:
            detail += f'<br><span class="dim">at {_e(ev["location"][:120])}</span>'
        if ev["description"]:
            snip = re.sub(r"\s+", " ", ev["description"]).strip()
            detail += f'<br><span class="dim">{_e(snip[:160])}{"…" if len(snip) > 160 else ""}</span>'
        out += f'<li><b>{_e(when)}</b> {_e(ev["summary"] or "(no title)")}{mark}{detail}</li>'
    return out + "</ul>"


def calendar_help(url):
    return _resource(url, "Google Calendar", "<h1>Calendar</h1>"
                     "<p>Google Calendar's own page needs a full web browser. Any calendar can be read here through its <b>iCal address</b>:</p>"
                     "<ol><li>On calendar.google.com (in another browser): Settings > the calendar > <b>Integrate calendar</b>.</li>"
                     "<li>Copy <b>Secret address in iCal format</b> (keep it private: anyone with it can read the calendar).</li>"
                     "<li>Paste it below.</li></ol>"
                     '<form action="https://calendar.google.com/" method="get"><p><input name="ical" placeholder="https://calendar.google.com/calendar/ical/.../basic.ics"></p>'
                     '<p><button>Show my calendar</button></p></form>'
                     '<p class="dim">Bookmark the page after it opens to keep the address. Any .ics address works, not only Google\'s.</p>')


def _calendar(loader, url, parts):
    q = urllib.parse.parse_qs(parts.query)
    ical = (q.get("ical") or [""])[0].strip()
    if not ical and parts.path.lower().endswith(".ics"):
        ical = url.split("#")[0]
    if not ical:
        m = re.search(r"(?:^|&)src=([^&]+)", parts.query)
        if m and "calendar.google.com" in (parts.hostname or ""):
            ical = f"https://calendar.google.com/calendar/ical/{urllib.parse.quote(urllib.parse.unquote(m.group(1)))}/public/basic.ics"
    if not ical:
        return calendar_help(url) if (parts.hostname or "").endswith("calendar.google.com") else None
    if not ical.lower().startswith(("http://", "https://", "webcal://")):
        return _resource(url, "Calendar", '<h1>Calendar</h1><p class="bad">That is not an address.</p>')
    ical = re.sub(r"^webcal://", "https://", ical, flags=re.I)
    try:
        days = min(max(int((q.get("days") or ["14"])[0]), 1), 366)
    except ValueError:
        days = 14
    status, final, _h, body = _get(loader, ical)
    text = _text(body)
    if status != 200 or "BEGIN:VCALENDAR" not in text[:5000]:
        why = "Google wants a sign-in for that address (a private calendar needs its *secret* iCal address)." if status in (401, 403, 404) or "accounts.google" in final else \
              f"That address didn't give a calendar (HTTP {status})."
        return _resource(url, "Calendar", f'<h1>Calendar</h1><p class="bad">{_e(why)}</p>')
    name, events = parse_ics(text)
    start = dt.datetime.combine(dt.date.today(), dt.time.min)
    end = start + dt.timedelta(days=days)
    items = expand_events(events, start, end)
    if parts.path.lower().endswith(".ics") and (parts.hostname or "") != "calendar.google.com" or (parts.path.lower().endswith(".ics") and not q.get("ical")):
        base = url.split("#")[0].split("?")[0]                    # a feed opened directly
    else:
        base = "https://calendar.google.com/?ical=" + urllib.parse.quote(ical, safe="")
    return _resource(url, name or "Calendar", render_agenda(name, items, start, end, base))


# ---------------------------------------------------------------------------------------------- Translate
LANGUAGES = [("auto", "Detect language"), ("en", "English"), ("es", "Spanish"), ("fr", "French"), ("de", "German"), ("it", "Italian"), ("pt", "Portuguese"),
             ("nl", "Dutch"), ("sv", "Swedish"), ("pl", "Polish"), ("ru", "Russian"), ("uk", "Ukrainian"), ("tr", "Turkish"), ("ar", "Arabic"), ("he", "Hebrew"),
             ("hi", "Hindi"), ("bn", "Bengali"), ("ur", "Urdu"), ("fa", "Persian"), ("zh-CN", "Chinese (Simplified)"), ("zh-TW", "Chinese (Traditional)"),
             ("ja", "Japanese"), ("ko", "Korean"), ("vi", "Vietnamese"), ("th", "Thai"), ("id", "Indonesian"), ("ms", "Malay"), ("el", "Greek"), ("cs", "Czech"),
             ("ro", "Romanian"), ("hu", "Hungarian"), ("fi", "Finnish"), ("da", "Danish"), ("no", "Norwegian"), ("sw", "Swahili"), ("la", "Latin")]
LANG_NAMES = dict(LANGUAGES)
CHUNK = 1500


def chunks(text, size=CHUNK):
    """Pieces of at most `size` characters, split at line or sentence ends where possible."""
    out, cur = [], ""
    for piece in re.split(r"(?<=[\n.!?。])", text):
        if len(cur) + len(piece) > size and cur:
            out.append(cur)
            cur = ""
        while len(piece) > size:
            out.append(piece[:size])
            piece = piece[size:]
        cur += piece
    if cur:
        out.append(cur)
    return out


def translate_chunk(loader, sl, tl, text):
    """(translated, detected language) from Google's public endpoint, or raises ValueError(reason)."""
    query = urllib.parse.urlencode({"client": "gtx", "sl": sl, "tl": tl, "dt": "t", "q": text})
    status, _final, _h, body = _get(loader, f"https://translate.googleapis.com/translate_a/single?{query}", {"Accept": "application/json"}, timeout=20)
    if status == 429:
        raise ValueError("Google says too many translations just now (HTTP 429). Wait a bit.")
    if status != 200:
        raise ValueError(f"Google's translation service answered HTTP {status}.")
    try:
        data = json.loads(_text(body))
        pieces = "".join(seg[0] for seg in data[0] if seg and seg[0])
        detected = data[2] if len(data) > 2 and isinstance(data[2], str) else sl
    except (ValueError, IndexError, TypeError):
        raise ValueError("Google's translation service gave an answer this browser can't read (it may have changed).")
    return pieces, detected


def _lang_select(name, chosen, auto):
    opts = "".join(f'<option value="{_e(c)}"{" selected" if c == chosen else ""}>{_e(n)}</option>' for c, n in LANGUAGES if auto or c != "auto")
    return f'<select name="{name}">{opts}</select>'


def _translate(loader, url, parts):
    q = {k: v[0] for k, v in urllib.parse.parse_qs(parts.query).items()}
    sl, tl, text = q.get("sl", "auto"), q.get("tl", "en"), q.get("text", "")
    if sl not in LANG_NAMES:
        sl = "auto"
    if tl not in LANG_NAMES or tl == "auto":
        tl = "en"
    form = ('<form action="https://translate.google.com/" method="get">'
            f"<p>From: {_lang_select('sl', sl, True)}  To: {_lang_select('tl', tl, False)}</p>"
            f'<p><textarea name="text" rows="7" cols="70">{_e(text)}</textarea></p><p><button>Translate</button></p></form>')
    out = "<h1>Translate</h1>" + form
    if text.strip():
        try:
            parts_out, detected = [], sl
            for piece in chunks(text.strip())[:6]:
                t, d = translate_chunk(loader, sl, tl, piece)
                parts_out.append(t)
                detected = d
            result = "".join(parts_out)
            if len(chunks(text.strip())) > 6:
                result += "\n[Only the first part was translated.]"
            src = LANG_NAMES.get(detected, detected)
            out += (f'<h2>{_e(LANG_NAMES.get(tl, tl))}</h2><p class="dim">translated from {_e(src)}</p>'
                    + "".join(f"<p>{_e(par)}</p>" for par in result.split("\n") if par.strip())
                    + f'<p class="dim"><a href="https://translate.google.com/?sl={_e(tl)}&amp;tl={_e(detected if detected in LANG_NAMES and detected != "auto" else "en")}'
                      f'&amp;text={urllib.parse.quote(result)}">Swap languages</a></p>')
        except ValueError as exc:
            out += f'<p class="bad">{_e(exc)}</p>'
        except Exception as exc:
            out += f'<p class="bad">Could not reach Google Translate: {_e(exc)}</p>'
    return _resource(url, "Google Translate", out)


# ---------------------------------------------------------------------------------------------- News
SECTIONS = (("Top stories", ""), ("World", "WORLD"), ("Business", "BUSINESS"), ("Technology", "TECHNOLOGY"), ("Science", "SCIENCE"),
            ("Health", "HEALTH"), ("Sports", "SPORTS"), ("Entertainment", "ENTERTAINMENT"))


def news_feed_url(parts):
    q = {k: v[0] for k, v in urllib.parse.parse_qs(parts.query).items()}
    edition = {"hl": q.get("hl", "en-US"), "gl": q.get("gl", "US"), "ceid": q.get("ceid", "US:en")}
    segs = [s for s in parts.path.split("/") if s]
    if segs[:1] == ["search"] or q.get("q"):
        return "https://news.google.com/rss/search?" + urllib.parse.urlencode(dict({"q": q.get("q", "")}, **edition)), f"Search: {q.get('q', '')}"
    if segs[:1] == ["topics"] and len(segs) > 1:
        return f"https://news.google.com/rss/topics/{urllib.parse.quote(segs[1])}?" + urllib.parse.urlencode(edition), "Topic"
    if segs[:3] == ["headlines", "section", "topic"] and len(segs) > 3:
        return f"https://news.google.com/rss/headlines/section/topic/{urllib.parse.quote(segs[3])}?" + urllib.parse.urlencode(edition), segs[3].title()
    return "https://news.google.com/rss?" + urllib.parse.urlencode(edition), "Top stories"


def decode_news_link(link):
    """The publisher's address inside an old-style Google News link, or the link unchanged (newer ones can't be unwrapped here)."""
    m = re.search(r"/articles/([\w-]+)", link)
    if not m:
        return link
    token = m.group(1)
    try:
        raw = base64.urlsafe_b64decode(token + "=" * (-len(token) % 4))
    except Exception:
        return link
    found = re.search(rb"https?://[\x21-\x7e]+", raw)
    return found.group(0).decode("ascii", "ignore") if found else link


def parse_rss(text):
    """[(title, link, published, source, source_url)]"""
    root = ET.fromstring(text)
    out = []
    for item in root.iter("item"):
        src = item.find("source")
        title = (item.findtext("title") or "").strip()
        source = (src.text or "").strip() if src is not None else ""
        if source and title.endswith(" - " + source):
            title = title[: -len(source) - 3]
        out.append((title, (item.findtext("link") or "").strip(), (item.findtext("pubDate") or "").strip(), source, src.get("url", "") if src is not None else ""))
    return out


def _ago(pub, now=None):
    import email.utils
    try:
        d = email.utils.parsedate_to_datetime(pub)
        secs = int((now or dt.datetime.now(dt.timezone.utc)).timestamp() - d.timestamp())
    except Exception:
        return ""
    for size, unit in ((86400, "d"), (3600, "h"), (60, "m")):
        if secs >= size:
            return f"{secs // size}{unit} ago"
    return "just now"


def _news(loader, url, parts):
    feed, title = news_feed_url(parts)
    try:
        status, _final, _h, body = _get(loader, feed, {"Accept": "application/rss+xml, application/xml, */*"}, timeout=25)
        items = parse_rss(_text(body)) if status == 200 else None
    except ET.ParseError:
        items = None
    except Exception as exc:
        return _resource(url, "Google News", f'<h1>Google News</h1><p class="bad">Could not reach Google News: {_e(exc)}</p>')
    if items is None:
        return _resource(url, "Google News", '<h1>Google News</h1><p class="bad">Google News did not give a news feed (it may be blocked or changed).</p>')
    nav = " | ".join(f'<a href="https://news.google.com/{"headlines/section/topic/" + c if c else ""}">{n}</a>' for n, c in SECTIONS)
    q = (urllib.parse.parse_qs(parts.query).get("q") or [""])[0]
    out = (f'<form action="https://news.google.com/search" method="get"><a href="https://news.google.com/">Google News</a> '
           f'<input name="q" value="{_e(q)}" placeholder="Search news"> <button>Search</button></form><hr><p>{nav}</p><h1>{_e(title)}</h1>')
    rows = []
    for t, link, pub, source, source_url in items[:60]:
        real = decode_news_link(link)
        direct = real != link
        extra = ""
        if not direct and source_url:
            extra = f' <a href="{_e(source_url)}">[{_e(source or "site")}]</a>'
        rows.append(f'<li><a href="{_e(real)}">{_e(t)}</a><br><span class="dim">{_e(source)} · {_e(_ago(pub))}</span>{extra if not direct else ""}</li>')
    out += "<ul>" + "".join(rows) + "</ul>" if rows else '<p class="dim">No stories.</p>'
    out += '<p class="dim">Story links may open through Google first; if one shows an empty page, use the [site] link beside it.</p>'
    return _resource(url, f"Google News - {title}", out)


# ---------------------------------------------------------------------------------------------- entry point
def load(loader, url):
    """A router.Resource for a Google app address, or None to leave it to the ordinary loader."""
    parts = urllib.parse.urlsplit(url)
    host = (parts.hostname or "").lower()
    path = parts.path
    if host in ("docs.google.com", "sheets.google.com", "slides.google.com"):
        if path.startswith("/document/"):
            return _doc(loader, url, parts)
        if path.startswith("/spreadsheets/"):
            return _sheet(loader, url, parts)
        if path.startswith("/presentation/"):
            return _slides(loader, url, parts)
        return None
    if host == "drive.google.com":
        return _drive(loader, url, parts)
    if host == "calendar.google.com" or path.lower().endswith(".ics"):
        return _calendar(loader, url, parts)
    if host.startswith("translate.google."):
        return _translate(loader, url, parts)
    if host == "news.google.com":
        if path.startswith("/rss") or "/articles/" in path:
            return None                                          # the feed or a story's own address: leave it alone
        return _news(loader, url, parts)
    return None
