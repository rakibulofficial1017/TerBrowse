"""Checks the Google apps adapter with canned data (no network).   Run:  python test_google.py"""
import base64, datetime as dt, json, os, sys, tempfile, urllib.parse
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import helper, router, sites, google

ok = True
def check(name, cond, extra=""):
    global ok; ok &= bool(cond); print(("PASS " if cond else "FAIL ") + name + (f"   [{str(extra)[:300]}]" if extra and not cond else ""))

class Fake:
    def __init__(self, url, body, status=200, final=None, headers=None):
        self._u, self._b, self.status, self.code = final or url, (body if isinstance(body, bytes) else body.encode()), status, status
        self.headers = headers or {}
    def geturl(self): return self._u
    def read(self, n=-1): return self._b
    def __enter__(self): return self
    def __exit__(self, *a): return False
CALLS = []
def run(table, url):
    CALLS.clear()
    with tempfile.TemporaryDirectory() as d:
        loader = router.Loader(router.Profile(d))
        def fake_open(u, method="GET", body=None, headers=None, referer=None, kind="document", timeout=20):
            CALLS.append(u)
            for key, spec in table:
                if key in u:
                    if isinstance(spec, Exception): raise spec
                    payload, status, final, hdrs = (spec + (None, None))[:4] if isinstance(spec, tuple) else (spec, 200, None, None)
                    return Fake(u, payload if isinstance(payload, (str, bytes)) else json.dumps(payload), status or 200, final, hdrs)
            raise OSError("unexpected request " + u)
        loader._open = fake_open
        return loader.load(url)
def text_of(html, cols=100):
    helper.STYLES.clear(); helper.set_viewport(cols, 40)
    return "\n".join(helper.visible(l).rstrip() for l in str(helper.parse_html_to_terminal(html)).split("\n"))
ID = "1AbCdEfGhIjKlMnOpQrStUvWxYz0123456789"

# ===================================================================== Docs
DOC = ('<html><head><title>Trip plan - Google Docs</title><style>.c1{color:red}</style></head><body class="c0"><h1 class="c2"><span>Trip plan</span></h1>'
       '<p class="c1"><span style="font-weight:700">Book</span> <a href="https://www.google.com/url?q=https://example.org/hotel%3Fa%3D1&amp;sa=D&amp;ust=1">the hotel</a> soon.</p>'
       '<ul><li>Flights</li><li>Visa</li></ul><p><img src="https://lh3.googleusercontent.com/abc" alt="map" width="300"></p><script>x()</script></body></html>')
r = run([("/export?format=html", DOC)], f"https://docs.google.com/document/d/{ID}/edit")
check("doc: asks for the HTML export of that id", f"/document/d/{ID}/export?format=html" in CALLS[0], CALLS)
check("doc: title, headings, lists, text", r.title == "Trip plan" and "<h1>Trip plan</h1>" in r.html and "<ul><li>Flights</li><li>Visa</li></ul>" in r.html and "Book" in r.html, r.html[:400])
check("doc: google.com/url?q= redirects are replaced by the real address", 'href="https://example.org/hotel?a=1"' in r.html and "google.com/url" not in r.html, r.html[:500])
check("doc: styles and scripts gone, pictures kept", "x()" not in r.html.split("<hr>")[0] and "c1{color" not in r.html and 'src="https://lh3.googleusercontent.com/abc"' in r.html)
check("doc: download links for pdf / word / text", all(f"export?format={f}" in r.html for f in ("pdf", "docx", "txt")))
t = text_of(r.html)
check("doc: reads cleanly in the terminal", "Book the hotel" in t and "Flights" in t, t[:300])
r = run([("/pub", DOC)], f"https://docs.google.com/document/d/e/2PACX-{ID}/pub")
check("published doc: read from its pub page, no export links", f"/d/e/2PACX-{ID}/pub" in CALLS[0] and "export?format=pdf" not in r.html)
r = run([("/export", ("", 200, "https://accounts.google.com/ServiceLogin?x=1"))], f"https://docs.google.com/document/d/{ID}/edit")
check("private doc: explained", "Anyone with the link" in r.html and "Anyone with the link" in r.html)
r = run([("/export", ("Not found", 404))], f"https://docs.google.com/document/d/{ID}/edit")
check("missing doc (404): explained the same way", "Anyone with the link" in r.html)

# ===================================================================== Sheets
CSV = "Name,Qty,Price,,\nApples,3,1.50,,\nPears,\"1,000\",2.25,,\n,,,,\n,,,,\n"
VIEW = ('<html><head><title>Inventory - Google Sheets</title></head><body><ul><li id="sheet-button-0" class="x"><a href="#gid=0">Stock</a></li>'
        '<li id="sheet-button-123" class="x"><a href="#gid=123">Orders &amp; returns</a></li></ul></body></html>')
rows = google.parse_csv(CSV)
check("csv: trailing empty rows and columns are trimmed, quotes respected", rows == [["Name", "Qty", "Price"], ["Apples", "3", "1.50"], ["Pears", "1,000", "2.25"]], rows)
check("csv: empty is empty", google.parse_csv("") == [])
check("tabs are read from htmlview", google.sheet_tabs(VIEW) == [("0", "Stock"), ("123", "Orders & returns")], google.sheet_tabs(VIEW))
r = run([("/export?format=csv", CSV), ("/htmlview", VIEW)], f"https://docs.google.com/spreadsheets/d/{ID}/edit?gid=123")
check("sheet: asks for that tab (gid) as CSV", f"export?format=csv&gid=123" in CALLS[0], CALLS)
check("sheet: title and a table with a header row", r.title == "Inventory" and "<th>Name</th>" in r.html and "<td>Pears</td>" in r.html and "<td>1,000</td>" in r.html)
check("sheet: tabs shown, the current one not a link", "Orders &amp; returns</b>" in r.html and 'gid=0">Stock</a>' in r.html)
t = text_of(r.html)
check("sheet: draws as a table", "Apples" in t and "2.25" in t and "Qty" in t, t[:400])
big = "\n".join(",".join(f"c{i}r{j}" for i in range(40)) for j in range(400))
r = run([("/export?format=csv", big), ("/htmlview", ("", 404))], f"https://docs.google.com/spreadsheets/d/{ID}/edit")
check("big sheet: capped, with what was left out and a way to get it all", "100 more rows" in r.html and "14 more columns" in r.html and "Download the whole sheet" in r.html, r.html[-400:])
r = run([("/export?format=csv", ("<!DOCTYPE html><html>Sign in</html>", 200))], f"https://docs.google.com/spreadsheets/d/{ID}/edit")
check("private sheet: explained", "Anyone with the link" in r.html)

# ===================================================================== Slides
r = run([("/export/txt", "Welcome\nto the talk\n\nAgenda\n\nQuestions?")], f"https://docs.google.com/presentation/d/{ID}/edit")
check("slides: the text of each slide", "Welcome<br>to the talk" in r.html and "Agenda" in r.html and "Questions?" in r.html and "pptx" in r.html and "no pictures" in r.html)
r = run([("/export/txt", ("<!DOCTYPE html>nope", 200)), ("export?format=txt", "Fallback text")], f"https://docs.google.com/presentation/d/{ID}/edit")
check("slides: the second export address is tried", "Fallback text" in r.html and len(CALLS) == 2, CALLS)
r = run([("/export", ("", 403))], f"https://docs.google.com/presentation/d/{ID}/edit")
check("private slides: explained", "Anyone with the link" in r.html)

# ===================================================================== Drive
def drive(ctype, disp="", status=200, length=""):
    h = {"Content-Type": ctype}
    if disp: h["Content-Disposition"] = disp
    if length: h["Content-Length"] = length
    return [("drive.usercontent.google.com", ("BODYNOTREAD", status, None, h))]
r = run(drive("image/png", "attachment; filename=\"pic.png\"", length="2048"), f"https://drive.google.com/file/d/{ID}/view")
check("drive image: shown inline, with a download link", "<img" in r.html and "pic.png" in r.html and "Download pic.png" in r.html and "image/png" in r.html and "confirm=t" in r.html)
r = run(drive("video/mp4", "attachment; filename*=UTF-8''clip%20one.mp4", length=str(5 * 1024 * 1024)), f"https://drive.google.com/file/d/{ID}/view")
check("drive video: a <video> element (so it plays), name decoded, size", "<video" in r.html and "clip one.mp4" in r.html and "5.0 MB" in r.html)
r = run(drive("audio/mpeg", "attachment; filename=\"a.mp3\""), f"https://drive.google.com/file/d/{ID}/view")
check("drive audio: an <audio> element", "<audio" in r.html)
r = run(drive("application/pdf", "attachment; filename=\"doc.pdf\""), f"https://drive.google.com/file/d/{ID}/view")
check("drive other file: just the download link", "<img" not in r.html and "<video" not in r.html and "Download doc.pdf" in r.html)
r = run(drive("text/html; charset=utf-8"), f"https://drive.google.com/file/d/{ID}/view")
check("drive file that needs a sign-in (an HTML answer): explained", "Anyone with the link" in r.html)
r = run(drive("image/png", status=404), f"https://drive.google.com/open?id={ID}")
check("drive open?id= is understood", "drive.usercontent.google.com/download?id=" + ID in CALLS[0] and "Anyone with the link" in r.html)
FOLDER = ('<html><title>Project files</title><body><div class="flip-entry" id="entry-AAA111"><a href="https://drive.google.com/file/d/AAA111/view?usp=drive_web" target="_blank">'
          '<div class="flip-entry-info"><div class="flip-entry-title">Budget &amp; plan.xlsx</div></div></a></div>'
          '<div class="flip-entry" id="entry-BBB222"><a href="https://drive.google.com/drive/folders/BBB222" target="_blank"><div class="flip-entry-title">Photos</div></a></div></body></html>')
check("folder: entries parsed", google.parse_folder(FOLDER) == [("AAA111", "Budget & plan.xlsx", "https://drive.google.com/file/d/AAA111/view?usp=drive_web", False), ("BBB222", "Photos", "https://drive.google.com/drive/folders/BBB222", True)], google.parse_folder(FOLDER))
r = run([("embeddedfolderview", FOLDER)], f"https://drive.google.com/drive/folders/{ID}")
check("folder page: title, files linked, folders marked", r.title == "Project files" and "Budget &amp; plan.xlsx" in r.html and "[folder] <a" in r.html and "embeddedfolderview?id=" + ID in CALLS[0])

# ===================================================================== calendar: reading iCal
def ics(*events, name="Work"):
    return "BEGIN:VCALENDAR\r\nVERSION:2.0\r\nX-WR-CALNAME:" + name + "\r\n" + "".join("BEGIN:VEVENT\r\n" + "\r\n".join(e) + "\r\nEND:VEVENT\r\n" for e in events) + "END:VCALENDAR\r\n"
def window(a, b): return dt.datetime.fromisoformat(a), dt.datetime.fromisoformat(b)
def starts(text, a, b):
    ws, we = window(a, b)
    return [s.strftime("%Y-%m-%d %H:%M") for s, _e, _ev in google.expand_events(google.parse_ics(text)[1], ws, we)]
W = ("2025-01-01", "2025-03-01")
name, evs = google.parse_ics(ics(["UID:1", "DTSTART:20250105T100000", "DTEND:20250105T113000", "SUMMARY:Standup\\, daily", "LOCATION:Room 4", "DESCRIPTION:Line one\\nLine two"]))
check("ics: name, times, escapes", name == "Work" and evs[0]["summary"] == "Standup, daily" and evs[0]["description"] == "Line one\nLine two" and evs[0]["start"] == dt.datetime(2025, 1, 5, 10) and evs[0]["end"] == dt.datetime(2025, 1, 5, 11, 30))
_, evs = google.parse_ics("BEGIN:VCALENDAR\r\nBEGIN:VEVENT\r\nDTSTART:20250105T100000\r\nSUMMARY:A very long\r\n  title that was folded\r\nEND:VEVENT\r\nEND:VCALENDAR")
check("ics: folded lines are joined", evs[0]["summary"] == "A very long title that was folded", evs[0]["summary"])
_, evs = google.parse_ics(ics(["DTSTART;VALUE=DATE:20250110", "DTEND;VALUE=DATE:20250113", "SUMMARY:Trip"]))
check("ics: all-day, multi-day", evs[0]["all_day"] and (evs[0]["end"] - evs[0]["start"]).days == 3)
_, evs = google.parse_ics(ics(["DTSTART;VALUE=DATE:20250110", "SUMMARY:One day"]))
check("ics: an all-day event without an end lasts one day", (evs[0]["end"] - evs[0]["start"]).days == 1)
_, evs = google.parse_ics(ics(["DTSTART:20250105T100000", "DURATION:PT1H30M", "SUMMARY:x"]))
check("ics: DURATION", evs[0]["end"] - evs[0]["start"] == dt.timedelta(hours=1, minutes=30))
_, evs = google.parse_ics(ics(["DTSTART:20250105T100000Z", "SUMMARY:UTC"]))
expect = dt.datetime(2025, 1, 5, 10, tzinfo=dt.timezone.utc).astimezone().replace(tzinfo=None)
check("ics: UTC times become local time", evs[0]["start"] == expect, evs[0]["start"])
_, evs = google.parse_ics(ics(["DTSTART;TZID=Not/AZone:20250105T100000", "SUMMARY:Odd zone"]))
check("ics: an unknown time zone is read as local time", evs[0]["start"] == dt.datetime(2025, 1, 5, 10))
_, evs = google.parse_ics(ics(["DTSTART;TZID=America/New_York:20250105T100000", "SUMMARY:NY"]))
check("ics: a known time zone is converted (or read as local if no tz database)", evs[0]["start"] in (dt.datetime(2025, 1, 5, 10), dt.datetime(2025, 1, 5, 15, tzinfo=dt.timezone.utc).astimezone().replace(tzinfo=None)))
check("ics: garbage events are skipped, not fatal", google.parse_ics(ics(["DTSTART:garbage", "SUMMARY:bad"], ["DTSTART:20250105T100000", "SUMMARY:good"]))[1][0]["summary"] == "good")

# ===================================================================== calendar: recurring events
def rec(rule, start="20250106T090000", extra=()): return ics(["UID:r", f"DTSTART:{start}", f"RRULE:{rule}", "SUMMARY:R", *extra])
check("daily, 3 times", starts(rec("FREQ=DAILY;COUNT=3"), *W) == ["2025-01-06 09:00", "2025-01-07 09:00", "2025-01-08 09:00"])
check("every 2 days until a date", starts(rec("FREQ=DAILY;INTERVAL=2;UNTIL=20250112T235959Z"), *W)[:4] == ["2025-01-06 09:00", "2025-01-08 09:00", "2025-01-10 09:00", "2025-01-12 09:00"])
check("weekly (the weekday of the first one)", starts(rec("FREQ=WEEKLY;COUNT=3"), *W) == ["2025-01-06 09:00", "2025-01-13 09:00", "2025-01-20 09:00"])
check("weekly on Monday and Wednesday", starts(rec("FREQ=WEEKLY;BYDAY=MO,WE;COUNT=5"), *W) == ["2025-01-06 09:00", "2025-01-08 09:00", "2025-01-13 09:00", "2025-01-15 09:00", "2025-01-20 09:00"])
check("every other week", starts(rec("FREQ=WEEKLY;INTERVAL=2;COUNT=3"), *W) == ["2025-01-06 09:00", "2025-01-20 09:00", "2025-02-03 09:00"])
check("monthly on the 15th", starts(rec("FREQ=MONTHLY;BYMONTHDAY=15;COUNT=3", start="20250115T090000"), *W) == ["2025-01-15 09:00", "2025-02-15 09:00"])
check("monthly by default on the start's day-of-month", starts(rec("FREQ=MONTHLY;COUNT=3", start="20250115T090000"), "2025-01-01", "2025-06-01") == ["2025-01-15 09:00", "2025-02-15 09:00", "2025-03-15 09:00"])
check("monthly on the second Tuesday", starts(rec("FREQ=MONTHLY;BYDAY=2TU;COUNT=3", start="20250114T090000"), "2025-01-01", "2025-06-01") == ["2025-01-14 09:00", "2025-02-11 09:00", "2025-03-11 09:00"])
check("monthly on the last Friday", starts(rec("FREQ=MONTHLY;BYDAY=-1FR;COUNT=3", start="20250131T090000"), "2025-01-01", "2025-06-01") == ["2025-01-31 09:00", "2025-02-28 09:00", "2025-03-28 09:00"])
check("monthly on the 31st skips short months", starts(rec("FREQ=MONTHLY;COUNT=3", start="20250131T090000"), "2025-01-01", "2025-12-01") == ["2025-01-31 09:00", "2025-03-31 09:00", "2025-05-31 09:00"])
check("monthly on the last day (BYMONTHDAY=-1)", starts(rec("FREQ=MONTHLY;BYMONTHDAY=-1;COUNT=3", start="20250131T090000"), "2025-01-01", "2025-12-01") == ["2025-01-31 09:00", "2025-02-28 09:00", "2025-03-31 09:00"])
check("yearly (a birthday): only in the window", starts(rec("FREQ=YEARLY", start="20200214T000000"), *W) == ["2025-02-14 00:00"])
check("a daily event that began years ago still shows today", starts(rec("FREQ=DAILY", start="20200101T080000"), "2025-01-10", "2025-01-12") == ["2025-01-10 08:00", "2025-01-11 08:00"])
check("a recurrence that ended before the window shows nothing", starts(rec("FREQ=DAILY;UNTIL=20240101T000000Z", start="20230101T080000"), *W) == [])
check("COUNT counts from the very first, not from the window", starts(rec("FREQ=DAILY;COUNT=5", start="20241230T080000"), "2025-01-01", "2025-02-01") == ["2025-01-01 08:00", "2025-01-02 08:00", "2025-01-03 08:00"])
check("EXDATE removes one", starts(rec("FREQ=DAILY;COUNT=3", extra=["EXDATE:20250107T090000"]), *W) == ["2025-01-06 09:00", "2025-01-08 09:00"])
over = ics(["UID:r", "DTSTART:20250106T090000", "RRULE:FREQ=DAILY;COUNT=3", "SUMMARY:Standup"], ["UID:r", "RECURRENCE-ID:20250107T090000", "DTSTART:20250107T140000", "SUMMARY:Standup (moved)"])
check("a moved instance replaces the original", starts(over, *W) == ["2025-01-06 09:00", "2025-01-07 14:00", "2025-01-08 09:00"])
check("a cancelled event is skipped", starts(ics(["DTSTART:20250105T100000", "STATUS:CANCELLED", "SUMMARY:Off"]), *W) == [])
check("weekly all-day events keep working", starts(ics(["UID:a", "DTSTART;VALUE=DATE:20250106", "RRULE:FREQ=WEEKLY;COUNT=2", "SUMMARY:Bins"]), *W) == ["2025-01-06 00:00", "2025-01-13 00:00"])
check("a multi-day event that began before the window still shows", len(starts(ics(["DTSTART;VALUE=DATE:20241230", "DTEND;VALUE=DATE:20250103", "SUMMARY:Long"]), *W)) == 1)
check("an event after the window is left out", starts(ics(["DTSTART:20250401T100000", "SUMMARY:Later"]), *W) == [])
check("an unknown FREQ doesn't crash or repeat", starts(rec("FREQ=SECONDLY;COUNT=3"), *W) == ["2025-01-06 09:00"])

# ===================================================================== calendar: pages
now = dt.datetime.now().replace(microsecond=0)
today = now.strftime("%Y%m%d")
feed = ics(["UID:x1", f"DTSTART:{today}T000000", f"DTEND:{(now + dt.timedelta(hours=26)).strftime('%Y%m%dT%H%M%S')}", "SUMMARY:Long thing now", "LOCATION:Office"],
           ["UID:x2", f"DTSTART;VALUE=DATE:{(now + dt.timedelta(days=2)).strftime('%Y%m%d')}", "SUMMARY:Holiday"], name="Family")
r = run([("calendar.google.com", ("", 200))], "https://calendar.google.com/")
check("calendar home: how to get the iCal address, and a box for it", "Secret address in iCal format" in r.html and 'name="ical"' in r.html and not CALLS)
ICAL = "https://calendar.google.com/calendar/ical/me%40gmail.com/private-abc123/basic.ics"
r = run([("basic.ics", feed)], "https://calendar.google.com/?ical=" + urllib.parse.quote(ICAL, safe=""))
check("calendar: fetches the feed it was given", CALLS == [ICAL], CALLS)
check("calendar: name, events grouped by day, today marked, all-day, location", r.title == "Family" and "(today)" in r.html and "Holiday" in r.html and "all day" in r.html and "at Office" in r.html and "(now)" in r.html, r.html[:800])
check("calendar: window links", "days=7" in r.html and "days=90" in r.html and "ical=" in r.html)
r = run([("basic.ics", feed)], "https://calendar.google.com/?ical=" + urllib.parse.quote(ICAL, safe="") + "&days=90")
check("calendar: days= widens the window", "90 days" in r.html.split("</p>")[1] or "(90 days)" in r.html)
t = text_of(r.html)
check("calendar: draws as an agenda", "Holiday" in t and "all day" in t, t[:300])
r = run([("basic.ics", feed)], "webcal://x" and "https://calendar.google.com/?ical=" + urllib.parse.quote(ICAL.replace("https://", "webcal://"), safe=""))
check("calendar: webcal:// addresses work", CALLS == [ICAL], CALLS)
r = run([("basic.ics", ("denied", 403))], "https://calendar.google.com/?ical=" + urllib.parse.quote(ICAL, safe=""))
check("calendar: a private feed explains the secret address", "secret" in r.html.lower() and "sign-in" in r.html)
r = run([("feed.ics", ("<html>not a calendar</html>", 200))], "https://example.org/feed.ics")
check("calendar: a non-calendar answer is reported", "give a calendar" in r.html)
r = run([("feed.ics", feed)], "https://example.org/team/feed.ics")
check("any .ics address (not only Google's) opens as an agenda", r.title == "Family" and "days=14" in r.html and "https://example.org/team/feed.ics?days=" in r.html, r.html[:300])
r = run([("embed", "")], "https://calendar.google.com/calendar/embed?src=team%40example.com")
check("calendar embed?src= becomes the public iCal address", "calendar/ical/team%40example.com/public/basic.ics" in CALLS[0], CALLS)
r = run([], "https://calendar.google.com/?ical=javascript:alert(1)")
check("calendar: something that isn't an address is refused", "not an address" in r.html)

# ===================================================================== translate
tr = lambda piece: [[[f"[fr:{piece.strip()[:12]}]", piece, None, None, 10]], None, "en"]
r = run([], "https://translate.google.com/")
check("translate: the form, with languages and a text box", 'name="text"' in r.html and '<option value="fr"' in r.html and "Detect language" in r.html and not CALLS)
r = run([("translate_a/single", tr("Hello world"))], "https://translate.google.com/?sl=auto&tl=fr&text=Hello+world")
check("translate: asks Google's endpoint with the languages and text", "sl=auto" in CALLS[0] and "tl=fr" in CALLS[0] and "q=Hello+world" in CALLS[0], CALLS)
check("translate: shows the result, the language names, the detected language", "[fr:Hello world]" in r.html and "French" in r.html and "translated from English" in r.html)
check("translate: a swap link", "Swap languages" in r.html and "sl=fr" in r.html and "tl=en" in r.html)
check("translate: the chosen languages are selected in the form", '<option value="fr" selected>' in r.html and '<option value="auto" selected>' in r.html)
t = text_of(r.html)
check("translate: draws readably", "[fr:Hello world]" in t and "Translate" in t, t[:300])
long_text = "Sentence number one is here. " * 120
r = run([("translate_a/single", lambda: None)] and [("translate_a/single", tr("chunk"))], "https://translate.google.com/?tl=de&text=" + urllib.parse.quote(long_text))
check("translate: long text goes in several requests, each under the size cap", 2 <= len(CALLS) <= 6 and all(len(urllib.parse.parse_qs(urllib.parse.urlsplit(c).query)["q"][0]) <= google.CHUNK for c in CALLS), len(CALLS))
r = run([("translate_a/single", ("", 429))], "https://translate.google.com/?tl=fr&text=hi")
check("translate: 429 says wait", "too many translations" in r.html)
r = run([("translate_a/single", ("<html>captcha</html>", 200))], "https://translate.google.com/?tl=fr&text=hi")
check("translate: an unreadable answer is reported", "answer this browser" in r.html)
r = run([("translate_a/single", OSError("no network"))], "https://translate.google.com/?tl=fr&text=hi")
check("translate: network trouble is reported", "Could not reach Google Translate" in r.html)
r = run([("translate_a/single", tr("x"))], "https://translate.google.com/?sl=bogus&tl=auto&text=hi")
check("translate: bad language codes fall back to detect / English", "sl=auto" in CALLS[0] and "tl=en" in CALLS[0])
check("chunks(): sizes, no text lost", "".join(google.chunks(long_text)) == long_text and all(len(c) <= google.CHUNK for c in google.chunks(long_text)) and google.chunks("short") == ["short"])

# ===================================================================== news
RSS = ('<?xml version="1.0"?><rss><channel><title>Google News</title>'
       '<item><title>Rates held steady - Reuters</title><link>{L1}</link><pubDate>Fri, 11 Dec 2026 10:00:00 GMT</pubDate><source url="https://www.reuters.com">Reuters</source></item>'
       '<item><title>Local team wins &amp; celebrates - The Herald</title><link>https://news.google.com/rss/articles/CBMiXXXXXXXXXXXX?oc=5</link><pubDate>Fri, 11 Dec 2026 09:00:00 GMT</pubDate><source url="https://herald.example">The Herald</source></item>'
       '</channel></rss>')
tok = base64.urlsafe_b64encode(b'\x08\x13"\x32https://publisher.example/story/1?id=7\xd2\x01\x00').decode().rstrip("=")
L1 = f"https://news.google.com/rss/articles/{tok}?oc=5"
RSS = RSS.replace("{L1}", L1)
items = google.parse_rss(RSS)
check("rss: titles lose the ' - Source' tail, entities decode", items[0][0] == "Rates held steady" and items[1][0] == "Local team wins & celebrates" and items[0][3] == "Reuters" and items[0][4] == "https://www.reuters.com")
check("an old-style google news link carries the publisher's address", google.decode_news_link(L1) == "https://publisher.example/story/1?id=7", google.decode_news_link(L1))
check("a newer one can't be opened here and is left alone", google.decode_news_link("https://news.google.com/rss/articles/CBMiXXXXXXXXXXXX?oc=5").startswith("https://news.google.com/rss/articles/CBMi"))
P = urllib.parse.urlsplit
check("feed address: top stories, with the edition", google.news_feed_url(P("https://news.google.com/"))[0] == "https://news.google.com/rss?hl=en-US&gl=US&ceid=US%3Aen")
check("feed address: search keeps the words", "rss/search?q=solar+power" in google.news_feed_url(P("https://news.google.com/search?q=solar+power"))[0])
check("feed address: a section", google.news_feed_url(P("https://news.google.com/headlines/section/topic/WORLD"))[0].startswith("https://news.google.com/rss/headlines/section/topic/WORLD?"))
check("feed address: another country", "gl=DE" in google.news_feed_url(P("https://news.google.com/?hl=de&gl=DE&ceid=DE:de"))[0])
r = run([("/rss", RSS)], "https://news.google.com/")
check("news: stories as links, with source and age", 'href="https://publisher.example/story/1?id=7"' in r.html and "Rates held steady" in r.html and "Reuters" in r.html and "ago" in r.html)
check("news: a story whose link can't be unwrapped gets the site link", 'href="https://herald.example">[The Herald]' in r.html, r.html)
check("news: sections and a search box", "headlines/section/topic/BUSINESS" in r.html and 'name="q"' in r.html and r.title == "Google News - Top stories", r.title)
t = text_of(r.html)
check("news: draws readably", "Rates held steady" in t and "Reuters" in t, t[:300])
r = run([("/rss", ("blocked", 403))], "https://news.google.com/")
check("news: an unreadable answer is reported", "did not give a news feed" in r.html)
r = run([("/rss", OSError("down"))], "https://news.google.com/")
check("news: network trouble is reported", "Could not reach Google News" in r.html)

# ===================================================================== routing
with tempfile.TemporaryDirectory() as d:
    loader = router.Loader(router.Profile(d))
    check("sites.load: forms and other docs.google.com paths are left to the ordinary loader", sites.load(loader, "https://docs.google.com/forms/d/e/abc/viewform") is None)
    check("sites.load: news.google.com/rss and article addresses are not intercepted", google.load(loader, "https://news.google.com/rss/articles/CBMi123") is None and google.load(loader, "https://news.google.com/rss?hl=en") is None)
    check("sites.load: an ordinary site is untouched", sites.load(loader, "https://example.com/page") is None)
    check("sites.GOOGLE_APP_HOSTS covers the adapters", {"docs.google.com", "drive.google.com", "calendar.google.com", "translate.google.com", "news.google.com"} <= sites.GOOGLE_APP_HOSTS)
    h = loader.load("about:home").html
    check("home page links to mail and the Google apps", "about:mail" in h and "news.google.com" in h and "translate.google.com" in h and "calendar.google.com" in h)
print("\nALL PASSED" if ok else "\nSOME FAILED"); sys.exit(0 if ok else 1)
