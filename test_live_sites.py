"""Checks live streams, faster downloads and the other-site adapters (no network needed; a fake yt-dlp stands in).
   Run:  python test_live_sites.py"""
import json, os, sys, tempfile, textwrap, threading, time, subprocess, shutil
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import helper, router, youtube, sites, live, video

ok = True
def check(name, cond, extra=""):
    global ok; ok &= bool(cond); print(("PASS " if cond else "FAIL ") + name + (f"   [{extra}]" if extra and not cond else ""))

def runs(t): return {"runs": [{"text": t}]}
def page_with(data, player=None):
    html = "<html><head><title>x</title></head><body><script>var ytInitialData = " + json.dumps(data) + ";</script>"
    if player: html += "<script>var ytInitialPlayerResponse = " + json.dumps(player) + ";</script>"
    return html + "<script>" + "x" * 50 + "</script></body></html>"

# ============================================================================================ YouTube: LIVE in listings
SEARCH = {"contents": {"sectionListRenderer": {"contents": [{"itemSectionRenderer": {"contents": [
    {"videoRenderer": {"videoId": "LIVEAAAAAAA", "title": runs("24/7 lofi radio"), "viewCountText": runs("12,345 watching"),
        "ownerText": runs("Lofi Girl"), "thumbnailOverlays": [{"thumbnailOverlayTimeStatusRenderer": {"style": "LIVE", "text": runs("LIVE")}}]}},
    {"videoRenderer": {"videoId": "LIVEBBBBBBB", "title": runs("Badge style live"), "badges": [{"metadataBadgeRenderer": {"style": "BADGE_STYLE_TYPE_LIVE_NOW", "label": "LIVE"}}]}},
    {"videoRenderer": {"videoId": "UPCOMINGCCC", "title": runs("Starts tomorrow"), "badges": [{"metadataBadgeRenderer": {"style": "BADGE_STYLE_TYPE_UPCOMING"}}]}},
    {"videoRenderer": {"videoId": "NORMALDDDDD", "title": runs("Ordinary"), "lengthText": {"simpleText": "3:33"}, "viewCountText": runs("5 views")}},
    {"lockupViewModel": {"contentId": "LOCKUPLIVE1", "contentType": "LOCKUP_CONTENT_TYPE_VIDEO", "metadata": {"lockupMetadataViewModel": {
        "title": {"content": "Lockup live"}, "metadata": {"contentMetadataViewModel": {"metadataRows": [
            {"metadataParts": [{"text": {"content": "Chan"}}]}, {"metadataParts": [{"text": {"content": "3.2K watching"}}]}]}}}}}},
]}}]}}}
title, body = youtube.build("https://www.youtube.com/results?search_query=lofi", page_with(SEARCH))
items = [i for i in youtube.collect(SEARCH) if not isinstance(i, tuple)]
by_id = {i["id"]: i for i in items}
check("overlay-style live detected", by_id["LIVEAAAAAAA"]["live"])
check("badge-style live detected", by_id["LIVEBBBBBBB"]["live"])
check("upcoming is not live", not by_id["UPCOMINGCCC"]["live"])
check("ordinary video is not live", not by_id["NORMALDDDDD"]["live"] and by_id["NORMALDDDDD"]["length"] == "3:33")
check("lockup 'watching' means live", by_id["LOCKUPLIVE1"]["live"])
check("listing shows [LIVE] tags", body.count("[LIVE]") == 3, body.count("[LIVE]"))
check("header links to the live filter", "sp=EgJAAQ%253D%253D" in body and "search_query=lofi" in body)

# ============================================================================================ YouTube: the watch page of a live stream
LIVE_PLAYER = {"playabilityStatus": {"status": "OK"},
               "videoDetails": {"videoId": "LIVEAAAAAAA", "title": "24/7 lofi radio", "author": "Lofi Girl", "viewCount": "12345",
                                "isLive": True, "isLiveContent": True, "shortDescription": "music"},
               "streamingData": {"hlsManifestUrl": "https://manifest.googlevideo.com/api/manifest/hls_variant/x/master.m3u8"}}
_y_cmds = youtube._ytdlp_commands
youtube._ytdlp_commands = lambda: []
url = "https://www.youtube.com/watch?v=LIVEAAAAAAA"
t, b = youtube.build(url, page_with({}, LIVE_PLAYER))
check("live watch page: LIVE mark, watching count", "● LIVE" in b and "12,345 watching" in b)
check("live watch page: <video> on the watch address", f'<video src="{url}"' in b)
check("live watch page: works from the page's own HLS address, even without yt-dlp", live.lookup(url) and live.lookup(url)["hls"].endswith("master.m3u8"))
check("live watch page: registered as LIVE", live.lookup(url)["label"] == "LIVE")
check("live watch page: nothing to prefetch", not youtube.LAST_WATCH)
check("live watch page: does not promise a download first", "downloaded with yt-dlp" not in b)
nohls = json.loads(json.dumps(LIVE_PLAYER)); del nohls["streamingData"]
t, b = youtube.build(url, page_with({}, nohls))
check("live without HLS and without yt-dlp says so", "did not give this browser the live stream" in b)
offline = {"playabilityStatus": {"status": "LIVE_STREAM_OFFLINE", "reason": "This live event will begin in 2 hours."},
           "videoDetails": {"videoId": "LIVEAAAAAAA", "title": "Soon", "isLive": False, "isUpcoming": True}}
t, b = youtube.build(url, page_with({}, offline))
check("upcoming stream: says when, offers no player", "begin in 2 hours" in b and "<video" not in b and live.lookup(url) is None)
t, b = youtube.build("https://www.youtube.com/@lofigirl/live", page_with({}, LIVE_PLAYER))
check("/@channel/live shows the stream that is on air", "● LIVE" in b)
check("/@channel/live with nothing on air falls back to the ordinary loader", youtube.build("https://www.youtube.com/@x/live", page_with({"contents": {}})) is None)
check("/live/ID short links redirect", youtube.redirect_for("https://www.youtube.com/live/LIVEAAAAAAA?feature=share").endswith("watch?v=LIVEAAAAAAA"))

# an ordinary video after a live one clears the registration
VOD = {"playabilityStatus": {"status": "OK"}, "videoDetails": {"videoId": "LIVEAAAAAAA", "title": "Now a recording", "author": "A", "viewCount": "5", "lengthSeconds": "600"}}
youtube._ytdlp_commands = lambda: [["fake"]]
t, b = youtube.build(url, page_with({}, VOD))
check("same address as a recording: no longer live", live.lookup(url) is None and "downloaded" in b)
check("short recording: queued for prefetch", youtube.LAST_WATCH.get("prefetch") is True and youtube.LAST_WATCH.get("url") == url)
LONG = json.loads(json.dumps(VOD)); LONG["videoDetails"]["lengthSeconds"] = str(3 * 3600)
t, b = youtube.build(url, page_with({}, LONG))
check("3-hour video: streams, no prefetch", live.lookup(url) and live.lookup(url)["label"] == "STREAM" and live.lookup(url)["pipe_first"] and not youtube.LAST_WATCH.get("prefetch"))
youtube.STREAM_OVER_MINUTES = 0
t, b = youtube.build(url, page_with({}, LONG))
check("TUIBROWSER_YT_STREAM_OVER=0: always downloads", live.lookup(url) is None)
youtube.STREAM_OVER_MINUTES = 40
youtube._ytdlp_commands = _y_cmds

# ============================================================================================ downloads (with a fake yt-dlp)
tmp = tempfile.mkdtemp()
FAKE = os.path.join(tmp, "fake_ytdlp.py")
open(FAKE, "w").write(textwrap.dedent('''
    import sys, os, time, re
    a = sys.argv[1:]
    log = os.environ["FAKE_LOG"]
    open(log, "a").write(" ".join(a) + "\\n")
    out = a[a.index("-o") + 1]; folder = a[a.index("-P") + 1]; temp = [x for x in a if x.startswith("temp:")][0][5:]
    client = "tv" if "youtube:player_client=tv" in " ".join(a) else "default"
    if client != os.environ.get("FAKE_WORKS", "default"):
        print("ERROR: [youtube] abc: Sign in or other failure for " + client); sys.exit(1)
    name = out.replace("%(ext)s", "mp4")
    for p in (10, 40, 70, 100):
        print("[download]  %.1f%% of 5MiB" % p, flush=True); time.sleep(float(os.environ.get("FAKE_DELAY", "0.05")))
        if p == 40:                                                    # what yt-dlp leaves while it works
            open(os.path.join(temp, name + ".part"), "w").write("half")
            open(os.path.join(temp, name.replace(".mp4", ".f137.mp4")), "w").write("video-only")
    open(os.path.join(folder, name), "w").write("complete")
'''))
class Prof:
    def __init__(self, d): from pathlib import Path; self.cache = Path(d) / "cache"; self.cache.mkdir(parents=True, exist_ok=True)
class L:
    def __init__(self, d): self.profile = Prof(d); self.progress = None; self.marks = []
os.environ["FAKE_LOG"] = os.path.join(tmp, "log.txt")
youtube._ytdlp_commands = lambda: [[sys.executable, FAKE]]
V = "https://www.youtube.com/watch?v=dQw4w9WgXcQ"

check("cache key for YouTube / other", youtube.media_key(V) == "yt_dQw4w9WgXcQ" and youtube.media_key("https://vimeo.com/1").startswith("dl_"))
ld = L(tmp)
check("nothing cached at first", youtube.cached(ld, V) is None)
ld.progress = lambda label, done, total: ld.marks.append(done)
os.environ["FAKE_WORKS"] = "default"
p = youtube.download(ld, V, "Rick")
check("download returns the finished file", p.endswith("yt_dQw4w9WgXcQ.mp4") and open(p).read() == "complete")
check("progress reported", ld.marks and ld.marks[-1] == 100, ld.marks)
cmd = open(os.environ["FAKE_LOG"]).read()
check("asks for a small H.264 file (360p default)", "height<=360" in cmd and "vcodec^=avc1" in cmd)
check("parallel pieces + chunking", "-N 4" in cmd and "--http-chunk-size 10M" in cmd)
check("half-finished and merge pieces are kept out of the cache folder", sorted(f.name for f in ld.profile.cache.joinpath("media").iterdir() if f.is_file()) == ["yt_dQw4w9WgXcQ.mp4"])
check("a second request is instant (cache)", youtube.cached(ld, V) == p and youtube.download(ld, V) == p)
# a leftover half file must not count as finished
(ld.profile.cache / "media" / "yt_HALFHALFHAL.mp4.part").write_text("x")
check("a .part file is not a cache hit", youtube.cached(ld, "https://www.youtube.com/watch?v=HALFHALFHAL") is None)

# remembers the client that worked
os.environ["FAKE_WORKS"] = "tv"
open(os.environ["FAKE_LOG"], "w").close()
V2 = "https://www.youtube.com/watch?v=aaaaaaaaaaa"
youtube._GOOD_ATTEMPT[0] = 0
youtube.download(ld, V2)
first_run = open(os.environ["FAKE_LOG"]).read().strip().splitlines()
check("tries other clients when the first fails", len(first_run) == 2 and "player_client=tv" in first_run[1], len(first_run))
open(os.environ["FAKE_LOG"], "w").close()
V3 = "https://www.youtube.com/watch?v=bbbbbbbbbbb"
youtube.download(ld, V3)
second_run = open(os.environ["FAKE_LOG"]).read().strip().splitlines()
check("next video starts with the client that worked", len(second_run) == 1 and "player_client=tv" in second_run[0], second_run)
os.environ["FAKE_WORKS"] = "default"; youtube._GOOD_ATTEMPT[0] = 0

# prefetch, then a foreground download joins it instead of starting a second one
os.environ["FAKE_DELAY"] = "0.3"
open(os.environ["FAKE_LOG"], "w").close()
V4 = "https://www.youtube.com/watch?v=ccccccccccc"
youtube.prefetch(ld, V4)
youtube.prefetch(ld, V4)                                           # asking twice must not start twice
time.sleep(0.3)
ld.marks.clear()
p4 = youtube.download(ld, V4, "four")
runs_logged = open(os.environ["FAKE_LOG"]).read().strip().splitlines()
check("prefetch + play: yt-dlp ran once", len(runs_logged) == 1, runs_logged)
check("play joined the running download and showed its progress", p4.endswith(".mp4") and ld.marks and ld.marks[-1] >= 70, ld.marks)
# a newer prefetch replaces an older one
open(os.environ["FAKE_LOG"], "w").close()
V5, V6 = "https://www.youtube.com/watch?v=ddddddddddd", "https://www.youtube.com/watch?v=eeeeeeeeeee"
youtube.prefetch(ld, V5); time.sleep(0.15); youtube.prefetch(ld, V6)
for j in list(youtube._JOBS.values()): j.thread.join(5)
check("newer prefetch cancels the older one", youtube._JOBS[youtube.media_key(V5)].error == "replaced" and youtube.cached(ld, V6) and not youtube.cached(ld, V5))
# Esc while joined to a download
os.environ["FAKE_DELAY"] = "0.5"
V7 = "https://www.youtube.com/watch?v=fffffffffff"
youtube.prefetch(ld, V7)
def esc(label, done, total):
    if done >= 10: raise router.Cancelled()
ld.progress = esc
try: youtube.download(ld, V7); got = "no"
except router.Cancelled: got = "cancelled"
check("Esc while waiting cancels (and stops the background job)", got == "cancelled" and youtube._JOBS[youtube.media_key(V7)].cancel)
os.environ["FAKE_DELAY"] = "0.05"
for j in list(youtube._JOBS.values()): j.thread.join(5)
os.environ["TUIBROWSER_YT_PREFETCH"] = "0"
youtube.prefetch(ld, "https://www.youtube.com/watch?v=ggggggggggg")
check("TUIBROWSER_YT_PREFETCH=0 turns it off", youtube.media_key("https://www.youtube.com/watch?v=ggggggggggg") not in youtube._JOBS)
del os.environ["TUIBROWSER_YT_PREFETCH"]
youtube._ytdlp_commands = _y_cmds

# ============================================================================================ yt-dlp trouble: hints, clients, JavaScript runtime
FAKE2 = os.path.join(tmp, "fake_ytdlp2.py")
open(FAKE2, "w").write(textwrap.dedent("""
    import sys, os
    a = sys.argv[1:]
    open(os.environ["FAKE_LOG"], "a").write(" ".join(a) + "\\n")
    if "--version" in a:
        print(os.environ.get("FAKE_VERSION", "2025.01.01")); sys.exit(0)
    multi = any("player_client=default,web_safari" in x for x in a)
    if os.environ.get("FAKE_MODE") == "needs_multi" and multi:
        print("https://example.com/live/index.m3u8"); sys.exit(0)
    print("WARNING: [youtube] No supported JavaScript runtime could be found. Only deno is enabled by default.", file=sys.stderr)
    print("ERROR: [youtube] OvBnlw7Q27o: No video formats found!; please report this issue on https://github.com/yt-dlp", file=sys.stderr)
    sys.exit(1)
"""))
youtube._ytdlp_commands = lambda: [[sys.executable, FAKE2]]
youtube._VERSION.clear()
open(os.environ["FAKE_LOG"], "w").close()

# the same failure you saw: the hint says what to do
os.environ["FAKE_MODE"] = "fail"; os.environ["FAKE_VERSION"] = "2025.01.01"
_which = shutil.which
shutil.which = lambda name, *a, **k: None if name in ("deno", "node", "bun") else _which(name, *a, **k)
hint = live.hint_for("yt-dlp: ERROR: [youtube] OvBnlw7Q27o: No video formats found!; please report this issue")
check("hint for 'No video formats found': update yt-dlp", 'pip install -U "yt-dlp[default]"' in hint, hint)
check("hint knows the release is old", "days old" in hint, hint)
check("hint asks for Deno/Node when none is installed", "Deno" in hint and "Node.js" in hint, hint)
check("hint for a bot check: cookies", "TUIBROWSER_YT_COOKIES_FROM" in live.hint_for("ERROR: Sign in to confirm you're not a bot"))
check("no hint for unrelated trouble", live.hint_for("ERROR: HTTP 404") == "")
shutil.which = lambda name, *a, **k: "/usr/bin/" + name if name == "deno" else _which(name, *a, **k)
check("with Deno installed, no 'install Deno' advice", "install Deno" not in live.hint_for("No video formats found!"))
shutil.which = _which

# several YouTube clients are asked in one call, and yt-dlp's warnings are no longer hidden
os.environ["FAKE_MODE"] = "needs_multi"
addr, why = live._address_from_ytdlp("https://www.youtube.com/watch?v=OvBnlw7Q27o", 480)
log = open(os.environ["FAKE_LOG"]).read()
check("a stream is found when the multi-client call works", addr == "https://example.com/live/index.m3u8", (addr, why))
check("the first call asks several clients at once", "player_client=default,web_safari,mweb,tv,ios" in log and "--no-warnings" not in log, log)
check("the live pipe command asks them too, and keeps warnings visible", "player_client=default,web_safari" in " ".join(live.pipe_command("https://www.youtube.com/watch?v=OvBnlw7Q27o", 480)) and "--no-warnings" not in live.pipe_command("https://www.youtube.com/watch?v=OvBnlw7Q27o", 480))
check("other sites get no YouTube client flags", "player_client" not in " ".join(live.pipe_command("https://www.twitch.tv/x", 480)))
os.environ["FAKE_MODE"] = "fail"
addr, why = live._address_from_ytdlp("https://www.youtube.com/watch?v=OvBnlw7Q27o", 480)
check("when yt-dlp fails, the reason keeps its error AND the JavaScript warning", addr is None and "No video formats found" in why and "JavaScript runtime" in why, why)
os.environ["FAKE_MODE"] = "fail"; shutil.which = lambda name, *a, **k: None if name in ("deno", "node", "bun") else _which(name, *a, **k)
text = video.LiveSource._failure_text(type("S", (), {"CONNECT_SECONDS": 25, "cause": video.LiveSource.cause, "_write_log": lambda self, a: None})(),
                                      [("yt-dlp pipe", "pipe", ["x"], ["yt-dlp: ERROR: [youtube] OvBnlw7Q27o: No video formats found!"], False)])
check("the stream error message ends with what to do", "No video formats found" in text and "yt-dlp[default]" in text, text)
shutil.which = _which

# the JavaScript runtime: Deno is yt-dlp's default, Node has to be named (but only for a yt-dlp new enough to know the option)
def with_tools(have, version):
    youtube._VERSION.clear(); youtube._VERSION["v"] = version
    shutil.which = lambda name, *a, **k: (("/bin/" + name) if name in have else None) if name in ("deno", "node", "bun") else _which(name, *a, **k)
    try: return youtube._js_args()
    finally: shutil.which = _which
check("Deno installed: nothing extra", with_tools({"deno", "node"}, "2026.02.01") == [])
check("only Node installed: it is named", with_tools({"node"}, "2026.02.01") == ["--js-runtimes", "node"])
check("only Bun installed: it is named", with_tools({"bun"}, "2026.02.01") == ["--js-runtimes", "bun"])
check("an old yt-dlp is not given an option it doesn't know", with_tools({"node"}, "2025.06.01") == [])
check("no runtime at all: nothing extra", with_tools(set(), "2026.02.01") == [])
os.environ["TUIBROWSER_YT_JS"] = "node:C:\\tools\\node.exe"
check("TUIBROWSER_YT_JS overrides", youtube._js_args() == ["--js-runtimes", "node:C:\\tools\\node.exe"])
del os.environ["TUIBROWSER_YT_JS"]
youtube._VERSION.clear(); youtube._VERSION["v"] = "2026.02.01"
shutil.which = lambda name, *a, **k: (("/bin/node" if name == "node" else None) if name in ("deno", "node", "bun") else _which(name, *a, **k))
check("_common_args includes the Node choice", youtube._common_args()[-2:] == ["--js-runtimes", "node"], youtube._common_args())
shutil.which = _which
youtube._VERSION.clear(); youtube._ytdlp_commands = _y_cmds

# --doctor
import io, contextlib, doctor
youtube._ytdlp_commands = lambda: [[sys.executable, FAKE2]]; youtube._VERSION.clear(); os.environ["FAKE_VERSION"] = "2025.01.01"
buf = io.StringIO()
with contextlib.redirect_stdout(buf): doctor.run("https://www.youtube.com/watch?v=OvBnlw7Q27o")
out = buf.getvalue()
check("doctor: reports versions, runtimes and what to do", "yt-dlp version" in out and "days old" in out and "JavaScript runtime" in out and "-U" in out, out[:400])
check("doctor: asks yt-dlp what it sees at the address", "What yt-dlp sees at https://www.youtube.com/watch?v=OvBnlw7Q27o" in out and "No video formats found" in out, out[-300:])
youtube._ytdlp_commands = _y_cmds; youtube._VERSION.clear()

# ============================================================================================ other sites
class Fake:
    def __init__(self, url, body, status=200): self._u, self._b, self.status, self.code = url, body if isinstance(body, bytes) else body.encode(), status, status; self.headers = {"Content-Type": "application/json"}
    def geturl(self): return self._u
    def read(self, n=-1): return self._b
    def __enter__(self): return self
    def __exit__(self, *a): return False
with tempfile.TemporaryDirectory() as d:
    loader = router.Loader(router.Profile(d))
    seen = []
    def respond(table):
        def fake_open(url, method="GET", body=None, headers=None, referer=None, kind="document", timeout=20):
            seen.append(url)
            for key, (status, payload) in table.items():
                if key in url: return Fake(url, json.dumps(payload), status)
            raise OSError("unexpected request " + url)
        return fake_open
    # Google, Reddit
    r = loader.load("https://www.google.com/search?q=cats+and+dogs")
    check("Google search -> DuckDuckGo html", r.redirect == "https://html.duckduckgo.com/html/?q=cats+and+dogs", r.redirect)
    check("Google home -> browser home", loader.load("https://www.google.com/").redirect == "about:home")
    check("Reddit -> old.reddit.com (path and query kept)", loader.load("https://www.reddit.com/r/python/comments/abc/title/?sort=new").redirect == "https://old.reddit.com/r/python/comments/abc/title/?sort=new")
    check("redd.it short link", loader.load("https://redd.it/abc123").redirect == "https://old.reddit.com/comments/abc123")
    # X / Twitter
    TWEET = {"code": 200, "tweet": {"text": "hello <world> & friends", "created_at": "Mon Jan 05 10:00:00 +0000 2026", "likes": 1234, "retweets": 56, "replies": 7, "views": 99000,
             "author": {"name": "Ada", "screen_name": "ada"}, "media": {"all": [{"type": "photo", "url": "https://pbs.twimg.com/a.jpg"}, {"type": "video", "url": "https://video.twimg.com/v.mp4"}]},
             "quote": {"text": "quoted words", "author": {"name": "Bob", "screen_name": "bob"}, "url": "https://x.com/bob/status/2"}}}
    loader._open = respond({"api.fxtwitter.com/ada/status/1": (200, TWEET)})
    r = loader.load("https://x.com/ada/status/1?s=20")
    check("tweet: author, text (escaped), numbers", "Ada" in r.html and "hello &lt;world&gt; &amp; friends" in r.html and "1,234 likes" in r.html and "99,000 views" in r.html)
    check("tweet: photo and video found", 'src="https://pbs.twimg.com/a.jpg"' in r.html and '<video src="https://video.twimg.com/v.mp4"' in r.html)
    check("tweet: quote shown", "Quoting Bob" in r.html and "quoted words" in r.html)
    check("tweet: title is readable", r.title.startswith("Ada (@ada): hello"), r.title)
    check("twitter.com works the same", "Ada" in loader.load("https://twitter.com/ada/status/1").html)
    loader._open = respond({"api.fxtwitter.com/ada": (200, {"code": 200, "user": {"name": "Ada L", "screen_name": "ada", "description": "bio text", "followers": 1500, "following": 10, "tweets": 42, "location": "London"}})})
    r = loader.load("https://x.com/ada")
    check("profile: name, bio, counts", "Ada L" in r.html and "bio text" in r.html and "1,500 followers" in r.html and "London" in r.html)
    loader._open = respond({"api.fxtwitter.com/ghost/status/9": (404, {"code": 404, "message": "Tweet not found"})})
    r = loader.load("https://x.com/ghost/status/9")
    check("missing post: says so", "can't be shown" in r.html and "Tweet not found" in r.html)
    r = loader.load("https://x.com/search?q=cats")
    check("X search: explains and offers a web search", "needs a login" in r.html and "site:x.com cats" in r.html)
    check("X home: no API request for reserved names", "home" not in " ".join(seen))
    # yt-dlp sites
    check("host matching", sites.ytdlp_site("https://m.twitch.tv/x") == "Twitch" and sites.ytdlp_site("https://nottwitch.tv/x") is None and sites.ytdlp_site("https://clips.vimeo.com/x") == "Vimeo")
    check("is_ytdlp_url: page yes, front page no", sites.is_ytdlp_url("https://www.tiktok.com/@a/video/1") and not sites.is_ytdlp_url("https://www.tiktok.com/"))
    r = loader.load("https://www.twitch.tv/")
    check("site front page: explains, no yt-dlp call", "JavaScript app" in r.html)
    INFO = {"title": "Speedrun marathon", "uploader": "someone", "is_live": True, "live_status": "is_live", "concurrent_view_count": 4321, "description": "all day"}
    sites.ytdlp_info = lambda u, timeout=45: (INFO, "")
    r = loader.load("https://www.twitch.tv/someone")
    check("Twitch live page: LIVE, watching, video tag", "● LIVE" in r.html and "4,321 watching" in r.html and '<video src="https://www.twitch.tv/someone"' in r.html)
    check("Twitch live page: registered for the live player", live.lookup("https://www.twitch.tv/someone")["label"] == "LIVE")
    sites.ytdlp_info = lambda u, timeout=45: ({"title": "A reel", "uploader": "u", "duration": 75, "view_count": 1000000, "upload_date": "20260102"}, "")
    r = loader.load("https://www.tiktok.com/@u/video/123")
    check("TikTok page: title, views, date, length, download wording", "A reel" in r.html and "1,000,000 views" in r.html and "2026-01-02" in r.html and "1:15" in r.html and "downloaded with yt-dlp" in r.html)
    check("TikTok page: not a live stream", live.lookup("https://www.tiktok.com/@u/video/123") is None)
    sites.ytdlp_info = lambda u, timeout=45: ({"title": "Marathon", "duration": 5 * 3600}, "")
    loader.load("https://vimeo.com/99")
    check("very long video elsewhere streams too", live.lookup("https://vimeo.com/99")["label"] == "STREAM")
    sites.ytdlp_info = lambda u, timeout=45: ({"title": "A song", "uploader": "band", "duration": 200}, "")
    r = loader.load("https://soundcloud.com/band/song")
    check("SoundCloud gets an <audio> tag", '<audio src="https://soundcloud.com/band/song"' in r.html)
    sites.ytdlp_info = lambda u, timeout=45: (None, "[twitch:stream] gone: The channel is not currently live")
    r = loader.load("https://www.twitch.tv/gone")
    check("offline channel: says so kindly", "not currently live" in r.html and "not live right now" in r.html)
    sites.ytdlp_info = lambda u, timeout=45: (None, "[Instagram] x: Login required. Use --cookies-from-browser")
    r = loader.load("https://www.instagram.com/p/abc/")
    check("login wall: tells how to give yt-dlp the login", "TUIBROWSER_YT_COOKIES_FROM" in r.html)
    sites.ytdlp_info = lambda u, timeout=45: (None, "yt-dlp is needed for this site (pip install yt-dlp).")
    check("no yt-dlp: page says what to install", "pip install yt-dlp" in loader.load("https://vimeo.com/5").html)
    # fetch_media routes to yt-dlp for these sites
    called = []
    youtube.download = lambda ld, u, label="video", attempts=None: called.append((u, attempts)) or "/tmp/x.mp4"
    loader.fetch_media("https://www.tiktok.com/@u/video/123", "video")
    check("fetch_media sends a TikTok page to yt-dlp (no client juggling)", called == [("https://www.tiktok.com/@u/video/123", [[]])], called)
    # unrelated sites untouched
    check("ordinary site is not touched by the adapters", sites.load(loader, "https://example.com/") is None)

# ============================================================================================ the live player, end to end
if shutil.which("ffmpeg") and video.np is not None:
    d = tempfile.mkdtemp()
    subprocess.run(["ffmpeg", "-hide_banner", "-loglevel", "error", "-f", "lavfi", "-i", "testsrc2=size=320x180:rate=25", "-t", "4", "-c:v", "libx264",
                    "-preset", "ultrafast", "-g", "25", "-f", "hls", "-hls_time", "1", "-hls_list_size", "0", os.path.join(d, "stream.m3u8")], check=True)
    playlist = os.path.join(d, "stream.m3u8")
    live.register("https://example.org/live1", hls=playlist, title="Local test", label="LIVE")
    import browser as B
    class Scr:
        def invalidate(self): pass
    class Fakebrowser:
        cols, rows = 100, 30
        status = ""; need_draw = False; screen = Scr(); player = None
        def set_status(self, t, s=4): self.status = t
    fb = Fakebrowser()
    B.Browser.play_live(fb, "https://example.org/live1", "Local test", live.lookup("https://example.org/live1"))
    check("browser.play_live starts a LivePlayer", isinstance(fb.player, video.LivePlayer) and fb.status == "", fb.status)
    t0 = time.monotonic(); screen = None
    while time.monotonic() - t0 < 20 and fb.player.frame is None:
        screen = fb.player.render(100, 30); time.sleep(0.1)
    check("player shows live frames (through live.candidates and ffmpeg)", fb.player.frame is not None and len(screen) == 30)
    check("frames are the terminal's size", fb.player.frame.shape[1] <= 320 and fb.player.frame.shape[0] == 58, fb.player.frame.shape)
    fb.player.close()

    # ---------------------------------------------------------------- when a stream can't be opened: say why
    import http.server, socketserver
    video.LiveSource.LOG_PATH = os.path.join(tempfile.mkdtemp(), "live-debug.log")
    def attempt(*cands):
        src = video.LiveSource(lambda notify: iter(cands), 80, 40, want_audio=False)
        t0 = time.monotonic()
        while time.monotonic() - t0 < 40 and src.number < 3 and not src.error: time.sleep(0.1)
        return src
    notlist = os.path.join(d, "bad.m3u8"); open(notlist, "w").write("<html>not a playlist</html>")
    s1 = attempt(("url", notlist, "page stream"))
    check("failed stream: the message names the attempt and the cause", s1.error and "page stream" in s1.error and "Invalid data" in s1.error, s1.error)
    check("failed stream: a full log is written and pointed to", "details:" in s1.error and "bad.m3u8" in open(video.LiveSource.LOG_PATH).read())
    check("failed stream: the lenient HLS retry was also tried", "lenient" in s1.error, s1.error); s1.close()
    class Deny(http.server.BaseHTTPRequestHandler):
        def do_GET(self): self.send_response(403); self.end_headers(); self.wfile.write(b"no")
        def log_message(self, *a): pass
    srv = socketserver.TCPServer(("127.0.0.1", 0), Deny); threading.Thread(target=srv.serve_forever, daemon=True).start()
    s2 = attempt(("url", f"http://127.0.0.1:{srv.server_address[1]}/x/index.m3u8", "page stream"))
    check("HTTP 403 is reported as 403, not as 'invalid data'", s2.error and "403" in s2.error, s2.error); s2.close(); srv.shutdown()
    fake = os.path.join(d, "fake_ytdlp.py"); open(fake, "w").write("import sys\nprint(\"ERROR: [youtube] x: Sign in to confirm you're not a bot\", file=sys.stderr)\nsys.exit(1)\n")
    s3 = attempt(("url", notlist, "page stream"), ("pipe", [sys.executable, fake], "yt-dlp pipe"))
    check("every attempt is listed, yt-dlp's own error included", s3.error and "page stream:" in s3.error and "yt-dlp pipe:" in s3.error and "Sign in to confirm" in s3.error, s3.error)
    check("bot check: says how to give yt-dlp your login", "TUIBROWSER_YT_COOKIES_FROM" in s3.error); s3.close()
    s4 = attempt(("url", notlist, "page stream"), ("url", playlist, "yt-dlp address"))
    check("a later working attempt rescues a failed first one", s4.number >= 3 and not s4.error, s4.error); s4.close()
    hang = os.path.join(d, "hang.py"); open(hang, "w").write("import time\ntime.sleep(60)\n")
    video.LiveSource.CONNECT_SECONDS = 2; t0 = time.monotonic()
    s5 = attempt(("pipe", [sys.executable, hang], "yt-dlp pipe"))
    check("a stream that never shows anything is given up on", s5.error and "no picture within 2s" in s5.error and time.monotonic() - t0 < 12, s5.error); s5.close()
    video.LiveSource.CONNECT_SECONDS = 25
    c = video.LiveSource.cause
    check("cause(): the HTTP status beats the generic last line", c(["ffmpeg: [https @ 0x1] HTTP error 403 Forbidden", "ffmpeg: Error opening input files: Invalid data found when processing input"]).startswith("HTTP error 403"))
else:
    print("SKIP live player test (needs ffmpeg and numpy)")

shutil.rmtree(tmp, ignore_errors=True)
print("\nALL PASSED" if ok else "\nSOME FAILED"); sys.exit(0 if ok else 1)
