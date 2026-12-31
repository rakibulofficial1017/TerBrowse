"""Checks the YouTube adapter against pages shaped like YouTube's own data (no network needed).
   Run:  python test_youtube.py"""
import io, json, os, sys, tempfile, urllib.request
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import helper, router, youtube

def runs(t): return {"runs": [{"text": t}]}

SEARCH = {
 "responseContext": {"junk": 1},
 "contents": {"twoColumnSearchResultsRenderer": {"primaryContents": {"sectionListRenderer": {"contents": [
   {"itemSectionRenderer": {"contents": [
     {"adSlotRenderer": {"videoRenderer": {"videoId": "ADADADADADA", "title": runs("BUY NOW")}}},
     {"videoRenderer": {"videoId": "dQw4w9WgXcQ", "title": runs("Never Gonna Give You Up"),
        "ownerText": {"runs": [{"text": "Rick Astley", "navigationEndpoint": {"browseEndpoint": {"canonicalBaseUrl": "/@RickAstley"}}}]},
        "viewCountText": {"simpleText": "1.5B views"}, "publishedTimeText": {"simpleText": "14 years ago"},
        "lengthText": {"simpleText": "3:33"}, "descriptionSnippet": runs("The official video")}},
     {"lockupViewModel": {"contentId": "abcdefghijk", "contentType": "LOCKUP_CONTENT_TYPE_VIDEO",
        "metadata": {"lockupMetadataViewModel": {"title": {"content": "Lockup style video"},
          "metadata": {"contentMetadataViewModel": {"metadataRows": [{"metadataParts": [{"text": {"content": "Some Channel"}}]},
             {"metadataParts": [{"text": {"content": "12K views"}}, {"text": {"content": "2 days ago"}}]}]}}}},
        "contentImage": {"thumbnailViewModel": {"overlays": [{"thumbnailBottomOverlayViewModel": {"badges": [{"thumbnailBadgeViewModel": {"text": "10:01"}}]}}]}}}},
     {"channelRenderer": {"channelId": "UC123", "title": {"simpleText": "A Channel"}, "subscriberCountText": {"simpleText": "1M subscribers"}}},
     {"playlistRenderer": {"playlistId": "PL999", "title": {"simpleText": "Best of"}, "videoCount": "12"}},
     {"shelfRenderer": {"title": {"simpleText": "People also watched"}, "content": {"verticalListRenderer": {"items": [
        {"videoRenderer": {"videoId": "zzzzzzzzzzz", "title": runs("Shelf video")}}]}}}},
   ]}}]}}}}}

def page_with(data, player=None):
    html = "<html><head><title>x</title></head><body><script>var ytInitialData = " + json.dumps(data) + ";</script>"
    if player: html += "<script>var ytInitialPlayerResponse = " + json.dumps(player) + ";</script>"
    return html + "<script>" + "x" * 50 + "</script></body></html>"

ok = True
def check(name, cond):
    global ok; ok &= bool(cond); print(("PASS " if cond else "FAIL ") + name)

built = youtube.build("https://www.youtube.com/results?search_query=rick", page_with(SEARCH))
check("search page understood", built is not None)
title, body = built
check("title is the search", title == "Search: rick")
check("classic video found", "Never Gonna Give You Up" in body and "watch?v=dQw4w9WgXcQ" in body)
check("channel / views / age / length shown", all(x in body for x in ("Rick Astley", "1.5B views", "14 years ago", "3:33")))
check("new lockup video found", "Lockup style video" in body and "Some Channel" in body and "10:01" in body and "12K views" in body)
check("channel and playlist cards", "[channel]" in body and "playlist?list=PL999" in body)
check("shelf heading and its video", "People also watched" in body and "Shelf video" in body)
check("ads are left out", "BUY NOW" not in body)
check("search box keeps the query", 'value="rick"' in body)

# it must render with the real renderer too
helper.ANSI_OK = True; helper.set_viewport(100, 40); helper.STYLES.clear()
text = helper.visible(str(helper.parse_html_to_terminal(router._page(title, body) if False else youtube._page(title, body))))
check("renders in the terminal renderer", "Never Gonna Give You Up" in text and "Rick Astley" in text)

PLAYER = {"playabilityStatus": {"status": "OK"},
          "videoDetails": {"videoId": "dQw4w9WgXcQ", "title": "Never Gonna Give You Up", "author": "Rick Astley",
                           "viewCount": "1500000000", "lengthSeconds": "213", "shortDescription": "The official video.\nLine two"},
          "streamingData": {"formats": [{"itag": 18, "url": "https://rr1.googlevideo.com/videoplayback?a=1", "mimeType": 'video/mp4; codecs="avc1"', "height": 360},
                                        {"itag": 22, "url": "https://rr1.googlevideo.com/videoplayback?a=2", "mimeType": 'video/mp4; codecs="avc1"', "height": 720},
                                        {"itag": 99, "signatureCipher": "s=abc&url=x", "mimeType": "video/mp4", "height": 1080}]}}
WATCH = {"contents": {"twoColumnWatchNextResults": {"secondaryResults": {"secondaryResults": {"results": [
    {"compactVideoRenderer": {"videoId": "relatedvid01", "title": {"simpleText": "A related video"}}},
    {"compactVideoRenderer": {"videoId": "dQw4w9WgXcQ", "title": {"simpleText": "Itself"}}}]}}}}}
built = youtube.build("https://www.youtube.com/watch?v=dQw4w9WgXcQ", page_with(WATCH, PLAYER), use_ytdlp=False)
check("watch page understood", built is not None)
title, body = built
check("watch: title, author, views, length", all(x in body for x in ("Never Gonna Give You Up", "Rick Astley", "1,500,000,000 views", "3:33")))
check("watch: plays the 720p stream with a direct address", 'src="https://rr1.googlevideo.com/videoplayback?a=2"' in body)
import shutil as _sh, youtube as _y
_y._ytdlp_commands = lambda: [["fake-yt-dlp"]]
_, _b = youtube.build("https://www.youtube.com/watch?v=dQw4w9WgXcQ", page_with(WATCH, PLAYER))
check("watch: with yt-dlp the video plays through it (watch address, no 403-prone stream)", 'src="https://www.youtube.com/watch?v=dQw4w9WgXcQ"' in _b and "googlevideo" not in _b)
_y._ytdlp_commands = lambda: []
check("watch: description and related, not itself", "Line two" in body and "A related video" in body and "Itself" not in body)
blocked = dict(PLAYER, playabilityStatus={"status": "LOGIN_REQUIRED", "reason": "Sign in to confirm your age"})
_, body = youtube.build("https://www.youtube.com/watch?v=x", page_with(WATCH, blocked), use_ytdlp=False)
check("watch: says why a video can't play", "Sign in to confirm your age" in body and "<video" not in body)
nostream = json.loads(json.dumps(PLAYER)); nostream["streamingData"]["formats"] = [{"signatureCipher": "s=1", "mimeType": "video/mp4", "height": 360}]
_, body = youtube.build("https://www.youtube.com/watch?v=x", page_with(WATCH, nostream), use_ytdlp=False)
check("watch: no direct stream -> says so", "did not give this browser a stream" in body)

check("home with no feed still gives a search page", youtube.build("https://www.youtube.com/", page_with({"contents": {}}))[1].count("search_query") >= 1)
check("unknown page -> falls back (None)", youtube.build("https://www.youtube.com/about", "<html>nothing</html>") is None)
check("escaped JSON.parse form", youtube.extract("<script>var ytInitialData = JSON.parse('\\x7b\\x22a\\x22:1\\x7d');</script>")[0] == {"a": 1})
check("window[...] form", youtube.extract('<script>window["ytInitialData"] = {"b": 2};</script>')[0] == {"b": 2})
check("short links redirect", youtube.redirect_for("https://youtu.be/dQw4w9WgXcQ?t=5") == "https://www.youtube.com/watch?v=dQw4w9WgXcQ"
      and youtube.redirect_for("https://www.youtube.com/shorts/dQw4w9WgXcQ").endswith("watch?v=dQw4w9WgXcQ"))
check("is_youtube", youtube.is_youtube("https://www.youtube.com/") and youtube.is_youtube("https://youtu.be/x") and not youtube.is_youtube("https://notyoutube.com/"))

# end to end through the real Loader, with the network replaced by a canned response
class Fake:
    def __init__(self, url, body): self._u, self._b, self.status, self.code = url, body.encode(), 200, 200; self.headers = {"Content-Type": "text/html; charset=utf-8"}
    def geturl(self): return self._u
    def read(self, n=-1): return self._b
    def __enter__(self): return self
    def __exit__(self, *a): return False
with tempfile.TemporaryDirectory() as d:
    loader = router.Loader(router.Profile(d))
    sent = {}
    def fake_open(url, method="GET", body=None, headers=None, referer=None, kind="document", timeout=20):
        sent.update(headers or {}); return Fake(url, page_with(SEARCH))
    loader._open = fake_open
    res = loader.load("https://www.youtube.com/results?search_query=rick")
    check("Loader: search served through the adapter", "Never Gonna Give You Up" in res.html and not res.error)
    check("Loader: consent cookie sent", "SOCS=" in sent.get("Cookie", ""))
    check("Loader: short link redirects", loader.load("https://youtu.be/dQw4w9WgXcQ").redirect.endswith("watch?v=dQw4w9WgXcQ"))
    loader._open = lambda *a, **k: Fake("https://consent.youtube.com/m?continue=x", "<html><body>Before you continue</body></html>")
    check("Loader: consent wall falls back to the ordinary page", "Before you continue" in loader.load("https://www.youtube.com/").html)
print("\nALL PASSED" if ok else "\nSOME FAILED"); sys.exit(0 if ok else 1)
