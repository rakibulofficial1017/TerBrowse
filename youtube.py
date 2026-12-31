"""YouTube for the terminal browser.

youtube.com is a JavaScript application: its page is a shell that a few megabytes of script turn into the
real thing. This browser's JavaScript engine can't run that in any reasonable time, so instead of running it
we read what YouTube already put in the page for its own script (`ytInitialData`, `ytInitialPlayerResponse`)
and show it as a plain page: search results, channel and playlist listings, video details with related
videos, and a <video> the browser can play.

    youtube.load(loader, url)  ->  router.Resource, or None to let the ordinary page loader have a go

Nothing here depends on one exact page layout. YouTube changes its data often, so the code walks the JSON
looking for the few shapes that matter (a video id with a title) instead of following fixed paths.
"""
import hashlib
import html as _html
import json
import os
import re
import shutil
import subprocess
import sys
import threading
import urllib.parse

import live

HOSTS = {"youtube.com", "www.youtube.com", "m.youtube.com", "music.youtube.com", "youtu.be", "www.youtu.be",
         "youtube-nocookie.com", "www.youtube-nocookie.com"}
# YouTube's consent wall (shown in some countries) is skipped by this cookie, as other YouTube tools do.
COOKIE = "SOCS=CAI; PREF=hl=en&gl=US"
MAX_ITEMS = 80
LIVE_FILTER = "EgJAAQ%3D%3D"                  # YouTube's own 'Live' search filter (its sp= value)
STREAM_OVER_MINUTES = float(os.environ.get("TUIBROWSER_YT_STREAM_OVER", "40") or 0)    # longer videos stream, 0 = never
PREFETCH_MAX_SECONDS = 20 * 60                # videos up to this long start downloading as soon as their page opens

_SKIP_KEYS = {"responseContext", "frameworkUpdates", "topbar", "masthead", "trackingParams", "adSlotRenderer",
              "promotedSparklesWebRenderer", "displayAdRenderer", "adSlots", "playerAds", "adPlacements",
              "engagementPanels", "serviceTrackingParams", "webCommandMetadata", "loggingDirectives",
              "clickTrackingParams", "thumbnail", "thumbnails", "avatar", "banner", "contentImage"}
_VIDEO_RENDERERS = {"videoRenderer", "compactVideoRenderer", "gridVideoRenderer", "playlistVideoRenderer",
                    "playlistPanelVideoRenderer", "endScreenVideoRenderer", "reelItemRenderer", "videoWithContextRenderer"}
_SHELVES = {"shelfRenderer", "richShelfRenderer", "reelShelfRenderer", "horizontalCardListRenderer",
            "itemSectionRenderer", "gridRenderer"}


def is_youtube(url):
    try:
        parts = urllib.parse.urlsplit(url)
    except ValueError:
        return False
    return parts.scheme in ("http", "https") and (parts.hostname or "").lower() in HOSTS


# ---------------------------------------------------------------------------------------------- reading the data
def _json_after(page, pattern):
    """The JSON value that follows `pattern` (a regex ending just before the value), or None."""
    for m in re.finditer(pattern, page):
        start = m.end()
        while start < len(page) and page[start] in " \t\r\n":
            start += 1
        if page.startswith("{", start):
            try:
                return json.JSONDecoder().raw_decode(page, start)[0]
            except ValueError:
                continue
        if page[start:start + 11].startswith(("JSON.parse(", )) or page[start] in "'\"":
            m2 = re.match(r"""(?:JSON\.parse\()?(['"])(.*?)(?<!\\)\1""", page[start:start + 8_000_000], re.S)
            if m2:
                raw = re.sub(r"\\x([0-9a-fA-F]{2})", lambda h: chr(int(h.group(1), 16)), m2.group(2))
                raw = raw.replace("\\'", "'").replace('\\"', '"') if m2.group(1) == "'" else raw
                try:
                    return json.loads(raw.replace("\\\\", "\\"))
                except ValueError:
                    continue
    return None


def extract(page):
    """(ytInitialData, ytInitialPlayerResponse) from a YouTube page's HTML; either may be None."""
    data = _json_after(page, r"""(?:window\[['"]ytInitialData['"]\]|\bytInitialData)\s*=""")
    player = _json_after(page, r"""(?:window\[['"]ytInitialPlayerResponse['"]\]|\bytInitialPlayerResponse)\s*=""")
    return data, player


def _text(node):
    """The words in one of YouTube's text objects ({simpleText}, {runs:[{text}]}, {content}) or a plain string."""
    if node is None:
        return ""
    if isinstance(node, str):
        return node
    if isinstance(node, dict):
        if "simpleText" in node:
            return str(node["simpleText"])
        if "runs" in node:
            return "".join(str(r.get("text", "")) for r in node["runs"] if isinstance(r, dict))
        if "content" in node and isinstance(node["content"], str):
            return node["content"]
        if "text" in node:
            return _text(node["text"])
    return ""


def _first_link(node):
    """/channel/..., /@name or /c/... found in a text object's runs."""
    if isinstance(node, dict):
        for run in node.get("runs", []) or []:
            ep = (run.get("navigationEndpoint") or {}) if isinstance(run, dict) else {}
            be = ep.get("browseEndpoint") or {}
            if be.get("canonicalBaseUrl") or be.get("browseId"):
                return be.get("canonicalBaseUrl") or "/channel/" + be["browseId"]
    return ""


def _dig(node, *keys):
    for k in keys:
        if isinstance(node, dict):
            node = node.get(k)
        elif isinstance(node, list) and isinstance(k, int) and -len(node) <= k < len(node):
            node = node[k]
        else:
            return None
    return node


def _renderer_is_live(r):
    """True for a stream that is on air right now (not an upcoming one, not a finished one)."""
    for ov in r.get("thumbnailOverlays") or []:
        ts = ov.get("thumbnailOverlayTimeStatusRenderer") if isinstance(ov, dict) else None
        if ts and str(ts.get("style", "")).upper() == "LIVE":
            return True
    for badge in r.get("badges") or []:
        if "LIVE" in str(_dig(badge, "metadataBadgeRenderer", "style") or "").upper():
            return True
    return bool(re.search(r"\bwatching\b", _text(r.get("viewCountText")), re.I)) and not r.get("lengthText")


def _video_from_renderer(r):
    vid = r.get("videoId")
    if not vid:
        return None
    title = _text(r.get("title")) or _text(r.get("headline")) or _text(_dig(r, "accessibility", "accessibilityData", "label"))
    if not title:
        return None
    byline = r.get("ownerText") or r.get("longBylineText") or r.get("shortBylineText") or r.get("bylineText")
    snippet = _text(r.get("descriptionSnippet")) or _text(_dig(r, "detailedMetadataSnippets", 0, "snippetText"))
    is_live = _renderer_is_live(r)
    return {"kind": "video", "id": vid, "title": title.strip(), "channel": _text(byline).strip(),
            "channel_url": _first_link(byline),
            "views": _text(r.get("viewCountText") or r.get("shortViewCountText")),
            "age": _text(r.get("publishedTimeText")),
            "length": "LIVE" if is_live else (_text(r.get("lengthText")) or _text(_dig(r, "thumbnailOverlays", 0, "thumbnailOverlayTimeStatusRenderer", "text"))),
            "live": is_live,
            "desc": snippet.strip()}


def _from_lockup(r):
    """The newer 'lockupViewModel' used for videos, playlists and channels."""
    ctype = str(r.get("contentType", ""))
    cid = r.get("contentId")
    meta = _dig(r, "metadata", "lockupMetadataViewModel") or {}
    title = _text(meta.get("title"))
    if not cid or not title:
        return None
    parts = []
    for row in _dig(meta, "metadata", "contentMetadataViewModel", "metadataRows") or []:
        for part in (row or {}).get("metadataParts", []) or []:
            t = _text(part.get("text")).strip()
            if t:
                parts.append(t)
    length = ""
    for ov in _dig(r, "contentImage", "thumbnailViewModel", "overlays") or []:
        for b in _dig(ov, "thumbnailBottomOverlayViewModel", "badges") or []:
            t = _text(_dig(b, "thumbnailBadgeViewModel", "text"))
            if t:
                length = t
    if "PLAYLIST" in ctype or "PODCAST" in ctype:
        return {"kind": "playlist", "id": cid, "title": title, "channel": parts[0] if parts else "", "meta": " · ".join(parts[1:]), "length": length}
    if "CHANNEL" in ctype:
        return {"kind": "channel", "id": cid, "title": title, "meta": " · ".join(parts), "channel_url": "/channel/" + cid}
    views = next((p for p in parts[1:] if re.search(r"\bviews?\b|watching", p, re.I)), "")
    age = next((p for p in parts[1:] if re.search(r"\bago\b|streamed|premiere", p, re.I)), "")
    is_live = length.upper() == "LIVE" or "watching" in views.lower()
    return {"kind": "video", "id": cid, "title": title, "channel": parts[0] if parts else "",
            "channel_url": "", "views": views, "age": age, "length": "LIVE" if is_live else length, "live": is_live, "desc": ""}


def _from_short(r):
    vid = _dig(r, "onTap", "innertubeCommand", "reelWatchEndpoint", "videoId")
    if not vid:
        m = re.search(r"shorts-shelf-item-([\w-]{11})", str(r.get("entityId", "")))
        vid = m.group(1) if m else None
    title = _text(_dig(r, "overlayMetadata", "primaryText"))
    if not vid or not title:
        return None
    return {"kind": "video", "id": vid, "title": title, "channel": "", "channel_url": "",
            "views": _text(_dig(r, "overlayMetadata", "secondaryText")), "age": "", "length": "Short", "desc": ""}


def collect(node, out=None, seen=None, depth=0):
    """Everything worth listing in YouTube's page data, in page order: ('section', title) and item dicts."""
    out = [] if out is None else out
    seen = set() if seen is None else seen
    if depth > 60 or len(out) > 4000:
        return out
    if isinstance(node, list):
        for item in node:
            collect(item, out, seen, depth + 1)
        return out
    if not isinstance(node, dict):
        return out
    for key, value in node.items():
        if key in _SKIP_KEYS or not isinstance(value, (dict, list)):
            continue
        item = None
        if key in _VIDEO_RENDERERS and isinstance(value, dict):
            item = _video_from_renderer(value)
        elif key == "lockupViewModel" and isinstance(value, dict):
            item = _from_lockup(value)
        elif key == "shortsLockupViewModel" and isinstance(value, dict):
            item = _from_short(value)
        elif key == "channelRenderer" and isinstance(value, dict) and value.get("channelId"):
            item = {"kind": "channel", "id": value["channelId"], "title": _text(value.get("title")),
                    "meta": " · ".join(x for x in (_text(value.get("subscriberCountText")), _text(value.get("videoCountText"))) if x),
                    "channel_url": _dig(value, "navigationEndpoint", "browseEndpoint", "canonicalBaseUrl") or "/channel/" + value["channelId"],
                    "desc": _text(value.get("descriptionSnippet"))}
        elif key in ("playlistRenderer", "gridPlaylistRenderer") and isinstance(value, dict) and value.get("playlistId"):
            item = {"kind": "playlist", "id": value["playlistId"], "title": _text(value.get("title")),
                    "channel": _text(value.get("longBylineText") or value.get("shortBylineText")),
                    "meta": (_text(value.get("videoCountText")) or str(value.get("videoCount", "")) + " videos").strip(), "length": ""}
        if item is not None:
            ident = (item["kind"], item["id"])
            if ident not in seen and item.get("title"):
                seen.add(ident)
                out.append(item)
            continue                                                     # don't look inside a card we have taken
        if key in _SHELVES and isinstance(value, dict):
            title = _text(value.get("title")) or _text(_dig(value, "header", "shelfHeaderRenderer", "title"))
            if title.strip():
                out.append(("section", title.strip()))
        collect(value, out, seen, depth + 1)
    return out


# ---------------------------------------------------------------------------------------------- building pages
_CSS = """<style>
html { color: white; }
h1 { color: cyan; } h2 { color: gold; } h3 { color: lightblue; }
.dim { color: gray; } .bad { color: red; font-weight: bold; } .tag { color: orange; }
input { color: white; background: #3b4261; width: 40; } button { color: black; background: lightgreen; font-weight: bold; }
</style>"""


def _e(text):
    return _html.escape(str(text or ""), quote=True)


def _abs(href):
    return urllib.parse.urljoin("https://www.youtube.com/", href)


def _header(query=""):
    live_link = ("https://www.youtube.com/results?search_query=" + urllib.parse.quote_plus(query or "live")
                 + "&sp=" + urllib.parse.quote(LIVE_FILTER, safe=""))
    return ('<form action="https://www.youtube.com/results" method="get"><a href="https://www.youtube.com/">YouTube</a> '
            f'<input name="search_query" value="{_e(query)}" placeholder="Search YouTube"> <button>Search</button> '
            f'<a href="{_e(live_link)}">[live now]</a></form><hr>')


def _item_html(item):
    k = item["kind"]
    if k == "video":
        bits = [b for b in (item.get("channel"), item.get("views"), item.get("age")) if b]
        length = (' <span class="bad">[LIVE]</span>' if item.get("live") else
                  f' <span class="tag">[{_e(item["length"])}]</span>' if item.get("length") else "")
        line = f'<li><a href="{_e(_abs("/watch?v=" + item["id"]))}">{_e(item["title"])}</a>{length}'
        if bits:
            line += f'<br><span class="dim">{_e(" · ".join(bits))}</span>'
        if item.get("desc"):
            line += f'<br><span class="dim">{_e(item["desc"][:160])}</span>'
        return line + "</li>"
    if k == "playlist":
        extra = " · ".join(b for b in (item.get("channel"), item.get("meta")) if b)
        return (f'<li><span class="tag">[playlist]</span> <a href="{_e(_abs("/playlist?list=" + item["id"]))}">{_e(item["title"])}</a>'
                + (f'<br><span class="dim">{_e(extra)}</span>' if extra else "") + "</li>")
    link = item.get("channel_url") or "/channel/" + item["id"]
    return (f'<li><span class="tag">[channel]</span> <a href="{_e(_abs(link))}">{_e(item["title"])}</a>'
            + (f'<br><span class="dim">{_e(item.get("meta", ""))}</span>' if item.get("meta") else "") + "</li>")


def _items_html(items, limit=MAX_ITEMS):
    out, count, open_list = [], 0, False
    for it in items:
        if isinstance(it, tuple):
            if open_list:
                out.append("</ul>")
                open_list = False
            out.append(f"<h2>{_e(it[1])}</h2>")
            continue
        if count >= limit:
            break
        if not open_list:
            out.append("<ul>")
            open_list = True
        out.append(_item_html(it))
        count += 1
    if open_list:
        out.append("</ul>")
    return "".join(out), count


def _page(title, body):
    return f"<!DOCTYPE html><html><head><title>{_e(title)}</title>{_CSS}</head><body>{body}</body></html>"


def render_listing(url, data):
    """Home, search, channel, playlist and other listing pages: a heading and the videos found."""
    parts = urllib.parse.urlsplit(url)
    query = (urllib.parse.parse_qs(parts.query).get("search_query") or [""])[0]
    items = collect(data)
    title = (_text(_dig(data, "metadata", "channelMetadataRenderer", "title"))
             or _text(_dig(data, "metadata", "playlistMetadataRenderer", "title"))
             or _text(_dig(data, "header", "playlistHeaderRenderer", "title"))
             or (f"Search: {query}" if query else "YouTube"))
    body_items, count = _items_html(items)
    about = _text(_dig(data, "metadata", "channelMetadataRenderer", "description"))
    body = _header(query) + f"<h1>{_e(title)}</h1>"
    if about:
        body += f'<p class="dim">{_e(about[:300])}</p>'
    if count:
        body += body_items
    elif query:
        body += '<p class="dim">No results were found.</p>'
    else:
        body += ('<p class="dim">YouTube sends no recommendations to a browser that is not signed in. '
                 'Type something in the search box above.</p>')
    return title, body, count


def _best_stream(player):
    """(url, label) of the best single-file stream (picture and sound together) with a direct address."""
    best = None
    for fmt in _dig(player, "streamingData", "formats") or []:
        if not isinstance(fmt, dict) or not fmt.get("url"):
            continue
        mime = str(fmt.get("mimeType", ""))
        if not mime.startswith("video/"):
            continue
        height = int(fmt.get("height") or 0)
        score = (height <= 720, "mp4" in mime, height)
        if best is None or score > best[0]:
            best = (score, fmt["url"], f"{height}p" if height else "video")
    return (best[1], best[2]) if best else (None, None)


LAST_YTDLP_ERROR = [""]


def _ytdlp_commands():
    """Ways to start yt-dlp: the program on PATH, or the module in the Python running this browser."""
    cmds = []
    exe = shutil.which("yt-dlp") or shutil.which("yt_dlp")
    if exe:
        cmds.append([exe])
    try:
        import importlib.util
        if importlib.util.find_spec("yt_dlp"):
            cmds.append([sys.executable, "-m", "yt_dlp"])
    except Exception:
        pass
    return cmds


_VERSION = {}


def ytdlp_version():
    """yt-dlp's version string ('2026.03.17'), or '' when it can't be asked. Asked once."""
    if "v" not in _VERSION:
        _VERSION["v"] = ""
        cmds = _ytdlp_commands()
        if cmds:
            try:
                done = subprocess.run(cmds[0] + ["--version"], capture_output=True, text=True, timeout=20, stdin=subprocess.DEVNULL)
                _VERSION["v"] = done.stdout.strip().splitlines()[0].strip() if done.stdout.strip() else ""
            except (OSError, subprocess.SubprocessError, IndexError):
                pass
    return _VERSION["v"]


def ytdlp_age_days():
    """How many days old this yt-dlp release is, or None if unknown. YouTube changes often: an old yt-dlp stops working."""
    m = re.match(r"(\d{4})\.(\d{1,2})\.(\d{1,2})", ytdlp_version())
    if not m:
        return None
    import datetime
    try:
        return (datetime.date.today() - datetime.date(int(m.group(1)), int(m.group(2)), int(m.group(3)))).days
    except ValueError:
        return None


def _js_args():
    """YouTube makes yt-dlp run a little JavaScript. yt-dlp uses Deno by default; with only Node (or Bun) installed it has to
    be told. TUIBROWSER_YT_JS=node (or deno, bun, node:C:\\path\\node.exe) overrides this."""
    forced = os.environ.get("TUIBROWSER_YT_JS")
    if forced:
        return ["--js-runtimes", forced]
    if shutil.which("deno"):
        return []
    m = re.match(r"(\d{4})\.(\d{1,2})\.(\d{1,2})", ytdlp_version())
    if not m or (int(m.group(1)), int(m.group(2)), int(m.group(3))) < (2025, 11, 12):
        return []                                                         # too old to know the option: leave it out
    for runtime in ("node", "bun"):
        if shutil.which(runtime):
            return ["--js-runtimes", runtime]
    return []


def _common_args():
    """What every yt-dlp call here gets: the person's cookies (if set) and the JavaScript runtime choice."""
    return _cookie_args() + _js_args()


def _ytdlp_stream(url, timeout=45):
    """A direct address from yt-dlp, when it is installed. On failure LAST_YTDLP_ERROR says why.
    It tries the usual YouTube client, then others: YouTube blocks or limits them differently from day to day."""
    LAST_YTDLP_ERROR[0] = ""
    cmds = _ytdlp_commands()
    if not cmds:
        LAST_YTDLP_ERROR[0] = "yt-dlp was not found (not on PATH, and not installed for the Python running this browser)"
        return None
    # one file with picture and sound together, so the player needs a single address
    fmt = "18/best[ext=mp4][height<=720]/best[ext=mp4]/best"
    attempts = [[], ["--extractor-args", "youtube:player_client=tv"], ["--extractor-args", "youtube:player_client=android_vr"],
                ["--extractor-args", "youtube:player_client=ios"], ["--extractor-args", "youtube:player_client=web_safari"]]
    # Signed-in cookies get past "Sign in to confirm you're not a bot":
    #   TUIBROWSER_YT_COOKIES_FROM=firefox   (or chrome, edge, brave, ...)   or   TUIBROWSER_YT_COOKIES=C:\\path\\cookies.txt
    cookies = []
    if os.environ.get("TUIBROWSER_YT_COOKIES_FROM"):
        cookies = ["--cookies-from-browser", os.environ["TUIBROWSER_YT_COOKIES_FROM"]]
    elif os.environ.get("TUIBROWSER_YT_COOKIES"):
        cookies = ["--cookies", os.environ["TUIBROWSER_YT_COOKIES"]]
    errors, hints = [], []
    blocked = False
    for cmd in cmds[:1]:
        for extra in attempts:
            if blocked:
                break
            try:
                done = subprocess.run(cmd + ["-g", "--no-playlist", "-f", fmt] + cookies + extra + [url], capture_output=True,
                                      text=True, timeout=timeout, stdin=subprocess.DEVNULL)
            except subprocess.TimeoutExpired:
                errors.append(f"took longer than {timeout}s")
                continue
            except (OSError, subprocess.SubprocessError) as exc:
                LAST_YTDLP_ERROR[0] = f"could not run yt-dlp: {exc}"
                return None
            lines = [ln.strip() for ln in done.stdout.splitlines() if ln.strip().startswith("http")]
            if done.returncode == 0 and lines:
                LAST_YTDLP_ERROR[0] = ""
                return lines[0]
            for ln in done.stderr.splitlines():
                ln = ln.strip()
                if ln.startswith("ERROR") and ln not in errors:
                    errors.append(ln)
                if re.search(r"sign in to confirm|not a bot|cookies", ln, re.I):
                    blocked = True                       # another client won't change this: stop and explain
                if ln.startswith("WARNING") and re.search(r"javascript|runtime|deno|node|po token|sign in|bot|n challenge|only images", ln, re.I) and ln not in hints:
                    hints.append(ln)
    if blocked:
        LAST_YTDLP_ERROR[0] = ("YouTube wants proof you are not a bot. Give yt-dlp your browser's YouTube login: set the environment "
                               "variable TUIBROWSER_YT_COOKIES_FROM to your browser (firefox works best; or chrome, edge, brave) "
                               "while signed in to YouTube there, then restart. Or export a cookies.txt and set TUIBROWSER_YT_COOKIES to its path."
                               + (" [cookies were in use: " + (cookies[1] if cookies else "") + "]" if cookies else ""))
        return None
    message = (errors[0] if errors else "yt-dlp printed no address")
    if hints:
        message += "  |  " + "  |  ".join(hints[:2])
    message += "  |  Tried several YouTube clients."
    if not any("deno" in h.lower() or "runtime" in h.lower() for h in hints):
        message += " Newer yt-dlp needs a JavaScript runtime such as Deno (https://deno.com) installed, and `pip install -U yt-dlp`."
    LAST_YTDLP_ERROR[0] = message[:700]
    return None


def _cookie_args():
    if os.environ.get("TUIBROWSER_YT_COOKIES_FROM"):
        return ["--cookies-from-browser", os.environ["TUIBROWSER_YT_COOKIES_FROM"]]
    if os.environ.get("TUIBROWSER_YT_COOKIES"):
        return ["--cookies", os.environ["TUIBROWSER_YT_COOKIES"]]
    return []


# ---------------------------------------------------------------------------------------------- downloading videos
# What makes a first play slow is mostly waiting for the whole file, so: take a small file (a terminal shows little
# detail: 360p by default, TUIBROWSER_YT_HEIGHT=480 for more), prefer H.264 (AV1 is slow to decode in software and
# some OpenCV builds can't read it), fetch in parallel pieces, start the client that worked last time first, and begin
# downloading while the page is still being read (prefetch).
_ATTEMPTS = [[], ["--extractor-args", "youtube:player_client=tv"], ["--extractor-args", "youtube:player_client=android_vr"],
             ["--extractor-args", "youtube:player_client=ios"]]
_GOOD_ATTEMPT = [0]
_JOBS = {}
LAST_WATCH = {}                                   # the watch page just built: what load() should do about it


class _Stop(Exception):
    """A background download was replaced by a newer one."""


class _Job:
    def __init__(self):
        self.pct, self.path, self.error, self.cancel, self.thread = 0, None, "", False, None

    def tick(self, pct):
        self.pct = pct
        if self.cancel:
            raise _Stop()


def _height():
    try:
        return max(int(os.environ.get("TUIBROWSER_YT_HEIGHT") or 360), 144)
    except ValueError:
        return 360


def media_key(url):
    """The cache name for a video address: yt_<id> for YouTube, dl_<hash> for anything else yt-dlp handles."""
    m = re.search(r"(?:[?&]v=|youtu\.be/)([\w-]{11})", url)
    return ("yt_" + m.group(1)) if m else "dl_" + hashlib.sha1(url.encode()).hexdigest()[:12]


def _media_folder(loader):
    folder = loader.profile.cache / "media"
    folder.mkdir(parents=True, exist_ok=True)
    return folder


def cached(loader, url):
    """The finished download of this address, or None. Half-finished ones (.part) don't count."""
    key = media_key(url)
    for f in _media_folder(loader).glob(key + ".*"):
        if f.is_file() and f.suffix not in (".part", ".ytdl", ".temp") and f.stat().st_size > 0:
            import cache
            cache.touch(f)                                   # used just now: the last to be trimmed away
            return str(f)
    return None


def _format(ffmpeg, height):
    h264 = f"[vcodec^=avc1]"
    if ffmpeg:
        return (f"b[height<={height}]{h264}/bv*[height<={height}]{h264}+ba[ext=m4a]/b[height<={height}]/18/"
                f"bv*[height<={height}]+ba/b/bv*+ba")
    return f"b[height<={height}]{h264}/b[height<={height}]/18/b/bv*[height<={height}]/bv*"


def _fetch(url, key, folder, progress, attempts, height):
    """Run yt-dlp until `folder/key.*` exists. progress(percent) may raise to stop it. Returns the path or raises OSError."""
    cmds = _ytdlp_commands()
    if not cmds:
        raise OSError("yt-dlp is needed to play this (pip install yt-dlp)")
    ffmpeg = None
    try:
        import video
        ffmpeg = video.find_ffmpeg()
    except Exception:
        pass
    merge = ["--ffmpeg-location", ffmpeg, "--merge-output-format", "mp4"] if ffmpeg else []
    tmp = folder / ".tmp"
    tmp.mkdir(exist_ok=True)
    order = list(range(len(attempts)))
    if _GOOD_ATTEMPT[0] in order:                        # the way that worked last time goes first
        order.remove(_GOOD_ATTEMPT[0])
        order.insert(0, _GOOD_ATTEMPT[0])
    problem = ""
    for n in order:
        args = (cmds[0] + ["--no-playlist", "--newline", "--no-mtime", "-f", _format(ffmpeg, height),
                           "-N", "4", "--http-chunk-size", "10M", "--socket-timeout", "20", "--retries", "3",
                           "-P", str(folder), "-P", "temp:" + str(tmp), "-o", key + ".%(ext)s"]
                + merge + _common_args() + attempts[n] + [url])
        proc = subprocess.Popen(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL, text=True, errors="replace")
        lines = []
        try:
            for line in proc.stdout:
                lines.append(line.strip())
                pct = re.search(r"\[download\]\s+([\d.]+)%", line)
                if pct and progress:
                    progress(int(float(pct.group(1))))                    # may raise Cancelled
        except BaseException:
            proc.kill()
            raise
        proc.wait()
        for f in folder.glob(key + ".*"):
            if f.is_file() and f.suffix not in (".part", ".ytdl", ".temp") and f.stat().st_size > 0:
                if attempts is _ATTEMPTS:
                    _GOOD_ATTEMPT[0] = n
                import cache
                cache.prune_media_folder(folder, protect=(f,))        # keep the cache under its size and age limits
                return str(f)
        errs = [ln for ln in lines if ln.startswith("ERROR")]
        problem = errs[-1] if errs else (lines[-1] if lines else "yt-dlp produced no file")
        hint = live.hint_for(" ".join(lines))
        if hint and "format is not available" in problem.lower():
            problem += " - " + hint
        if re.search(r"sign in to confirm|not a bot|cookies", " ".join(lines), re.I):
            problem = ("YouTube wants proof you are not a bot: set TUIBROWSER_YT_COOKIES_FROM to a browser you are signed in to "
                       "YouTube with (e.g. firefox), then restart")
            break
        if re.search(r"is offline|private video|video unavailable|unsupported url|not currently live", problem, re.I):
            break                                                         # another client won't change that
    raise OSError(problem[:300])


def download(loader, url, label="video", attempts=None):
    """Local file for a video address, downloaded by yt-dlp itself (it sends the headers and range requests the servers
    insist on, which is why handing its address to an ordinary downloader gives '403'). Esc cancels.
    Joins a background download of the same video if one is running (see prefetch)."""
    key = media_key(url)
    hit = cached(loader, url)
    if hit:
        return hit
    folder = _media_folder(loader)
    job = _JOBS.get(key)
    if job is not None and job.thread is not None and job.thread.is_alive():
        try:
            while job.thread.is_alive():
                job.thread.join(0.15)
                if loader.progress:
                    loader.progress(f"Downloading {label}", int(job.pct), 100)        # may raise Cancelled
        except BaseException:
            job.cancel = True
            raise
        if job.path:
            return job.path
    def progress(pct):
        if loader.progress:
            loader.progress(f"Downloading {label}", pct, 100)
    return _fetch(url, key, folder, progress, attempts if attempts is not None else (_ATTEMPTS if key.startswith("yt_") else [[]]), _height())


def prefetch(loader, url):
    """Start downloading a video in the background, so it is often ready by the time Enter is pressed.
    One at a time: a newer page replaces an older download. TUIBROWSER_YT_PREFETCH=0 turns this off."""
    if os.environ.get("TUIBROWSER_YT_PREFETCH", "1") == "0" or not _ytdlp_commands():
        return
    key = media_key(url)
    if cached(loader, url):
        return
    old = _JOBS.get(key)
    if old is not None and old.thread is not None and old.thread.is_alive():
        return
    for other in _JOBS.values():
        if other.thread is not None and other.thread.is_alive():
            other.cancel = True
    job = _Job()
    folder = _media_folder(loader)
    attempts = _ATTEMPTS if key.startswith("yt_") else [[]]

    def run():
        try:
            job.path = _fetch(url, key, folder, job.tick, attempts, _height())
        except _Stop:
            job.error = "replaced"
        except BaseException as exc:                                          # a failed prefetch is silent: the real play will say why
            job.error = str(exc)
    job.thread = threading.Thread(target=run, daemon=True)
    _JOBS[key] = job
    job.thread.start()


def _is_live_now(player):
    """True when the video is a stream on air right now."""
    details = (player or {}).get("videoDetails") or {}
    now = _dig(player, "microformat", "playerMicroformatRenderer", "liveBroadcastDetails", "isLiveNow")
    return bool(details.get("isLive")) or now is True


def _live_ready():
    """(ok, why not): live streams are shown by ffmpeg, so it has to be there."""
    try:
        import video
        if video.find_ffmpeg() is None:
            return False, "Live streams need ffmpeg: put it on PATH, or pip install imageio-ffmpeg."
        if video.np is None:
            return False, "Live streams need numpy: pip install numpy opencv-python."
    except Exception as exc:
        return False, f"Live streams are unavailable: {exc}"
    return True, ""


def render_watch(url, data, player, use_ytdlp=True):
    details = (player or {}).get("videoDetails") or {}
    vid = details.get("videoId") or (urllib.parse.parse_qs(urllib.parse.urlsplit(url).query).get("v") or [""])[0]
    title = details.get("title") or "YouTube video"
    status = _dig(player, "playabilityStatus", "status")
    reason = _text(_dig(player, "playabilityStatus", "reason")) or _text(_dig(player, "playabilityStatus", "errorScreen", "playerErrorMessageRenderer", "reason"))
    body = _header() + f"<h1>{_e(title)}</h1>"
    is_live = _is_live_now(player) and status in (None, "OK")
    word = "watching" if is_live else "views"
    meta = [details.get("author"), f"{int(details['viewCount']):,} {word}" if str(details.get("viewCount", "")).isdigit() else "",
            _text(_dig(player, "microformat", "playerMicroformatRenderer", "publishDate"))[:10]]
    secs = int(details["lengthSeconds"]) if str(details.get("lengthSeconds", "")).isdigit() else 0
    if secs and not is_live:
        meta.append(f"{secs // 3600}:{secs % 3600 // 60:02d}:{secs % 60:02d}" if secs >= 3600 else f"{secs // 60}:{secs % 60:02d}")
    body_meta = f'<p class="dim">{_e(" · ".join(str(m) for m in meta if m))}</p>'
    if is_live:
        body_meta = '<p><span class="bad">● LIVE</span> <span class="dim">' + _e(" · ".join(str(m) for m in meta if m)) + "</span></p>"
    body += body_meta
    stream, label = _best_stream(player) if status in (None, "OK") else (None, None)
    watch = "https://www.youtube.com/watch?v=" + vid
    LAST_WATCH.clear()
    live.REGISTRY.pop(live._key(watch), None)                            # decided afresh every time the page is built
    long_video = bool(STREAM_OVER_MINUTES and secs > STREAM_OVER_MINUTES * 60)
    if status not in (None, "OK"):
        body += f'<p class="bad">This video can\'t be played here: {_e(reason or status)}</p>'
    elif is_live and vid:
        ready, why = _live_ready()
        if not ready:
            body += f'<p class="bad">{_e(why)}</p>'
        elif not (_dig(player, "streamingData", "hlsManifestUrl") or _ytdlp_commands()):
            body += ('<p class="bad">YouTube did not give this browser the live stream.</p>'
                     '<p class="dim">Installing yt-dlp (pip install yt-dlp) lets this page play it.</p>')
        else:
            live.register(watch, hls=_dig(player, "streamingData", "hlsManifestUrl"), title=title, label="LIVE")
            body += (f'<p><video src="{_e(watch)}" controls></video></p>'
                     '<p class="dim">Live: Enter or a click joins right away, nothing is downloaded. '
                     'Space pauses (and jumps back to now), [ and ] line the sound up, q closes.</p>')
    elif use_ytdlp and vid and long_video and _ytdlp_commands() and _live_ready()[0]:
        live.register(watch, hls=None, title=title, label="STREAM", pipe_first=True)
        body += (f'<p><video src="{_e(watch)}" controls></video></p>'
                 '<p class="dim">A long video: it streams right away instead of downloading first, so it can\'t be skipped '
                 'through (set TUIBROWSER_YT_STREAM_OVER=0 to always download). Enter or a click plays it.</p>')
    elif use_ytdlp and vid and _ytdlp_commands():
        LAST_WATCH.update(vid=vid, url=watch, prefetch=0 < secs <= PREFETCH_MAX_SECONDS)
        body += (f'<p><video src="{_e(watch)}" controls></video></p>'
                 '<p class="dim">Enter or a click plays it (downloaded with yt-dlp first; it is often already on its way). '
                 'Esc cancels the download.</p>')
    elif stream:
        body += f'<p><video src="{_e(stream)}" controls></video></p><p class="dim">Enter or a click plays it ({_e(label)}).</p>'
    else:
        body += ('<p class="bad">YouTube did not give this browser a stream it can play.</p>'
                 '<p class="dim">Installing yt-dlp (pip install yt-dlp) lets this page play it.</p>')
    desc = str(details.get("shortDescription") or "").strip()
    if desc:
        body += f"<h3>Description</h3><pre>{_e(desc[:2500])}</pre>"
    related, count = _items_html([i for i in collect(data) if not isinstance(i, tuple) and i.get("id") != vid], 20)
    if count:
        body += "<h2>Related</h2>" + related
    return title, body


# ---------------------------------------------------------------------------------------------- loading
def redirect_for(url):
    """A tidier address for short links (youtu.be/ID, /shorts/ID, /embed/ID, /live/ID), or None."""
    parts = urllib.parse.urlsplit(url)
    host = (parts.hostname or "").lower()
    if host in ("youtu.be", "www.youtu.be"):
        vid = parts.path.strip("/").split("/")[0]
        return f"https://www.youtube.com/watch?v={vid}" if vid else None
    m = re.match(r"^/(?:shorts|embed|live|v)/([\w-]{11})", parts.path)
    if m:
        return f"https://www.youtube.com/watch?v={m.group(1)}"
    return None


def build(url, html_text, use_ytdlp=True):
    """(title, body-html) for a YouTube page's HTML, or None when it has no data we understand."""
    data, player = extract(html_text)
    path = urllib.parse.urlsplit(url).path
    on_live_page = path.rstrip("/").endswith("/live") and bool(((player or {}).get("videoDetails") or {}).get("videoId"))
    if (path.startswith("/watch") and (player or data)) or on_live_page:           # /@name/live shows whatever that channel has on air
        return render_watch(url, data or {}, player, use_ytdlp)
    if data:
        title, body, count = render_listing(url, data)
        if count or path in ("", "/") or path.startswith("/results"):
            return title, body
    return None


def load(loader, url, referer=None):
    """A router.Resource for a YouTube address, or None if the ordinary loader should handle it."""
    import router
    target = redirect_for(url)
    if target:
        return router.Resource(url, redirect=target)
    resp = loader._open(url, "GET", None, {"Cookie": COOKIE, "Accept-Language": "en-US,en;q=0.9"}, referer)
    with resp:
        final = resp.geturl()
        status = getattr(resp, "status", None) or resp.code
        if status >= 400 or urllib.parse.urlsplit(final).hostname not in HOSTS:
            return None                                                  # an error or the consent page: show it as it is
        page = loader.decode(loader._read(resp), resp.headers.get("Content-Type", ""))
    built = build(final, page)
    if built is None:
        return None
    title, body = built
    res = router.Resource(final, _page(title, body), title)
    res.status = status
    watch = LAST_WATCH.pop("url", None)
    if watch and LAST_WATCH.pop("prefetch", False):
        try:
            prefetch(loader, watch)                               # the download runs while the person reads the page
        except Exception:
            pass
    return res
