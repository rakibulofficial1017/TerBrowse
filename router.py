"""Addresses, loading and the browser profile: URL normalising, fetching (file / http(s) / data / about),
form submission, bookmarks, history and per-site localStorage."""
import base64
import collections
import email.message
import hashlib
import html as _html
import http.cookiejar
import json
import mimetypes
import os
import re
import socket
import ssl
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
import zlib
from pathlib import Path

import helper
import live
import sites
import youtube

HERE = Path(__file__).resolve().parent
PAGES_DIR = HERE / "pages"
SEARCH_URL = "https://html.duckduckgo.com/html/?q="


# ------------------------------------------------------------------------------------------------- profile
class Profile:
    """Everything the browser remembers, kept as JSON files in one folder:
        localstorage/<origin>.json   one file per site, like a real browser
        bookmarks.json, history.json
    Folder: $TUIBROWSER_HOME, else ./profile next to the program."""

    def __init__(self, folder=None):
        self.dir = Path(folder or os.environ.get("TUIBROWSER_HOME") or HERE / "profile")
        self.dir.mkdir(parents=True, exist_ok=True)
        env_downloads = os.environ.get("TUIBROWSER_DOWNLOADS")
        home_downloads = Path.home() / "Downloads"
        self.downloads = Path(env_downloads) if env_downloads else home_downloads if home_downloads.is_dir() else self.dir / "downloads"
        self.cache = self.dir / "cache"
        self.bookmarks = self._read("bookmarks.json", [])
        self.history = self._read("history.json", [])
        self._sessions = {}

    def _read(self, name, default):
        try:
            return json.loads((self.dir / name).read_text("utf-8"))
        except (OSError, ValueError):
            return default

    def _write(self, name, data):
        try:
            tmp = self.dir / (name + ".tmp")
            tmp.write_text(json.dumps(data, indent=1, ensure_ascii=False), "utf-8")
            os.replace(tmp, self.dir / name)
        except OSError:
            pass

    # -- localStorage / sessionStorage -------------------------------------------------------------------------
    @staticmethod
    def origin(url):
        parts = urllib.parse.urlsplit(url)
        if parts.scheme in ("http", "https"):
            return f"{parts.scheme}://{parts.netloc.lower()}"
        return "file://" if parts.scheme == "file" else (parts.scheme + ":" if parts.scheme else "about:")

    def storage_path(self, origin):
        return self.dir / "localstorage" / (re.sub(r"[^A-Za-z0-9._-]+", "_", origin).strip("_") + ".json")

    def local_storage(self, url):
        return helper.localStorage[str(self.storage_path(self.origin(url)))]

    def session_storage(self, url):
        return self._sessions.setdefault(self.origin(url), helper._SessionStorage())

    def storage_overview(self):
        """[(origin, {key: value})] for every site that stored something."""
        out = []
        folder = self.dir / "localstorage"
        for f in sorted(folder.glob("*.json")) if folder.exists() else []:
            try:
                data = json.loads(f.read_text("utf-8"))
            except (OSError, ValueError):
                continue
            if data:
                out.append((f.stem, data))
        return out

    def clear_storage(self, name):
        folder = self.dir / "localstorage"
        for f in list(folder.glob("*.json")) if folder.exists() else []:
            if name == "all" or f.stem == name:
                helper.localStorage._instances.pop(str(f), None)
                try:
                    f.unlink()
                except OSError:
                    pass

    # -- bookmarks / history ----------------------------------------------------------------------------------------
    def is_bookmarked(self, url):
        return any(b["url"] == url for b in self.bookmarks)

    def toggle_bookmark(self, url, title):
        if self.is_bookmarked(url):
            self.bookmarks = [b for b in self.bookmarks if b["url"] != url]
            added = False
        else:
            self.bookmarks.append({"url": url, "title": title or url})
            added = True
        self._write("bookmarks.json", self.bookmarks)
        return added

    def visit(self, url, title):
        if url.startswith("about:") and url not in ("about:home",):
            return
        self.history = [h for h in self.history if h["url"] != url]
        self.history.append({"url": url, "title": title or url, "time": int(time.time())})
        self.history = self.history[-500:]
        self._write("history.json", self.history)

    def clear_history(self):
        self.history = []
        self._write("history.json", [])

    def suggest(self, text, limit=6):
        t = text.strip().lower()
        if not t:
            return []
        seen, out = set(), []
        for item in list(reversed(self.bookmarks)) + list(reversed(self.history)):
            if item["url"] in seen:
                continue
            if t in item["url"].lower() or t in str(item.get("title", "")).lower():
                seen.add(item["url"])
                out.append(item)
                if len(out) >= limit:
                    break
        return out


# ------------------------------------------------------------------------------------------------- addresses
_SCHEME = re.compile(r"^(about|file|https?|data|javascript|view-source):", re.I)


def normalize_input(text):
    """What the address bar means: a URL, a local file, a bare host name, or a search."""
    t = text.strip()
    if not t:
        return "about:blank"
    if "://" not in t[:12]:
        for cand in (os.path.expanduser(t), str(PAGES_DIR / t)):
            try:
                if os.path.exists(cand):
                    return Path(cand).resolve().as_uri()
            except (OSError, ValueError):
                pass
    if _SCHEME.match(t):
        return t
    if " " not in t and ("." in t or re.match(r"^(localhost|[\w-]+)(:\d+)?([/?#].*)?$", t) and t.startswith("localhost") or re.match(r"^[\w.-]+:\d+", t)):
        host = re.split(r"[/?#]", t)[0].split(":")[0]
        local = host == "localhost" or re.match(r"^\d+\.\d+\.\d+\.\d+$", host)
        return ("http://" if local else "https://") + t
    return SEARCH_URL + urllib.parse.quote_plus(t)


def display_url(url):
    return url


def strip_fragment(url):
    return urllib.parse.urldefrag(url)[0]


# ------------------------------------------------------------------------------------------------- loading
BROWSER_UA = os.environ.get("TUIBROWSER_UA") or "Mozilla/5.0 (Windows NT 10.0; Win64; x64; rv:128.0) Gecko/20100101 Firefox/128.0"
helper.USER_AGENT = BROWSER_UA
VIDEO_EXT = {".mp4", ".m4v", ".mov", ".webm", ".mkv", ".avi", ".flv", ".wmv", ".mpg", ".mpeg", ".ogv", ".3gp", ".ts", ".m3u8"}
AUDIO_EXT = {".mp3", ".m4a", ".aac", ".wav", ".ogg", ".oga", ".opus", ".flac", ".wma", ".aiff", ".mka"}
IMAGE_EXT = {".png", ".jpg", ".jpeg", ".gif", ".bmp", ".webp", ".tif", ".tiff", ".ico"}
TEXT_EXT = {".txt", ".md", ".json", ".xml", ".csv", ".css", ".js", ".py", ".log", ".ini", ".yml", ".yaml", ".toml", ".c", ".h",
            ".cpp", ".java", ".rs", ".go", ".sh", ".bat", ".ts", ".tsx", ".jsx", ".sql", ".svg", ".rss", ".atom"}
_FORBIDDEN_JS_HEADERS = {"cookie", "host", "content-length", "connection", "accept-encoding", "origin", "referer",
                         "user-agent", "sec-fetch-mode", "sec-fetch-site", "sec-fetch-dest"}


def _has_brotli():
    try:
        import brotli  # noqa: F401
        return True
    except ImportError:
        return False


class Cancelled(Exception):
    """The person pressed Esc during a download."""


class Resource:
    def __init__(self, url, html="", title="", status=200, redirect=None, error=None, auto_image=False,
                 auto_media=False, auth=None):
        self.url, self.html, self.title = url, html, title
        self.status, self.redirect, self.error = status, redirect, error
        self.auto_image, self.auto_media = auto_image, auto_media
        self.auth = auth                          # a Basic-auth realm: the browser should ask for a name and password


_PAGE_CSS = """<style>
html { color: white; }
h1 { color: cyan; } h2 { color: gold; } h3 { color: lightblue; }
.dim { color: gray; font-style: italic; } .bad { color: red; font-weight: bold; } .ok { color: lime; }
input { color: white; background: #3b4261; width: 40; } button { color: black; background: lightgreen; font-weight: bold; }
</style>"""


def _page(title, body):
    return f"<!DOCTYPE html><html><head><title>{_html.escape(title)}</title>{_PAGE_CSS}</head><body>{body}</body></html>"


def error_page(url, message, status=0, hint=""):
    body = (f"<h1>Can't open this page</h1><p class=bad>{_html.escape(message)}</p>"
            f"<p class=dim>{_html.escape(url)}</p>"
            + (f"<p>{_html.escape(hint)}</p>" if hint else "")
            + f"<ul><li><a href=\"{_html.escape(url)}\">Try again</a></li><li><a href=\"about:home\">Go to the home page</a></li></ul>")
    return Resource(url, _page("Can't open this page", body), "Can't open this page", status, error=message)


def classify(ctype, name=""):
    """What to do with a response: html / text / image / media / download."""
    ctype = (ctype or "").split(";")[0].strip().lower()
    ext = os.path.splitext(name.split("?")[0])[1].lower()
    if ctype in ("", "application/octet-stream", "binary/octet-stream", "application/force-download"):
        if ext in VIDEO_EXT or ext in AUDIO_EXT:
            return "media"
        if ext in IMAGE_EXT:
            return "image"
        if ext in (".html", ".htm", ".xhtml"):
            return "html"
        if ext in TEXT_EXT:
            return "text"
        return "sniff" if not ctype else "download"
    if ctype in ("text/html", "application/xhtml+xml"):
        return "html"
    if ctype.startswith("text/") or ctype in ("application/json", "application/javascript", "application/xml", "application/rss+xml",
                                              "application/atom+xml", "image/svg+xml", "application/x-javascript", "application/ld+json"):
        return "text"
    if ctype.startswith("image/"):
        return "image"
    if ctype.startswith(("video/", "audio/")) or ctype in ("application/ogg", "application/vnd.apple.mpegurl", "application/x-mpegurl"):
        return "media"
    return "download"


def _decode_body(data, encoding):
    enc = (encoding or "").strip().lower()
    try:
        if enc in ("gzip", "x-gzip"):
            return zlib.decompressobj(16 + zlib.MAX_WBITS).decompress(data)      # tolerant of truncated streams
        if enc == "deflate":
            try:
                return zlib.decompress(data)
            except zlib.error:
                return zlib.decompress(data, -zlib.MAX_WBITS)
        if enc == "br":
            import brotli
            return brotli.decompress(data)
    except Exception:
        return data
    return data


def describe_error(exc):
    """(message, hint) for a network failure."""
    reason = getattr(exc, "reason", exc)
    if isinstance(reason, ssl.SSLCertVerificationError) or "CERTIFICATE_VERIFY_FAILED" in str(reason):
        return ("The site's security certificate could not be verified.",
                "If you trust this site, start the browser with TUIBROWSER_INSECURE=1 to skip certificate checks (unsafe).")
    if isinstance(reason, ssl.SSLError):
        return f"Secure connection failed: {reason}", "The site may need a newer TLS version than this Python provides."
    if isinstance(reason, socket.gaierror):
        return "The server's address could not be found.", "Check the spelling, or your internet connection."
    if isinstance(reason, (socket.timeout, TimeoutError)):
        return "The connection timed out.", ""
    if isinstance(reason, ConnectionRefusedError):
        return "The connection was refused.", ""
    if isinstance(reason, ConnectionResetError):
        return "The connection was reset.", ""
    return f"{type(exc).__name__}: {reason}", ""


def filename_for(disposition, url):
    name = ""
    m = re.search(r"filename\*\s*=\s*[^']*'[^']*'([^;]+)", disposition or "", re.I)
    if m:
        name = urllib.parse.unquote(m.group(1).strip().strip('"'))
    else:
        m = re.search(r'filename\s*=\s*"?([^";]+)"?', disposition or "", re.I)
        if m:
            name = m.group(1).strip()
    if not name:
        name = urllib.parse.unquote(urllib.parse.urlsplit(url).path.rsplit("/", 1)[-1])
    name = re.sub(r'[<>:"/\\|?*\x00-\x1f]', "_", name).strip(" .")[:150]
    return name or "download"


def unique_path(folder, name):
    folder.mkdir(parents=True, exist_ok=True)
    path, n = folder / name, 1
    while path.exists():
        path = folder / f"{Path(name).stem} ({n}){Path(name).suffix}"
        n += 1
    return path


class JsCookies:
    """document.cookie for the page scripts: reads and writes the browser's own cookie jar (never HttpOnly cookies)."""

    def __init__(self, loader):
        self.loader = loader

    def get(self, url):
        req = urllib.request.Request(url)
        secure_ok = url.lower().startswith("https")
        cookies = self.loader.jar._cookies_for_request(req)
        return "; ".join(f"{c.name}={c.value}" for c in cookies
                         if not c.has_nonstandard_attr("HttpOnly") and (secure_ok or not c.secure))

    def set(self, url, text):
        flags = [p.strip().lower() for p in text.split(";")[1:]]
        if "httponly" in flags:                                   # scripts may not create HttpOnly cookies
            return
        msg = email.message.Message()
        msg["Set-Cookie"] = text

        class _Response:
            def info(self_inner):
                return msg
        self.loader.jar.extract_cookies(_Response(), urllib.request.Request(url))
        self.loader.save_cookies()


class Loader:
    def __init__(self, profile):
        self.profile = profile
        self.progress = None                      # callable(label, done, total), set by the browser; may raise Cancelled
        self.credentials = {}                     # origin -> 'Basic ...'
        self.jar = http.cookiejar.LWPCookieJar(str(profile.dir / "cookies.lwp"))
        try:
            self.jar.load(ignore_discard=False, ignore_expires=False)
        except (OSError, http.cookiejar.LoadError):
            pass
        self._saved = 0.0
        ctx = ssl.create_default_context()
        if os.environ.get("TUIBROWSER_INSECURE", "") not in ("", "0"):
            ctx.check_hostname, ctx.verify_mode = False, ssl.CERT_NONE
        self.opener = urllib.request.build_opener(urllib.request.HTTPCookieProcessor(self.jar),
                                                  urllib.request.HTTPSHandler(context=ctx))
        self.opener.addheaders = []
        self.js_cookies = JsCookies(self)
        self.accept_encoding = "gzip, deflate" + (", br" if _has_brotli() else "")
        self._cache = collections.OrderedDict()
        self._cache_size = 0
        self._cache_lock = threading.Lock()       # stylesheets are downloaded side by side (see helper._prefetch_stylesheets)

    # -- cookies -----------------------------------------------------------------------------------------------
    def save_cookies(self, force=False):
        if not force and time.time() - self._saved < 1.0:
            return
        self._saved = time.time()
        try:
            self.profile.dir.mkdir(parents=True, exist_ok=True)
            self.jar.save(ignore_discard=False, ignore_expires=False)      # session cookies end with the session
        except OSError:
            pass

    def close(self):
        self.save_cookies(True)

    # -- requests ---------------------------------------------------------------------------------------------------
    def _open(self, url, method="GET", body=None, headers=None, referer=None, kind="document", timeout=20):
        h = {"User-Agent": BROWSER_UA, "Accept-Language": "en-US,en;q=0.9", "Accept-Encoding": self.accept_encoding}
        if kind == "document":
            h.update({"Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
                      "Upgrade-Insecure-Requests": "1", "Sec-Fetch-Dest": "document", "Sec-Fetch-Mode": "navigate",
                      "Sec-Fetch-User": "?1"})
        elif kind == "image":
            h.update({"Accept": "image/png,image/jpeg,image/gif,image/*;q=0.8,*/*;q=0.5", "Sec-Fetch-Dest": "image", "Sec-Fetch-Mode": "no-cors"})
        elif kind == "style":
            h.update({"Accept": "text/css,*/*;q=0.1", "Sec-Fetch-Dest": "style", "Sec-Fetch-Mode": "no-cors"})
        elif kind == "xhr":
            h.update({"Accept": "*/*", "Sec-Fetch-Dest": "empty", "Sec-Fetch-Mode": "cors"})
        else:
            h.update({"Accept": "*/*", "Sec-Fetch-Dest": "video", "Sec-Fetch-Mode": "no-cors"})
        origin = Profile.origin(url)
        if referer and not referer.startswith(("about:", "file:", "data:")):
            h["Referer"] = strip_fragment(referer)
            same = Profile.origin(referer) == origin
            h["Sec-Fetch-Site"] = "same-origin" if same else "cross-site"
            if method == "POST" or kind == "xhr":
                h["Origin"] = Profile.origin(referer)
        else:
            h["Sec-Fetch-Site"] = "none"
        if origin in self.credentials and kind in ("document", "xhr"):
            h["Authorization"] = self.credentials[origin]
        h.update(headers or {})
        request = urllib.request.Request(url, data=body, method=method, headers=h)
        try:
            return self.opener.open(request, timeout=timeout)
        except urllib.error.HTTPError as exc:
            return exc

    @staticmethod
    def _read(resp, limit=20_000_000):
        return _decode_body(resp.read(limit), resp.headers.get("Content-Encoding", ""))

    def request_text(self, url, method="GET", body=None, headers=None, referer=None):
        """(status, text, final url, headers) for JavaScript's fetch() / XMLHttpRequest."""
        clean = {k: v for k, v in (headers or {}).items() if k.lower() not in _FORBIDDEN_JS_HEADERS}
        data = body.encode("utf-8") if isinstance(body, str) else body
        if data is not None:
            clean.setdefault("Content-Type", "text/plain;charset=UTF-8")
        resp = self._open(url, method, data, clean, referer, "xhr")
        with resp:
            status = getattr(resp, "status", None) or resp.code
            raw = self._read(resp)
            text = self.decode(raw, resp.headers.get("Content-Type", ""))
            result = (status, text, resp.geturl(), {k.lower(): v for k, v in resp.headers.items()})
        self.save_cookies()
        return result

    def fetch_subresource(self, url, referer=None, limit=30_000_000):
        """Bytes of an image / stylesheet for the page renderer: same cookies, a Referer, and a small memory cache."""
        with self._cache_lock:
            if url in self._cache:
                self._cache.move_to_end(url)
                return self._cache[url]
        ext = os.path.splitext(urllib.parse.urlsplit(url).path)[1].lower()
        resp = self._open(url, "GET", None, None, referer, "style" if ext == ".css" else "image", timeout=15)
        with resp:
            status = getattr(resp, "status", None) or resp.code
            if status >= 400:
                raise OSError(f"HTTP {status}")
            data = self._read(resp, limit)
        if len(data) < 8_000_000:
            with self._cache_lock:
                if url not in self._cache:
                    self._cache[url] = data
                    self._cache_size += len(data)
                while self._cache_size > 48_000_000 and self._cache:
                    _, dropped = self._cache.popitem(last=False)
                    self._cache_size -= len(dropped)
        self.save_cookies()
        return data

    # -- pages ------------------------------------------------------------------------------------------------------------
    def load(self, url, method="GET", body=None, content_type=None, referer=None):
        try:
            scheme = urllib.parse.urlsplit(url).scheme.lower()
            if url.lower().startswith("about:mail"):
                import mail                                                      # a small mail program, see mail.py
                return mail.handle(self, url, method, body, content_type)
            if url.lower().startswith("about:"):
                return self.about(url)
            if scheme == "file":
                return self.load_file(url)
            if scheme in ("http", "https"):
                res = self.load_http(url, method, body, content_type, referer)
                self.save_cookies()
                return res
            if scheme == "data":
                return self.load_data(url)
            return error_page(url, f"The address scheme '{scheme or url}' is not supported.")
        except Cancelled:
            return error_page(url, "Cancelled.")
        except (urllib.error.URLError, OSError, ssl.SSLError, socket.timeout) as exc:
            message, hint = describe_error(exc)
            return error_page(url, message, hint=hint)
        except Exception as exc:                                              # never let a page take the browser down
            return error_page(url, f"{type(exc).__name__}: {exc}")

    # -- file: --------------------------------------------------------------------------------------------------------------
    def load_file(self, url):
        parts = urllib.parse.urlsplit(url)
        path = urllib.request.url2pathname(urllib.parse.unquote(parts.path))
        if parts.netloc and os.name == "nt":
            path = "//" + parts.netloc + path
        if os.path.isdir(path):
            return self.listing(url, path)
        if not os.path.exists(path):
            return error_page(url, f"No such file: {path}", 404)
        name = os.path.basename(path)
        ext = os.path.splitext(name)[1].lower()
        kind = classify(mimetypes.guess_type(path)[0] or "", name)
        if ext in (".html", ".htm", ".xhtml"):
            kind = "html"
        if kind == "media":
            return self.media_resource(url, "audio" if ext in AUDIO_EXT else "video", name)
        if kind == "image" and ext not in (".svg",):
            return self.from_bytes(url, b"", "image/" + (ext.lstrip(".") or "png"))      # the page's <img> loads the file itself
        size = os.path.getsize(path)
        try:
            with open(path, "rb") as fh:
                head = fh.read(4096)
                if kind in ("html", "text") or (kind in ("sniff", "download") and b"\0" not in head):
                    data = head + fh.read(20_000_000)
                    return self.from_bytes(url, data, "text/html" if kind == "html" else "text/plain")
        except OSError as exc:
            return error_page(url, f"{exc.strerror or exc}: {path}", 403)
        body = (f"<h1>{_html.escape(name)}</h1><p class=dim>{_html.escape(mimetypes.guess_type(path)[0] or 'unknown type')}, "
                f"{size:,} bytes.</p><p>This browser can't display that kind of file.</p>")
        return Resource(url, _page(name, body), name)

    def listing(self, url, path):
        rows = []
        try:
            names = sorted(os.listdir(path), key=lambda n: (not os.path.isdir(os.path.join(path, n)), n.lower()))
        except OSError as exc:
            return error_page(url, str(exc))
        parent = Path(path).parent
        rows.append(f'<li><a href="{parent.as_uri()}">../</a></li>')
        for n in names:
            full = Path(path) / n
            suffix = "/" if full.is_dir() else ""
            rows.append(f'<li><a href="{_html.escape(full.as_uri())}">{_html.escape(n)}{suffix}</a></li>')
        title = f"Index of {path}"
        return Resource(url, _page(title, f"<h1>{_html.escape(title)}</h1><ul>{''.join(rows)}</ul>"), title)

    def load_data(self, url):
        meta, _, payload = url[5:].partition(",")
        if meta.endswith(";base64"):
            data = base64.b64decode(payload + "=" * (-len(payload) % 4))
            meta = meta[:-7]
        else:
            data = urllib.parse.unquote_to_bytes(payload)
        return self.from_bytes(url, data, meta.split(";")[0] or "text/plain", meta)

    # -- http(s) ---------------------------------------------------------------------------------------------------------------
    def load_http(self, url, method, body, content_type, referer):
        if method == "GET" and not body and youtube.is_youtube(url):
            try:
                res = youtube.load(self, url, referer)
            except Cancelled:
                raise
            except Exception:                                         # anything unexpected: fall back to the page as served
                res = None
            if res is not None:
                return res
        if method == "GET" and not body:                               # X, Reddit, Twitch, TikTok ... (see sites.py)
            try:
                res = sites.load(self, url, referer)
            except Cancelled:
                raise
            except Exception:
                res = None
            if res is not None:
                return res
        headers = {"Content-Type": content_type} if content_type else {}
        resp = self._open(url, method, body, headers, referer)
        with resp:
            final = resp.geturl()
            status = getattr(resp, "status", None) or resp.code
            ctype = resp.headers.get("Content-Type", "")
            disposition = resp.headers.get("Content-Disposition", "")
            if status == 401:
                m = re.search(r'Basic\s+realm="?([^",]*)', resp.headers.get("WWW-Authenticate", ""), re.I)
                if m:
                    return Resource(url, status=401, auth=m.group(1) or "this site")
            name = urllib.parse.unquote(urllib.parse.urlsplit(final).path.rsplit("/", 1)[-1])
            kind = classify(ctype, name)
            if disposition.lower().lstrip().startswith("attachment") and kind != "media":
                kind = "download"
            if kind == "media":
                return self.media_resource(final, "audio" if ctype.lower().startswith("audio") or os.path.splitext(name)[1].lower() in AUDIO_EXT else "video",
                                           name or final)
            if kind == "download":
                return self.save_download(resp, final, disposition)
            data = self._read(resp)
        res = self.from_bytes(final, data, ctype.split(";")[0].strip().lower(), ctype)
        res.status = status
        if status >= 400 and not res.html.strip():
            return error_page(final, f"The server answered {status} {getattr(resp, 'reason', '')}", status)
        return res

    def save_download(self, resp, url, disposition):
        name = filename_for(disposition, url)
        path = unique_path(self.profile.downloads, name)
        total = int(resp.headers.get("Content-Length") or 0)
        done = 0
        part = Path(str(path) + ".part")
        try:
            with open(part, "wb") as out:
                while True:
                    chunk = resp.read(65536)
                    if not chunk:
                        break
                    out.write(chunk)
                    done += len(chunk)
                    if self.progress:
                        self.progress(f"Downloading {name}", done, total)
            os.replace(part, path)
        except BaseException:
            try:
                part.unlink()
            except OSError:
                pass
            raise
        body = (f"<h1>Downloaded</h1><p class=ok>{_html.escape(path.name)}</p><p class=dim>{done:,} bytes saved to "
                f"{_html.escape(str(path.parent))}</p><p><a href=\"{path.as_uri()}\">Open the file</a> | "
                f"<a href=\"about:home\">Home</a></p>")
        return Resource(url, _page("Downloaded", body), "Downloaded " + path.name)

    def cached_media(self, url):
        """The finished download of a video address, if there is one (nothing is fetched)."""
        try:
            return youtube.cached(self, url)
        except OSError:
            return None

    def fetch_media(self, url, label="video"):
        """A local file for a media address: the file itself, or a cached download (progress and Esc via self.progress)."""
        parts = urllib.parse.urlsplit(url)
        if parts.scheme == "file":
            return urllib.request.url2pathname(urllib.parse.unquote(parts.path))
        if parts.scheme not in ("http", "https"):
            raise OSError(f"can't play {url}")
        if youtube.is_youtube(url) and "/watch" in parts.path:
            return youtube.download(self, url, label)
        if sites.is_ytdlp_url(url):                                     # Twitch, TikTok, Vimeo ...: yt-dlp does the downloading
            return youtube.download(self, url, label, attempts=[[]])
        ext = os.path.splitext(parts.path)[1].lower()
        folder = self.profile.cache / "media"
        folder.mkdir(parents=True, exist_ok=True)
        target = folder / (hashlib.sha1(url.encode()).hexdigest()[:20] + (ext if ext in VIDEO_EXT | AUDIO_EXT else ".mp4"))
        if target.exists() and target.stat().st_size > 0:
            import cache
            cache.touch(target)
            return str(target)
        resp = self._open(url, "GET", None, {"Accept-Encoding": "identity"}, None, "media", timeout=30)
        part = Path(str(target) + ".part")
        with resp:
            status = getattr(resp, "status", None) or resp.code
            if status >= 400:
                raise OSError(f"the server answered {status}")
            total, done = int(resp.headers.get("Content-Length") or 0), 0
            try:
                with open(part, "wb") as out:
                    while True:
                        chunk = resp.read(262144)
                        if not chunk:
                            break
                        out.write(chunk)
                        done += len(chunk)
                        if self.progress:
                            self.progress(f"Downloading {label}", done, total)
                os.replace(part, target)
            except BaseException:
                try:
                    part.unlink()
                except OSError:
                    pass
                raise
        self.save_cookies()
        import cache
        cache.prune_media_folder(folder, protect=(target,))
        return str(target)

    # -- bytes -> a page ---------------------------------------------------------------------------------------------------------
    @staticmethod
    def decode(data, header=""):
        m = re.search(r"charset=([\w-]+)", header or "", re.I) or re.search(rb"<meta[^>]+charset=[\"']?([\w-]+)", data[:3000], re.I)
        enc = (m.group(1).decode() if m and isinstance(m.group(1), bytes) else m.group(1)) if m else "utf-8"
        if data[:3] == b"\xef\xbb\xbf":
            enc = "utf-8-sig"
        try:
            return data.decode(enc, "replace")
        except LookupError:
            return data.decode("utf-8", "replace")

    def media_resource(self, url, kind, name):
        tag = "audio" if kind == "audio" else "video"
        body = (f'<h2>{_html.escape(name)}</h2><p><{tag} src="{_html.escape(url)}" controls></{tag}></p>'
                "<p class=dim>Enter or a click plays it. Space pauses, arrows seek, q closes.</p>")
        return Resource(url, _page(name, body), name, auto_media=True)

    def from_bytes(self, url, data, ctype, header=""):
        ctype = (ctype or "").lower()
        name = urllib.parse.unquote(urllib.parse.urlsplit(url).path.rsplit("/", 1)[-1]) or url
        kind = classify(ctype, name)
        if kind == "sniff":
            kind = "html" if data.lstrip()[:15].lower().startswith((b"<!doctype", b"<html")) else "text" if b"\0" not in data[:512] else "download"
        if kind == "html":
            return Resource(url, self.decode(data, header))
        if kind == "image" and ctype != "image/svg+xml":
            body = f'<h2>{_html.escape(name)}</h2><p><img src="{_html.escape(url)}" alt="{_html.escape(name)}"></p>'
            return Resource(url, _page(name, body), name, auto_image=True)
        if kind in ("text", "html") or ctype == "image/svg+xml":
            text = self.decode(data, header)
            if ctype == "application/json":
                try:
                    text = json.dumps(json.loads(text), indent=2, ensure_ascii=False)
                except ValueError:
                    pass
            return Resource(url, _page(name, f"<pre>{_html.escape(text)}</pre>"), name)
        body = (f"<h1>{_html.escape(name)}</h1><p class=dim>{_html.escape(ctype or 'unknown type')}, {len(data):,} bytes.</p>"
                "<p>This browser can't display that kind of file.</p>")
        return Resource(url, _page(name, body), name)

    # -- about: -------------------------------------------------------------------------------------------------------------------
    def about(self, url):
        parts = urllib.parse.urlsplit(url)
        name, query = parts.path.lower(), urllib.parse.parse_qs(parts.query)
        pf = self.profile
        if name in ("blank", ""):
            return Resource(url, "<html><body></body></html>", "New page")
        if name == "go":
            return Resource(url, redirect=normalize_input((query.get("q") or [""])[0]))
        if name == "home":
            return self.home(url)
        if name == "bookmarks":
            if "remove" in query:
                pf.bookmarks = [b for b in pf.bookmarks if b["url"] != query["remove"][0]]
                pf._write("bookmarks.json", pf.bookmarks)
                return Resource(url, redirect="about:bookmarks")
            rows = "".join(f'<li><a href="{_html.escape(b["url"])}">{_html.escape(b["title"])}</a> '
                           f'<span class=dim>{_html.escape(b["url"])}</span> '
                           f'<a href="about:bookmarks?remove={urllib.parse.quote(b["url"])}">[remove]</a></li>' for b in pf.bookmarks)
            return Resource(url, _page("Bookmarks", f"<h1>Bookmarks</h1>{'<ul>' + rows + '</ul>' if rows else '<p class=dim>Nothing here yet. Press Ctrl+D or click the star to bookmark a page.</p>'}"), "Bookmarks")
        if name == "history":
            if "clear" in query:
                pf.clear_history()
                return Resource(url, redirect="about:history")
            rows = "".join(f'<li><a href="{_html.escape(h["url"])}">{_html.escape(h["title"])}</a> <span class=dim>{_html.escape(h["url"])}</span></li>'
                           for h in reversed(pf.history[-100:]))
            body = f"<h1>History</h1><p><a href=\"about:history?clear=1\">[clear history]</a></p><ul>{rows}</ul>"
            return Resource(url, _page("History", body), "History")
        if name == "storage":
            if "clear" in query:
                pf.clear_storage(query["clear"][0])
                return Resource(url, redirect="about:storage")
            blocks = []
            for origin, data in pf.storage_overview():
                items = "".join(f"<li><b>{_html.escape(k)}</b> = {_html.escape(str(v)[:120])}</li>" for k, v in sorted(data.items()))
                blocks.append(f'<h3>{_html.escape(origin)}</h3><p><a href="about:storage?clear={urllib.parse.quote(origin)}">[clear this site]</a></p><ul>{items}</ul>')
            body = ("<h1>Site storage</h1><p class=dim>localStorage saved by the pages you visited, one file per site in "
                    f"{_html.escape(str(pf.dir / 'localstorage'))}</p>" + ("".join(blocks) or "<p class=dim>Nothing stored yet.</p>")
                    + '<p><a href="about:storage?clear=all">[clear everything]</a></p>')
            return Resource(url, _page("Site storage", body), "Site storage")
        if name == "cookies":
            return self.cookies_page(url, query)
        if name == "cache":
            import cache                                                       # sizes and Clear links, see cache.py
            return cache.page(self, url, query)
        if name == "help":
            return Resource(url, _page("Help", HELP_HTML), "Help")
        return error_page(url, f"There is no page called about:{name}")

    def home(self, url):
        pf = self.profile
        pages = sorted(PAGES_DIR.glob("*.htm*")) if PAGES_DIR.exists() else []
        demo = "".join(f'<li><a href="{p.resolve().as_uri()}">{_html.escape(p.name)}</a></li>' for p in pages)
        marks = "".join(f'<li><a href="{_html.escape(b["url"])}">{_html.escape(b["title"])}</a></li>' for b in pf.bookmarks[-8:])
        recent = "".join(f'<li><a href="{_html.escape(h["url"])}">{_html.escape(h["title"])}</a></li>' for h in reversed(pf.history[-8:]))
        body = ("<h1>TUI Browser</h1><p class=dim>Type an address, a file name or a search below, or press Ctrl+L.</p>"
                '<form action="about:go"><input name="q" placeholder="address or search" required> <button type="submit">Go</button></form>'
                f"<h2>Demo pages</h2><ul>{demo or '<li class=dim>(no pages/ folder)</li>'}</ul>"
                "<h2>Big sites</h2><ul>"
                '<li><a href="https://www.youtube.com/">YouTube</a> (<a href="https://www.youtube.com/results?search_query=live&amp;sp=EgJAAQ%253D%253D">live now</a>)</li>'
                '<li><a href="https://www.reddit.com/">Reddit</a> | <a href="https://www.twitch.tv/">Twitch</a> | '
                '<a href="https://x.com/">X</a> | <a href="https://vimeo.com/">Vimeo</a> | <a href="https://www.tiktok.com/">TikTok</a></li>'
                '<li><a href="https://en.wikipedia.org/wiki/Main_Page">Wikipedia</a> (<a href="https://en.wikipedia.org/wiki/Special:Random">random article</a>)</li>'
                '<li><a href="about:mail">Mail</a> (Gmail, Outlook, Yahoo, iCloud ...) | <a href="https://news.google.com/">Google News</a> | '
                '<a href="https://translate.google.com/">Translate</a> | <a href="https://calendar.google.com/">Calendar</a></li></ul>'
                f"<h2>Bookmarks</h2><ul>{marks or '<li class=dim>none yet</li>'}</ul>"
                f"<h2>Recent</h2><ul>{recent or '<li class=dim>nothing yet</li>'}</ul>"
                '<p><a href="about:bookmarks">bookmarks</a> | <a href="about:history">history</a> | '
                '<a href="about:storage">site storage</a> | <a href="about:cache">cache</a> | <a href="about:help">keys &amp; mouse</a></p>')
        return Resource(url, _page("Home", body), "Home")

    def cookies_page(self, url, query):
        if "clear" in query:
            self.jar.clear()
            self.save_cookies(True)
            return Resource(url, redirect="about:cookies")
        if "del" in query:
            try:
                self.jar.clear(*json.loads(query["del"][0]))
            except (KeyError, ValueError, TypeError):
                pass
            self.save_cookies(True)
            return Resource(url, redirect="about:cookies")
        by_domain = {}
        for c in self.jar:
            by_domain.setdefault(c.domain, []).append(c)
        blocks = []
        for domain in sorted(by_domain):
            rows = []
            for c in sorted(by_domain[domain], key=lambda c: c.name):
                exp = "session" if c.expires is None else time.strftime("%Y-%m-%d %H:%M", time.localtime(c.expires))
                flags = ", ".join(f for f in ("secure" if c.secure else "", "HttpOnly" if c.has_nonstandard_attr("HttpOnly") else "") if f)
                key = urllib.parse.quote(json.dumps([c.domain, c.path, c.name]))
                rows.append(f"<li><b>{_html.escape(c.name)}</b> = {_html.escape(str(c.value)[:60])} <span class=dim>(expires {exp}"
                            f"{', ' + flags if flags else ''}; path {_html.escape(c.path)})</span> "
                            f'<a href="about:cookies?del={key}">[delete]</a></li>')
            blocks.append(f"<h3>{_html.escape(domain)}</h3><ul>{''.join(rows)}</ul>")
        body = ("<h1>Cookies</h1><p class=dim>Saved in " + _html.escape(str(self.jar.filename)) + ". Session cookies are forgotten when "
                "the browser closes.</p>" + ("".join(blocks) or "<p class=dim>No cookies yet.</p>")
                + '<p><a href="about:cookies?clear=1">[delete all cookies]</a></p>')
        return Resource(url, _page("Cookies", body), "Cookies")


HELP_HTML = """<h1>Keys and mouse</h1>
<h2>Mouse</h2>
<ul><li>Click links, buttons, checkboxes, radio buttons, drop-downs, images and text fields.</li>
<li>Click a label to toggle its checkbox. Click the toolbar arrows to go back / forward, reload, or home.</li>
<li>Wheel scrolls (Shift+wheel scrolls sideways). Click the scroll bar to jump.</li></ul>
<h2>Navigation</h2>
<ul><li>Ctrl+L or F6: address bar (type a URL, a file name, or words to search)</li>
<li>Alt+Left / Alt+Right: back / forward. Ctrl+R or F5: reload. Alt+Home: home page</li>
<li>Ctrl+D: bookmark this page. F12: JavaScript console. about:cookies, about:storage</li>
<li>about:cache shows what is stored and clears it (videos, cookies, site storage, history, logs). The video cache also trims itself:
TUIBROWSER_CACHE_MB (default 2048) and TUIBROWSER_CACHE_DAYS (default 30), 0 = no limit. From the command line: python main.py --cache, python main.py --clear-cache [media|cache|data|all]</li></ul>
<h2>Page</h2>
<ul><li>Tab / Shift+Tab: next / previous control. Focus is highlighted; its accessible name appears in the status bar. Enter or Space: activate</li>
<li>Ctrl+F: find text on this page. F3 / Shift+F3: next / previous match</li>
<li>Arrows, PgUp / PgDn, Home / End, Space: scroll. Esc: leave a field</li>
<li>In fields: normal editing, Ctrl+A / Ctrl+E start / end, Ctrl+W delete word, Ctrl+U clear to start</li></ul>
<h2>Video and audio</h2>
<ul><li>Enter or a click on [video: ...] / [audio: ...] (or open an .mp4 / .mp3 / .gif address) plays it full screen</li>
<li>Space pause, Left / Right seek 5s (Shift: 30s), Up / Down volume, m mute, g picture mode, b blocks / plain, o loop, q close</li>
<li>Click the red bar to seek. Remote videos are downloaded first (Esc cancels) and cached</li>
<li>Live streams (YouTube live, Twitch, Kick ...) start at once and show a red LIVE mark: Space pauses and jumps back to now,
[ and ] line the sound up with the picture, there is nothing to seek</li>
<li>Long videos stream instead of downloading, so they can't be skipped through (TUIBROWSER_YT_STREAM_OVER=0 turns that off)</li></ul>
<h2>Sites that need help</h2>
<ul><li>YouTube, Twitch, TikTok, Vimeo ...: shown as plain pages, played through yt-dlp (+ ffmpeg for live)</li>
<li>Wikipedia opens as a clean article (one request; infobox after the first paragraph, no citation markers). [original page] at the bottom shows the real one; TUIBROWSER_WIKI=0 turns it off</li>
<li>about:mail is a mail program for Gmail, Outlook, Yahoo, iCloud and any IMAP account (Gmail needs an App Password; your password is never saved). Shared Google Docs, Sheets, Slides and Drive files open as pages; Calendar shows any iCal address; Translate and News work too</li>
<li>Reddit is read from its public JSON and shown as plain pages (subreddits, threads with comments, users, search); if Reddit refuses, the page says why. TUIBROWSER_REDDIT=0 turns it off. google.com/search opens as a DuckDuckGo search. A post or profile on X shows through fxtwitter</li>
<li>Instagram and Facebook need your browser's login: set TUIBROWSER_YT_COOKIES_FROM=firefox (or chrome, edge, brave)</li></ul>
<h2>Quit</h2><ul><li>Ctrl+Q or Ctrl+C</li></ul>"""



# ------------------------------------------------------------------------------------------------- forms
def _file_part(path):
    path = os.path.expanduser(str(path).strip())
    if not path:
        return ("", b"", "application/octet-stream")
    try:
        with open(path, "rb") as fh:
            return (os.path.basename(path), fh.read(), mimetypes.guess_type(path)[0] or "application/octet-stream")
    except OSError as exc:
        raise ValueError(f"can't read the file '{path}': {exc.strerror or exc}")


def form_entries(form_el, submitter=None, files=False):
    """[(name, value)] the way a browser submits a form (value is (filename, bytes, type) for uploads when files=True)."""
    h = helper
    out = []
    for el in form_el.walk():
        if h._is_disabled(el):
            continue
        name = el.attributes.get("name")
        if isinstance(el, h.input_):
            if not name or el.kind in h.BUTTON_KINDS or str(el.attributes.get("type") or "").lower() == "image":
                continue
            if str(el.attributes.get("type") or "").lower() == "file":
                out.append((name, _file_part(el.value) if files else os.path.basename(el.value.strip())))
            elif el.kind in ("checkbox", "radio"):
                if el.checked:
                    out.append((name, str(el.attributes.get("value") or "on")))
            else:
                out.append((name, el.value))
        elif isinstance(el, (h.select, h.textarea)) and name:
            out.append((name, el.value))
    if submitter is not None and submitter.attributes.get("name"):
        out.append((str(submitter.attributes["name"]), str(submitter.attributes.get("value") or "")))
    return out


def encode_multipart(parts):
    boundary = "----TUIBrowserFormBoundary" + uuid.uuid4().hex[:16]
    esc = lambda s: str(s).replace("\\", "\\\\").replace('"', "%22").replace("\r", "%0D").replace("\n", "%0A")
    body = bytearray()
    for name, value in parts:
        body += f"--{boundary}\r\n".encode()
        if isinstance(value, tuple):
            fname, data, ctype = value
            body += f'Content-Disposition: form-data; name="{esc(name)}"; filename="{esc(fname)}"\r\nContent-Type: {ctype}\r\n\r\n'.encode()
            body += data
        else:
            body += f'Content-Disposition: form-data; name="{esc(name)}"\r\n\r\n'.encode() + str(value).replace("\r\n", "\n").replace("\n", "\r\n").encode("utf-8")
        body += b"\r\n"
    body += f"--{boundary}--\r\n".encode()
    return bytes(body), f"multipart/form-data; boundary={boundary}"


def build_submission(page_url, form_el, submitter=None, base=None):
    """(method, url, body, content_type) for submitting `form_el`."""
    attrs = form_el.attributes
    sattrs = submitter.attributes if submitter is not None else {}
    method = str(sattrs.get("formmethod") or attrs.get("method") or "get").upper()
    action = str(sattrs.get("formaction") or attrs.get("action") or "")
    target = urllib.parse.urljoin(base or page_url, action) if action else strip_fragment(page_url)
    enctype = str(sattrs.get("formenctype") or attrs.get("enctype") or "").lower()
    if method == "POST":
        if enctype == "multipart/form-data":
            body, ctype = encode_multipart(form_entries(form_el, submitter, files=True))
            return "POST", target, body, ctype
        entries = form_entries(form_el, submitter)
        if enctype == "text/plain":
            return "POST", target, "\r\n".join(f"{k}={v}" for k, v in entries).encode(), "text/plain"
        return "POST", target, urllib.parse.urlencode(entries).encode(), "application/x-www-form-urlencoded"
    query = urllib.parse.urlencode(form_entries(form_el, submitter))
    parts = urllib.parse.urlsplit(target)
    return "GET", urllib.parse.urlunsplit(parts._replace(query=query, fragment="")), None, None
