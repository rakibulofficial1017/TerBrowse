"""Other big sites a terminal browser can't run, shown as plain pages (the same idea as youtube.py).

    sites.load(loader, url, referer)  ->  router.Resource, or None to let the ordinary page loader have a go

What is covered, and how (nothing here runs a site's JavaScript):

    Google search          sent to DuckDuckGo's plain-HTML search (google.com/search is an empty shell without JavaScript)
    Reddit                 read from its public JSON and shown as plain pages (see reddit.py)
    Wikipedia              cleaned up for reading, straight from its API (see wikipedia.py)
    Gmail and other mail   a built-in mail program at about:mail (see mail.py)
    Google Docs, Sheets, Slides, Drive, Calendar, Translate, News   see google.py
    X / Twitter            one post or one profile, read from the public fxtwitter API (a timeline or search needs a login)
    Twitch, Kick           the channel page plays the live stream (the same live player YouTube uses)
    TikTok, Instagram, Facebook, Vimeo, Dailymotion, Rumble, Bilibili, Odysee, Streamable, SoundCloud, v.redd.it ...
                           anything yt-dlp can open: a page with the title, who made it, and a <video> that plays it
                           (live ones stream, others are downloaded first and cached, like YouTube)

Pages that need a login (Instagram, Facebook, some TikTok) work when yt-dlp has your browser's cookies:
    set TUIBROWSER_YT_COOKIES_FROM=firefox  (or chrome, edge, brave)   or   TUIBROWSER_YT_COOKIES=path\\to\\cookies.txt
"""
import json
import re
import subprocess
import urllib.parse

import live
import youtube
from youtube import _e, _page

SEARCH_URL = "https://html.duckduckgo.com/html/?q="
# Webmail sites -> the built-in mail (about:mail), with the provider so the sign-in page can say what it needs
GOOGLE_APP_HOSTS = {"docs.google.com", "sheets.google.com", "slides.google.com", "drive.google.com", "calendar.google.com", "translate.google.com", "news.google.com"}
MAIL_HOSTS = {"mail.google.com": "gmail.com", "gmail.com": "gmail.com", "www.gmail.com": "gmail.com", "inbox.google.com": "gmail.com",
              "outlook.live.com": "outlook.com", "outlook.office.com": "outlook.com", "outlook.office365.com": "outlook.com", "mail.yahoo.com": "yahoo.com",
              "mail.aol.com": "aol.com", "mail.zoho.com": "zoho.com", "app.fastmail.com": "fastmail.com"}

REDDIT_HOSTS = {"reddit.com", "www.reddit.com", "old.reddit.com", "new.reddit.com", "m.reddit.com", "np.reddit.com", "sh.reddit.com",
                "amp.reddit.com", "i.reddit.com"}
TWITTER_HOSTS = {"twitter.com", "www.twitter.com", "mobile.twitter.com", "x.com", "www.x.com", "mobile.x.com",
                 "fxtwitter.com", "fixupx.com", "vxtwitter.com"}
TWITTER_RESERVED = {"home", "explore", "search", "i", "login", "logout", "settings", "notifications", "messages", "compose",
                    "hashtag", "intent", "share", "tos", "privacy", "about", "signup", "account", "following", "lists", "jobs"}

# site -> name shown on the page. A host matches itself and anything under it (m.twitch.tv, www.tiktok.com ...)
YTDLP_SITES = {
    "twitch.tv": "Twitch", "kick.com": "Kick", "tiktok.com": "TikTok", "instagram.com": "Instagram",
    "facebook.com": "Facebook", "fb.watch": "Facebook", "vimeo.com": "Vimeo", "dailymotion.com": "Dailymotion",
    "dai.ly": "Dailymotion", "rumble.com": "Rumble", "bilibili.com": "Bilibili", "b23.tv": "Bilibili",
    "odysee.com": "Odysee", "streamable.com": "Streamable", "soundcloud.com": "SoundCloud", "v.redd.it": "Reddit video",
    "nicovideo.jp": "Niconico", "bitchute.com": "BitChute", "twitch.com": "Twitch",
}
AUDIO_SITES = {"SoundCloud"}


def _host(url):
    try:
        return (urllib.parse.urlsplit(url).hostname or "").lower()
    except ValueError:
        return ""


def ytdlp_site(url):
    """The name of the yt-dlp-handled site this address belongs to, or None."""
    parts = urllib.parse.urlsplit(url)
    if parts.scheme not in ("http", "https"):
        return None
    host = _host(url)
    for domain, name in YTDLP_SITES.items():
        if host == domain or host.endswith("." + domain):
            return name
    return None


def is_ytdlp_url(url):
    """True for a page of one of those sites that holds a single video (so the browser plays it through yt-dlp)."""
    return ytdlp_site(url) is not None and not _is_home(url)


def _is_home(url):
    return urllib.parse.urlsplit(url).path.strip("/") == ""


# ---------------------------------------------------------------------------------------------- small helpers
def _n(value):
    try:
        return f"{int(value):,}"
    except (TypeError, ValueError):
        return str(value or "")


def _clock(seconds):
    try:
        secs = int(seconds)
    except (TypeError, ValueError):
        return ""
    h, rem = divmod(secs, 3600)
    return f"{h}:{rem // 60:02d}:{rem % 60:02d}" if h else f"{rem // 60}:{rem % 60:02d}"


def _date(stamp):
    s = str(stamp or "")
    return f"{s[:4]}-{s[4:6]}-{s[6:8]}" if re.fullmatch(r"\d{8}", s) else s[:10]


def _resource(url, title, body):
    import router
    res = router.Resource(url, _page(title, body), title)
    return res


def _fetch_json(loader, url):
    """(data, status) of a JSON address, or (None, message)."""
    try:
        resp = loader._open(url, "GET", None, {"Accept": "application/json"}, None, "xhr", timeout=15)
        with resp:
            status = getattr(resp, "status", None) or resp.code
            raw = loader._read(resp)
        text = raw.decode("utf-8", "replace") if isinstance(raw, (bytes, bytearray)) else str(raw)
        try:
            return json.loads(text), status
        except ValueError:
            return None, f"the site answered {status} with something that is not data"
    except Exception as exc:
        return None, str(exc)


# ---------------------------------------------------------------------------------------------- Google, Reddit
def _google(url):
    parts = urllib.parse.urlsplit(url)
    host = _host(url)
    if not re.fullmatch(r"(www\.)?google\.[a-z]{2,3}(\.[a-z]{2})?", host):
        return None
    q = (urllib.parse.parse_qs(parts.query).get("q") or [""])[0]
    if parts.path in ("/search", "/webhp", "/") and q:
        import router
        return router.Resource(url, redirect=SEARCH_URL + urllib.parse.quote_plus(q))
    if parts.path in ("", "/", "/webhp"):
        import router
        return router.Resource(url, redirect="about:home")
    return None


# ---------------------------------------------------------------------------------------------- X / Twitter
def _twitter(loader, url):
    if _host(url) not in TWITTER_HOSTS:
        return None
    parts = urllib.parse.urlsplit(url)
    segs = [p for p in parts.path.split("/") if p]
    if len(segs) >= 3 and segs[1] in ("status", "statuses") and segs[2].isdigit():
        api = f"https://api.fxtwitter.com/{segs[0]}/status/{segs[2]}"
        data, status = _fetch_json(loader, api)
        tweet = (data or {}).get("tweet") if isinstance(data, dict) else None
        if not tweet:
            msg = (data or {}).get("message") if isinstance(data, dict) else str(status)
            return _resource(url, "X post", f'<h1>This post can\'t be shown</h1><p class="bad">{_e(msg or "not found")}</p>'
                                            '<p class="dim">It may be deleted, private, or from an account that hides its posts.</p>')
        return _resource(url, _tweet_title(tweet), _tweet_body(tweet, url))
    if len(segs) == 1 and segs[0].lower() not in TWITTER_RESERVED:
        data, status = _fetch_json(loader, f"https://api.fxtwitter.com/{segs[0]}")
        user = (data or {}).get("user") if isinstance(data, dict) else None
        if not user:
            msg = (data or {}).get("message") if isinstance(data, dict) else str(status)
            return _resource(url, "X profile", f'<h1>This profile can\'t be shown</h1><p class="bad">{_e(msg or "not found")}</p>')
        return _resource(url, f"{user.get('name', segs[0])} (@{user.get('screen_name', segs[0])})", _user_body(user))
    q = (urllib.parse.parse_qs(parts.query).get("q") or [""])[0]
    body = ('<h1>X needs a login for this</h1><p class="dim">This browser can show a single post '
            '(x.com/name/status/123) or a profile (x.com/name), but not timelines or search, which X only gives to signed-in browsers.</p>'
            f'<form action="{SEARCH_URL.split("?")[0]}" method="get"><input name="q" value="site:x.com {_e(q)}"> <button>Search the web for posts</button></form>')
    return _resource(url, "X", body)


def _tweet_title(tweet):
    who = (tweet.get("author") or {})
    text = re.sub(r"\s+", " ", str(tweet.get("text") or "")).strip()
    return f"{who.get('name', '')} (@{who.get('screen_name', '')}): {text[:60]}".strip()


def _media_html(tweet):
    out = []
    media = tweet.get("media") or {}
    items = media.get("all") or (media.get("photos") or []) + (media.get("videos") or [])
    for m in items:
        if not isinstance(m, dict) or not m.get("url"):
            continue
        kind = str(m.get("type", "")).lower()
        if kind in ("video", "gif", "animated_gif"):
            out.append(f'<p><video src="{_e(m["url"])}" controls></video></p>')
        else:
            out.append(f'<p><img src="{_e(m["url"])}" alt="photo"></p>')
    return "".join(out)


def _tweet_body(tweet, url):
    who = tweet.get("author") or {}
    handle = who.get("screen_name", "")
    stats = [f"{_n(tweet.get(k))} {label}" for k, label in (("replies", "replies"), ("retweets", "reposts"), ("likes", "likes"), ("views", "views"))
             if tweet.get(k) not in (None, "")]
    body = (f'<h1><a href="https://x.com/{_e(handle)}">{_e(who.get("name", handle))}</a> <span class="dim">@{_e(handle)}</span></h1>'
            f'<p class="dim">{_e(tweet.get("created_at", ""))}</p>'
            f'<p>{_e(tweet.get("text", ""))}</p>' + _media_html(tweet))
    quote = tweet.get("quote")
    if isinstance(quote, dict):
        qa = quote.get("author") or {}
        body += (f'<h3>Quoting {_e(qa.get("name", ""))} @{_e(qa.get("screen_name", ""))}</h3>'
                 f'<p>{_e(quote.get("text", ""))}</p>' + _media_html(quote)
                 + (f'<p><a href="{_e(quote["url"])}">open the quoted post</a></p>' if quote.get("url") else ""))
    if tweet.get("replying_to"):
        body += f'<p class="dim">Reply to @{_e(tweet["replying_to"])}</p>'
    if stats:
        body += f'<p class="tag">{_e(" · ".join(stats))}</p>'
    body += '<p class="dim">Replies are not shown: X only gives them to signed-in browsers.</p>'
    return body


def _user_body(user):
    stats = [f"{_n(user.get(k))} {label}" for k, label in (("followers", "followers"), ("following", "following"), ("tweets", "posts"))
             if user.get(k) not in (None, "")]
    body = f'<h1>{_e(user.get("name", ""))} <span class="dim">@{_e(user.get("screen_name", ""))}</span></h1>'
    if user.get("description"):
        body += f'<p>{_e(user["description"])}</p>'
    extra = [x for x in (user.get("location"), user.get("website", {}).get("display_url") if isinstance(user.get("website"), dict) else user.get("website"),
                         ("joined " + str(user["joined"])) if user.get("joined") else "") if x]
    if extra:
        body += f'<p class="dim">{_e(" · ".join(str(x) for x in extra))}</p>'
    if stats:
        body += f'<p class="tag">{_e(" · ".join(stats))}</p>'
    body += ('<p class="dim">A profile\'s posts are not shown: X only gives timelines to signed-in browsers. '
             'Open a single post (x.com/name/status/123) to read it.</p>')
    return body


# ---------------------------------------------------------------------------------------------- yt-dlp sites
def ytdlp_info(url, timeout=45):
    """(info dict, '') from `yt-dlp -J`, or (None, why)."""
    cmds = youtube._ytdlp_commands()
    if not cmds:
        return None, "yt-dlp is needed for this site (pip install yt-dlp)."
    try:
        done = subprocess.run(cmds[0] + ["-J", "--no-playlist", "--no-warnings", "--skip-download"] + youtube._common_args() + [url],
                              capture_output=True, text=True, timeout=timeout, stdin=subprocess.DEVNULL, errors="replace")
    except subprocess.TimeoutExpired:
        return None, f"yt-dlp took longer than {timeout}s."
    except (OSError, subprocess.SubprocessError) as exc:
        return None, f"could not run yt-dlp: {exc}"
    if done.returncode == 0 and done.stdout.strip().startswith("{"):
        try:
            return json.loads(done.stdout), ""
        except ValueError:
            pass
    errs = [ln.strip() for ln in done.stderr.splitlines() if ln.strip().startswith("ERROR")]
    return None, re.sub(r"^ERROR:\s*", "", errs[-1] if errs else "yt-dlp found nothing to play here.")[:300]


def render_media(url, name, info, why=""):
    """(title, body) for a page of a yt-dlp site."""
    if info is None:
        hint = ""
        if re.search(r"login|log in|sign in|cookies|private|authenticat", why, re.I):
            hint = ('<p class="dim">This needs you to be signed in. Give yt-dlp your browser\'s login: set TUIBROWSER_YT_COOKIES_FROM '
                    'to your browser (firefox, chrome, edge, brave) while you are signed in there, then restart.</p>')
        elif re.search(r"offline|not currently live", why, re.I):
            hint = '<p class="dim">The channel is not live right now. Reload this page when it is.</p>'
        return f"{name}", f'<h1>{_e(name)}</h1><p class="bad">Can\'t play this: {_e(why)}</p>{hint}<p class="dim">{_e(url)}</p>'
    title = str(info.get("title") or info.get("fulltitle") or url)
    is_live = info.get("is_live") is True or info.get("live_status") == "is_live"
    by = info.get("uploader") or info.get("channel") or info.get("creator") or ""
    secs = info.get("duration")
    watchers = info.get("concurrent_view_count") if is_live else info.get("view_count")
    meta = [by, f"{_n(watchers)} {'watching' if is_live else 'views'}" if watchers else "", _date(info.get("upload_date")),
            "" if is_live else _clock(secs), name]
    audio = name in AUDIO_SITES or (info.get("vcodec") in ("none",) and info.get("acodec") not in (None, "none"))
    tag = "audio" if audio else "video"
    body = f"<h1>{_e(title)}</h1>"
    meta_text = _e(" · ".join(str(m) for m in meta if m))
    body += (f'<p><span class="bad">● LIVE</span> <span class="dim">{meta_text}</span></p>' if is_live else f'<p class="dim">{meta_text}</p>')
    ready, problem = youtube._live_ready() if is_live else (True, "")
    if not ready:
        body += f'<p class="bad">{_e(problem)}</p>'
    else:
        if is_live:
            live.register(url, hls=None, title=title, label="LIVE")
        elif (youtube.STREAM_OVER_MINUTES and isinstance(secs, (int, float)) and secs > youtube.STREAM_OVER_MINUTES * 60
              and not audio and youtube._live_ready()[0]):
            live.register(url, hls=None, title=title, label="STREAM", pipe_first=True)
        else:
            live.REGISTRY.pop(live._key(url), None)
        body += f'<p><{tag} src="{_e(url)}" controls></{tag}></p>'
        body += ('<p class="dim">Live: Enter or a click joins right away. Space pauses, [ and ] line the sound up, q closes.</p>' if is_live else
                 '<p class="dim">Enter or a click plays it (it is downloaded with yt-dlp first). Esc cancels the download.</p>')
    desc = str(info.get("description") or "").strip()
    if desc:
        body += f"<h3>Description</h3><pre>{_e(desc[:2000])}</pre>"
    return title, body


def _media_site(loader, url):
    name = ytdlp_site(url)
    if name is None:
        return None
    if _is_home(url):
        body = (f'<h1>{_e(name)}</h1><p class="dim">{_e(name)} is a JavaScript app, so its front page is empty here. '
                f'Open the address of a channel, video or post and this browser plays it with yt-dlp.</p>')
        return _resource(url, name, body)
    info, why = ytdlp_info(url)
    title, body = render_media(url, name, info, why)
    return _resource(url, title, body)


# ---------------------------------------------------------------------------------------------- entry point
def load(loader, url, referer=None):
    """A router.Resource for an address one of these adapters knows, or None."""
    host = _host(url)
    if not host:
        return None
    res = _google(url)
    if res is not None:
        return res
    if host in GOOGLE_APP_HOSTS or urllib.parse.urlsplit(url).path.lower().endswith(".ics"):     # Docs, Sheets, Drive, Calendar, Translate, News
        import google
        res = google.load(loader, url)
        if res is not None:
            return res
        if host in GOOGLE_APP_HOSTS:
            return None
    if host in MAIL_HOSTS:                                                   # their web pages are JavaScript apps: use the built-in mail
        hint = MAIL_HOSTS[host]
        import router
        return router.Resource(url, redirect="about:mail" + (f"?hint={hint}" if hint else ""))
    if host in REDDIT_HOSTS or host == "redd.it":
        import reddit
        return reddit.load(loader, url)
    if host.endswith("wikipedia.org"):
        import wikipedia
        return wikipedia.load(loader, url)
    if host in TWITTER_HOSTS:
        return _twitter(loader, url)
    return _media_site(loader, url)
