"""Live streams (and very long videos) for the terminal browser.

A live stream never ends, so it can't be "downloaded, then played" the way a normal video is. Instead the
player hands a stream address to ffmpeg and shows what comes out as it arrives (see video.LiveSource).

This module only answers one question: *where do I get the stream from?*

    live.register(url, hls=..., label="LIVE")   a page says "this address is a live stream" (youtube.py, sites.py)
    live.lookup(url)                            the browser asks, before it tries to download something
    live.candidates(url, info, height)          ways to open it, best first (a generator: slow ones are lazy)

The ways, in the order they are tried:
    1. the HLS address the page itself carried (YouTube puts one in its player data), the 360-480p variant of it
    2. `yt-dlp -g`: the address yt-dlp finds (works for Twitch, Kick, Vimeo live, ...)
    3. yt-dlp piping the stream into ffmpeg (yt-dlp sends the headers some servers insist on)
"""
import re
import subprocess
import urllib.parse
import urllib.request

UA = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) "
      "Chrome/124.0 Safari/537.36")
REGISTRY = {}                   # address -> {"hls": str | None, "title": str, "label": "LIVE" | "STREAM", "pipe_first": bool}
MAX_HEIGHT = 480                # a terminal shows little detail: more pixels only cost time


def _key(url):
    return str(url).split("#", 1)[0]


def register(url, hls=None, title="", label="LIVE", pipe_first=False):
    """Remember that `url` plays as a stream, not as a file."""
    REGISTRY[_key(url)] = {"hls": hls, "title": title, "label": label, "pipe_first": pipe_first}


def lookup(url):
    return REGISTRY.get(_key(url))


# ------------------------------------------------------------------------------------------------ HLS
def pick_variant(master, base, max_height=MAX_HEIGHT):
    """The address of the best variant not taller than `max_height` in an HLS master playlist (else the smallest).
    A playlist that is not a master one (no #EXT-X-STREAM-INF) is returned as it is: `base`."""
    variants, pending = [], None
    for raw in str(master).splitlines():
        line = raw.strip()
        if line.startswith("#EXT-X-STREAM-INF"):
            res = re.search(r"RESOLUTION=(\d+)x(\d+)", line)
            bw = re.search(r"(?<![A-Z-])BANDWIDTH=(\d+)", line)
            pending = (int(res.group(2)) if res else 0, int(bw.group(1)) if bw else 0)
        elif pending is not None and line and not line.startswith("#"):
            variants.append((pending[0], pending[1], urllib.parse.urljoin(base, line)))
            pending = None
    if not variants:
        return base
    fits = [v for v in variants if 0 < v[0] <= max_height]
    if fits:
        return max(fits, key=lambda v: (v[0], v[1]))[2]
    known = [v for v in variants if v[0] > 0]
    if known:
        return min(known, key=lambda v: (v[0], v[1]))[2]
    return min(variants, key=lambda v: v[1])[2]          # no resolutions given: the lightest one


def _fetch_text(url, timeout=8):
    req = urllib.request.Request(url, headers={"User-Agent": UA, "Accept": "*/*"})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read(2_000_000).decode("utf-8", "replace")


# ------------------------------------------------------------------------------------------------ yt-dlp
# Several YouTube "clients" in one yt-dlp run: each one exposes live streams differently, and which of them works changes
# from month to month. Other sites ignore this.
MULTI_CLIENT = ["--extractor-args", "youtube:player_client=default,web_safari,mweb,tv,ios"]


def hint_for(text):
    """A sentence telling what to do about a known yt-dlp problem, or ''."""
    t = str(text or "")
    if re.search(r"sign in to confirm|not a bot", t, re.I):
        return "Give yt-dlp your browser's login: TUIBROWSER_YT_COOKIES_FROM=firefox (or chrome, edge, brave)"
    if re.search(r"No video formats found|Requested format is not available|JavaScript runtime|n challenge|nsig|signature solving|PO Token", t, re.I):
        import shutil
        import youtube
        steps = []
        age = youtube.ytdlp_age_days()
        steps.append(f'update it (this one is {age} days old): pip install -U "yt-dlp[default]"' if age and age > 45
                     else 'update it: pip install -U "yt-dlp[default]"')
        if not any(shutil.which(r) for r in ("deno", "node", "bun")):
            steps.append("install Deno (winget install DenoLand.Deno) or Node.js, which yt-dlp needs to read YouTube's player")
        return "YouTube is changing faster than this yt-dlp: " + ", and ".join(steps) + ", then restart the browser"
    return ""


def _address_from_ytdlp(url, height, timeout=30, say=None):
    """`yt-dlp -g` for a stream: (the first address it prints, ''), or (None, why)."""
    import youtube
    cmds = youtube._ytdlp_commands()
    if not cmds:
        return None, "yt-dlp is not installed (pip install yt-dlp)"
    fmt = f"best[height<={height}]/best"
    why = ""
    for n, extra in enumerate((MULTI_CLIENT, []) if youtube.is_youtube(url) else ([],)):
        if say and n:
            say("Asking yt-dlp again (default settings)...")
        try:
            done = subprocess.run(cmds[0] + ["-g", "--no-playlist", "-f", fmt] + youtube._common_args() + extra + [url],
                                  capture_output=True, text=True, timeout=timeout, stdin=subprocess.DEVNULL, errors="replace")
        except subprocess.TimeoutExpired:
            why = f"yt-dlp took longer than {timeout}s"
            continue
        except (OSError, subprocess.SubprocessError) as exc:
            return None, f"yt-dlp: {exc}"
        lines = [ln.strip() for ln in done.stdout.splitlines() if ln.strip().startswith("http")]
        if done.returncode == 0 and lines:
            return lines[0], ""
        errs = [ln.strip() for ln in done.stderr.splitlines() if ln.strip().startswith("ERROR")]
        warns = [ln.strip() for ln in done.stderr.splitlines() if ln.strip().startswith("WARNING") and re.search(r"JavaScript|runtime|PO Token|challenge", ln, re.I)]
        why = re.sub(r"^ERROR:\s*", "", errs[-1]) if errs else why
        if warns:
            why += " [" + re.sub(r"^WARNING:\s*", "", warns[0])[:160] + "]"
        if re.search(r"sign in to confirm|not a bot|is offline|not currently live|private video", " ".join(errs), re.I):
            break                                            # another try won't change this
    return None, why or "yt-dlp found no stream address"


def pipe_command(url, height):
    """The yt-dlp command that writes the stream to stdout (for ffmpeg to read), or None without yt-dlp."""
    import youtube
    cmds = youtube._ytdlp_commands()
    if not cmds:
        return None
    return (cmds[0] + ["--no-playlist", "-q", "--hls-use-mpegts", "-f", f"best[height<={height}]/best"]
            + youtube._common_args() + (MULTI_CLIENT if youtube.is_youtube(url) else []) + ["-o", "-", url])


def candidates(url, info=None, height=MAX_HEIGHT, notify=None):
    """Yield ("url", address, label) / ("pipe", command, label) ways to open `url`, best first. Slow steps run only when
    reached. `notify(text)` is told what is going on, for the 'Connecting...' screen. Why `yt-dlp -g` failed (if it did)
    ends up in `candidates.why`; the labels name each way in the error message."""
    info = info or lookup(url) or {}
    say = notify or (lambda text: None)
    candidates.why = ""
    pipe_first = info.get("pipe_first")
    if pipe_first:
        cmd = pipe_command(url, height)
        if cmd:
            say("Starting the stream...")
            yield "pipe", cmd, "yt-dlp pipe"
    hls = info.get("hls")
    if hls:
        say("Reading the stream list...")
        try:
            variant = pick_variant(_fetch_text(hls), hls, height)
        except Exception as exc:                              # the list could not be read by us: ffmpeg may still manage
            candidates.why = f"stream list: {exc}"
            variant = hls
        yield "url", variant, "page stream"
        if variant != hls:
            yield "url", hls, "page stream (any quality)"      # the whole list: ffmpeg chooses
    if not pipe_first:
        say("Asking yt-dlp for the stream...")
        addr, why = _address_from_ytdlp(url, height, say=say)
        if addr:
            yield "url", addr, "yt-dlp address"
        else:
            candidates.why = why or candidates.why
        cmd = pipe_command(url, height)
        if cmd:
            say("Starting the stream through yt-dlp...")
            yield "pipe", cmd, "yt-dlp pipe"


candidates.why = ""
