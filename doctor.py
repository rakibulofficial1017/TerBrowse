"""python main.py --doctor [VIDEO-ADDRESS]   checks what video, live streams and sound need, and says what to fix.

With an address it also asks yt-dlp what it can see there (`yt-dlp -F`), which is what to send along when a video won't play."""
import importlib.util
import os
import shutil
import subprocess
import sys


def _line(ok, what, detail="", fix=""):
    mark = "ok  " if ok else "FIX "
    print(f"  [{mark}] {what}" + (f": {detail}" if detail else ""))
    if not ok and fix:
        print(f"         -> {fix}")


def run(address=None):
    import youtube, live
    print("TUI browser doctor\n")
    print("Python packages")
    for module, package, need in (("numpy", "numpy", "video and live streams"), ("cv2", "opencv-python", "video"),
                                  ("pygame", "pygame", "sound"), ("PIL", "Pillow", "images")):
        have = importlib.util.find_spec(module) is not None
        _line(have, f"{package}", "installed" if have else f"missing (needed for {need})", f"pip install {package}")
    print("\nPrograms")
    try:
        import video
        ffmpeg = video.find_ffmpeg()
    except Exception:
        ffmpeg = None
    _line(bool(ffmpeg), "ffmpeg", ffmpeg or "not found (live streams need it)", "install ffmpeg and put it on PATH, or: pip install imageio-ffmpeg")
    cmds = youtube._ytdlp_commands()
    _line(bool(cmds), "yt-dlp", " ".join(cmds[0]) if cmds else "not found", "pip install -U yt-dlp")
    if cmds:
        version, age = youtube.ytdlp_version(), youtube.ytdlp_age_days()
        stale = age is not None and age > 45
        _line(bool(version) and not stale, "yt-dlp version", f"{version or 'unknown'}" + (f" ({age} days old)" if age is not None else ""),
              'YouTube changes often: pip install -U "yt-dlp[default]"')
    _line(bool(shutil.which("curl")), "curl", shutil.which("curl") or "not found (only used as a last way to reach Reddit)", "Windows 10 and 11 include curl.exe; others: install curl")
    runtimes = [r for r in ("deno", "node", "bun") if shutil.which(r)]
    _line(bool(runtimes), "JavaScript runtime (for YouTube)", ", ".join(runtimes) if runtimes else "none found",
          "install Deno (winget install DenoLand.Deno) or Node.js")
    extra = youtube._js_args()
    if extra:
        print(f"         (only {extra[-1]} found, so yt-dlp is told to use it: {' '.join(extra)})")
    print("\nSettings")
    for name in ("TUIBROWSER_YT_COOKIES_FROM", "TUIBROWSER_YT_COOKIES", "TUIBROWSER_YT_JS", "TUIBROWSER_YT_HEIGHT",
                 "TUIBROWSER_YT_PREFETCH", "TUIBROWSER_YT_STREAM_OVER", "TUIBROWSER_WIKI", "TUIBROWSER_REDDIT", "TUIBROWSER_REDDIT_MIRROR"):
        if os.environ.get(name):
            print(f"  {name} = {os.environ[name]}")
    if address and cmds:
        print(f"\nWhat yt-dlp sees at {address}\n")
        args = cmds[0] + ["--no-playlist", "-F"] + youtube._common_args() + (live.MULTI_CLIENT if youtube.is_youtube(address) else []) + [address]
        try:
            done = subprocess.run(args, capture_output=True, text=True, timeout=90, stdin=subprocess.DEVNULL, errors="replace")
            print((done.stdout + done.stderr).strip()[-3500:] or "(no output)")
        except (OSError, subprocess.SubprocessError) as exc:
            print(f"could not run yt-dlp: {exc}")
    elif address:
        print("\n(yt-dlp is not installed, so there is nothing to ask.)")
    return 0
