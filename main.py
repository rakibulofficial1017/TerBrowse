"""TUI browser.   python main.py [address | file]

    python main.py                      the home page (about:home)
    python main.py pages/index.html     a local file
    python main.py https://example.com  a web page
    python main.py "some words"         a search
    python main.py VIDEO.mp4            a video, GIF or audio file plays full screen (q closes it)
    python main.py https://www.youtube.com/watch?v=ID    a YouTube video, or a LIVE stream: it starts at once
    python main.py https://www.twitch.tv/NAME           Twitch, TikTok, Vimeo, X posts, Reddit ... shown as plain pages
    python main.py --ascii              plain-ASCII symbols for fonts without them
    python main.py --doctor [ADDRESS]   checks what video / live streams / sound need (and what yt-dlp sees at ADDRESS)
    python main.py --cache              what is stored on disk and how big (about:cache shows it in the browser)
    python main.py --clear-cache [WHAT] clear it: media partial logs session cookies storage history, or cache / data / all
                                        (--older-than DAYS limits media; --yes skips the question for cookies/history)
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))


def main(argv):
    if "--cache" in argv or "--clear-cache" in argv:
        import cache
        return cache.cli(argv)
    if "--doctor" in argv:
        import doctor
        return doctor.run(next((a for a in argv[1:] if a != "--doctor"), None))
    if "--ascii" in argv:
        os.environ["TUIBROWSER_ASCII"] = "1"
        argv = [a for a in argv if a != "--ascii"]
    if not (sys.stdin.isatty() and sys.stdout.isatty()):
        print("This browser needs an interactive terminal (stdin and stdout must be a tty).")
        return 1
    import helper
    import tui
    from browser import Browser
    helper.ANSI_OK = True
    helper.set_interactive(False) if hasattr(helper, "set_interactive") else None
    browser = Browser(tui.Terminal(), start=" ".join(argv[1:]) or None)
    browser.run()
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
