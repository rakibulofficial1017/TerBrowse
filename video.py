"""Video, GIF and audio playback in the terminal.

Frames are drawn with half-block characters, so every cell shows two pixels (twice the detail of one
coloured space per cell). Needs OpenCV for video (pip install opencv-python numpy), Pillow for GIFs,
and pygame + ffmpeg for sound (pip install pygame; ffmpeg on PATH or pip install imageio-ffmpeg).
Anything missing just turns that part off: no pygame = silent, no OpenCV = audio only.

Used by the browser for <video>, <audio>, animated GIFs and links to media files, and on its own:

    python video.py VIDEO.mp4 [--mode normal|grayscale|negative] [--spaces] [--loop] [--ascii]

Keys:   Space / k pause    Left / Right  -5s / +5s    Shift+Left / Right  -30s / +30s
        Up / Down volume   m mute    g picture mode    b blocks / spaces    o loop
        , / .  step a frame (paused)    0-9 jump to 0-90%    q / Esc close
Mouse:  click the bar to seek, click the picture to pause, wheel for volume, click [x] to close.
"""
import bisect
import io
import os
import re
import shutil
import subprocess
import sys
import threading
import time

os.environ.setdefault("OPENCV_LOG_LEVEL", "SILENT")           # no library chatter on a terminal we are drawing on
os.environ.setdefault("OPENCV_FFMPEG_LOGLEVEL", "-8")
try:
    import numpy as np
except ImportError:                                           # pragma: no cover
    np = None
try:
    import cv2
except ImportError:                                           # pragma: no cover
    cv2 = None

RATE, CHANNELS, SAMPLE_BYTES = 44100, 2, 2
FRAME_BYTES = CHANNELS * SAMPLE_BYTES
MODES = ("normal", "grayscale", "negative")
VIDEO_EXT = {".mp4", ".m4v", ".mov", ".webm", ".mkv", ".avi", ".flv", ".wmv", ".mpg", ".mpeg", ".ogv", ".3gp", ".ts", ".m2ts"}
AUDIO_EXT = {".mp3", ".m4a", ".aac", ".wav", ".ogg", ".oga", ".opus", ".flac", ".wma", ".aiff", ".mka"}


def kind_of(path):
    ext = os.path.splitext(str(path).split("?")[0])[1].lower()
    return "video" if ext in VIDEO_EXT else "audio" if ext in AUDIO_EXT else "gif" if ext == ".gif" else None


def find_ffmpeg():
    exe = shutil.which("ffmpeg")
    if exe:
        return exe
    try:
        import imageio_ffmpeg
        return imageio_ffmpeg.get_ffmpeg_exe()
    except Exception:
        return None


# ------------------------------------------------------------------------------------------------ picture sources
class VideoSource:
    """Frames of a video file by time. Decodes forward when it can, seeks when it must."""

    def __init__(self, path):
        if cv2 is None or np is None:
            raise RuntimeError("video needs OpenCV: pip install opencv-python")
        self.cap = cv2.VideoCapture(str(path))
        if not self.cap.isOpened():
            raise RuntimeError(f"could not open {path}")
        self.fps = self.cap.get(cv2.CAP_PROP_FPS) or 30.0
        if not 1 <= self.fps <= 240:
            self.fps = 30.0
        self.count = int(self.cap.get(cv2.CAP_PROP_FRAME_COUNT) or 0)
        self.duration = self.count / self.fps if self.count > 0 else None
        self.size = (int(self.cap.get(cv2.CAP_PROP_FRAME_WIDTH)), int(self.cap.get(cv2.CAP_PROP_FRAME_HEIGHT)))
        self.pos = 0                                            # index of the frame read() will return next
        self.last = None

    def frame_for_time(self, t):
        """(index, RGB array) of the frame to show at time t."""
        idx = max(int(t * self.fps), 0)
        if self.count > 0:
            idx = min(idx, self.count - 1)
        if idx == self.pos - 1 and self.last is not None:
            return idx, self.last
        if idx < self.pos - 1 or idx - self.pos > self.fps * 2:      # backwards, or far ahead: seek
            self.cap.set(cv2.CAP_PROP_POS_FRAMES, idx)
            self.pos = idx
        while self.pos < idx:                                         # behind schedule: skip frames cheaply
            if not self.cap.grab():
                break
            self.pos += 1
        ok, frame = self.cap.read()
        if not ok:
            return max(self.pos - 1, 0), self.last
        self.pos += 1
        self.last = cv2.cvtColor(frame, cv2.COLOR_BGR2RGB)
        return idx, self.last

    def close(self):
        self.cap.release()


class GifSource:
    """An animated GIF (or any multi-frame image Pillow can read)."""
    fps = 0

    def __init__(self, source):
        from PIL import Image, ImageSequence
        if np is None:
            raise RuntimeError("GIF playback needs numpy: pip install numpy")
        im = Image.open(source if not isinstance(source, (bytes, bytearray)) else io.BytesIO(source))
        self.frames, self.times, total = [], [], 0.0
        for frame in ImageSequence.Iterator(im):
            self.frames.append(np.asarray(frame.convert("RGB")))
            self.times.append(total)
            total += max(frame.info.get("duration", 100), 20) / 1000
            if len(self.frames) >= 600:
                break
        self.duration = total or 0.1
        self.size = (self.frames[0].shape[1], self.frames[0].shape[0])
        self.count = len(self.frames)

    def frame_for_time(self, t):
        i = max(bisect.bisect_right(self.times, t % self.duration) - 1, 0)
        return i, self.frames[i]

    def close(self):
        self.frames = []


# ------------------------------------------------------------------------------------------------ sound
class Audio:
    """The sound track: ffmpeg decodes it to raw PCM once, pygame plays slices of it, so seeking is instant."""

    def __init__(self, path):
        self.path, self.pcm, self.error = str(path), None, None
        self.ready = self.started = False
        self.duration = None
        self.volume, self.muted = 1.0, False
        self._sound = self._channel = None
        self._pg = None
        try:
            import pygame
            self._pg = pygame
        except ImportError:
            self.error = "no sound: pip install pygame"
            return
        if find_ffmpeg() is None:
            self.error = "no sound: ffmpeg not found (pip install imageio-ffmpeg)"
            return
        threading.Thread(target=self._decode, daemon=True).start()

    def _decode(self):
        try:
            done = subprocess.run([find_ffmpeg(), "-v", "error", "-i", self.path, "-vn", "-f", "s16le", "-acodec", "pcm_s16le",
                                   "-ac", str(CHANNELS), "-ar", str(RATE), "pipe:1"],
                                  stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, stdin=subprocess.DEVNULL)
            if done.returncode != 0 or not done.stdout:
                self.error = "this file has no sound track"
                return
            self.pcm = done.stdout
            self.duration = len(self.pcm) // FRAME_BYTES / RATE
            pg = self._pg
            if not pg.mixer.get_init():
                pg.mixer.pre_init(RATE, -16, CHANNELS, 1024)
                pg.mixer.init()
            self.ready = True
        except Exception as exc:
            self.error = f"no sound: {exc}"

    def start(self, t):
        """Play from t seconds."""
        self.stop()
        if not self.ready:
            return
        self.started = True
        offset = min(int(max(t, 0) * RATE) * FRAME_BYTES, len(self.pcm))
        if offset >= len(self.pcm):
            return
        try:
            self._sound = self._pg.mixer.Sound(buffer=bytes(memoryview(self.pcm)[offset:]))
            self._sound.set_volume(0 if self.muted else self.volume)
            self._channel = self._sound.play()
        except Exception as exc:
            self.error = f"no sound: {exc}"

    def stop(self):
        self.started = False
        if self._channel is not None:
            try:
                self._channel.stop()
            except Exception:
                pass
        self._channel = self._sound = None

    def pause(self, paused):
        if self._channel is not None:
            try:
                self._channel.pause() if paused else self._channel.unpause()
            except Exception:
                pass

    def set_volume(self, volume, muted):
        self.volume, self.muted = volume, muted
        if self._sound is not None:
            try:
                self._sound.set_volume(0 if muted else volume)
            except Exception:
                pass


# ------------------------------------------------------------------------------------------------ drawing
def _encode_runs(key, glyph, sgr):
    """One string per row of `key` (rows x width x channels): a colour code only where the colour changes, then the
    glyph repeated for the whole run. Works on whole rows with numpy, so flat areas cost almost nothing."""
    rows, width = key.shape[0], key.shape[1]
    change = np.ones((rows, width), dtype=bool)
    if width > 1:
        change[:, 1:] = (key[:, 1:] != key[:, :-1]).any(axis=2)
    out = []
    for y in range(rows):
        starts = np.flatnonzero(change[y])
        ends = np.append(starts[1:], width)
        colours = key[y, starts].tolist()
        out.append("".join([sgr % tuple(c) + glyph * (e - s) for c, s, e in zip(colours, starts.tolist(), ends.tolist())]))
    return out


def frame_rows(rgb, cols, rows, mode="normal", half=True):
    """A picture as `rows` strings of ANSI text, each exactly `cols` cells wide (the picture is centred, black around it)."""
    reset = "\x1b[0m"
    blank = reset + " " * cols
    if rgb is None or cols < 2 or rows < 1:
        return [blank] * max(rows, 0)
    h, w = rgb.shape[:2]
    scale = min(cols / w, rows * 2 / h)                          # a cell is about twice as tall as wide
    tw = max(int(w * scale), 1)
    th = max(int(h * scale) // 2 * 2, 2)
    img = cv2.resize(rgb, (tw, th if half else th // 2), interpolation=cv2.INTER_AREA if scale < 1 else cv2.INTER_LINEAR)
    if mode == "grayscale":
        gray = (img[..., 0] * 0.299 + img[..., 1] * 0.587 + img[..., 2] * 0.114).astype(np.uint8)
        img = np.stack([gray, gray, gray], axis=-1)
    elif mode == "negative":
        img = 255 - img
    img = (img >> 2) << 2                                        # fewer distinct colours: far shorter escape sequences
    if half:
        top, bottom = img[0::2], img[1::2]
        n = min(len(top), len(bottom))
        lines = _encode_runs(np.concatenate([top[:n], bottom[:n]], axis=2), "\u2580", "\x1b[38;2;%d;%d;%d;48;2;%d;%d;%dm")
    else:
        lines = _encode_runs(img, " ", "\x1b[48;2;%d;%d;%dm")
    left = (cols - tw) // 2
    pad_top = (rows - len(lines)) // 2
    out = [blank] * pad_top
    for line in lines:
        out.append(reset + " " * left + line + reset + " " * (cols - tw - left))
    out += [blank] * (rows - len(out))
    return out[:rows]


def clock(seconds):
    m, s = divmod(int(max(seconds, 0)), 60)
    h, m = divmod(m, 60)
    return f"{h}:{m:02d}:{s:02d}" if h else f"{m:02d}:{s:02d}"


class Player:
    """A media player as a state machine: feed it events with handle(), ask it for a screenful with render()."""

    def __init__(self, path, title="", kind=None, source_bytes=None, mode="normal", half=True, loop=False, ascii_ui=False):
        self.path, self.title = str(path or ""), title or os.path.basename(str(path or "")) or "media"
        self.kind = kind or kind_of(path) or "video"
        self.mode, self.half, self.loop = mode if mode in MODES else "normal", half, loop
        self.ascii = ascii_ui or os.environ.get("TUIBROWSER_ASCII", "") not in ("", "0")
        self.src, self.audio = None, None
        self.msg, self.msg_until = "", 0.0
        self.done = False
        self.volume, self.muted = 0.8, False
        self.playing = True
        self.pos, self.t_ref = 0.0, time.monotonic()
        self.frame, self.idx = None, -1
        self.bar = (0, 0)
        self.hit = {}
        self._sig = None
        self.ended = False
        problem = None
        try:
            if self.kind == "gif":
                self.src = GifSource(source_bytes if source_bytes is not None else path)
                self.loop = True
            elif self.kind == "video":
                self.src = VideoSource(path)
        except Exception as exc:
            problem = str(exc)
        if self.kind in ("video", "audio") and path:
            self.audio = Audio(path)
        self.duration = (self.src.duration if self.src else None)
        if self.src is None and (self.audio is None or self.audio.error):    # nothing we can show or play
            raise RuntimeError(problem or (self.audio.error if self.audio else "") or "nothing to play")
        if problem:
            self.say(problem + (" (playing the sound only)" if self.audio else ""), 8)
        self.fps = getattr(self.src, "fps", 0) or 30

    # -- clock -------------------------------------------------------------------------------------------------
    def say(self, text, seconds=3.0):
        self.msg, self.msg_until = text, time.monotonic() + seconds

    def position(self):
        pos = self.pos + (time.monotonic() - self.t_ref if self.playing else 0.0)
        dur = self.length()
        if dur and pos >= dur:
            if self.loop:
                self.seek(0)
                return 0.0
            self.pos, self.playing, self.ended = dur, False, True
            if self.audio:
                self.audio.stop()
            return dur
        return max(pos, 0.0)

    def length(self):
        if self.duration:
            return self.duration
        return self.audio.duration if self.audio and self.audio.duration else None

    def seek(self, t):
        dur = self.length()
        t = max(t, 0.0)
        if dur:
            t = min(t, max(dur - 0.05, 0))
        self.pos, self.t_ref, self.ended = t, time.monotonic(), False
        self.idx = -1
        if self.audio and self.audio.ready and self.playing:
            self.audio.start(t)
        self._sig = None

    def toggle(self):
        if self.ended:
            self.playing = True
            self.seek(0)
            return
        now = self.position()
        self.playing = not self.playing
        self.pos, self.t_ref = now, time.monotonic()
        if self.audio:
            if self.audio.started:
                self.audio.pause(not self.playing)
            elif self.playing and self.audio.ready:
                self.audio.start(now)
        self._sig = None

    def next_wake(self):
        if not self.playing or not self.src:
            return 0.1
        if self.src.fps:
            due = (int(self.position() * self.src.fps) + 1) / self.src.fps - self.position()
            return min(max(due, 0.002), 0.05)
        return 0.02

    def close(self):
        if self.audio:
            self.audio.stop()
        if self.src:
            self.src.close()

    # -- input -------------------------------------------------------------------------------------------------
    def handle(self, ev):
        """Returns False when the player should close."""
        self._sig = None
        if ev[0] == "key":
            return self.key(ev[1])
        if ev[0] == "mouse":
            return self.mouse(ev)
        return True

    def key(self, k):
        pos = self.position()
        if k in ("q", "esc", "ctrl+c", "ctrl+q", "backspace"):
            return False
        if k in (" ", "k", "enter"):
            self.toggle()
        elif k in ("left", "j"):
            self.seek(pos - 5)
        elif k in ("right", "l"):
            self.seek(pos + 5)
        elif k == "shift+left":
            self.seek(pos - 30)
        elif k == "shift+right":
            self.seek(pos + 30)
        elif k in ("up", "+", "="):
            self.set_volume(self.volume + 0.1)
        elif k in ("down", "-"):
            self.set_volume(self.volume - 0.1)
        elif k == "m":
            self.muted = not self.muted
            self.set_volume(self.volume)
        elif k == "g":
            self.mode = MODES[(MODES.index(self.mode) + 1) % len(MODES)]
            self.say(f"picture: {self.mode}")
            self.idx = -1
        elif k == "b":
            self.half = not self.half
            self.say("blocks" if self.half else "plain cells")
            self.idx = -1
        elif k == "o":
            self.loop = not self.loop
            self.say("loop on" if self.loop else "loop off")
        elif k in (",", ".") and not self.playing and self.fps:
            self.seek(pos + (1 if k == "." else -1) / self.fps)
        elif k.isdigit() and self.length():
            self.seek(self.length() * int(k) / 10)
        elif k == "home":
            self.seek(0)
        elif k == "end" and self.length():
            self.seek(self.length() - 0.1)
        return True

    def set_volume(self, v):
        self.volume = min(max(v, 0.0), 1.0)
        if self.audio:
            self.audio.set_volume(self.volume, self.muted)
        self.say("muted" if self.muted else f"volume {int(self.volume * 100)}%", 1.5)

    def mouse(self, ev):
        _, action, x, y, button, _ = ev
        if action == "wheel":
            self.set_volume(self.volume + (0.1 if button == "up" else -0.1))
            return True
        if action not in ("press", "drag") or button != "left":
            return True
        bar_row = self.hit.get("row")
        if y == bar_row:
            if action == "press":
                lo, hi = self.hit.get("close", (-1, -1))
                if lo <= x < hi:
                    return False
                lo, hi = self.hit.get("play", (-1, -1))
                if lo <= x < hi:
                    self.toggle()
                    return True
                lo, hi = self.hit.get("mode", (-1, -1))
                if lo <= x < hi:
                    return self.key("g")
            b0, b1 = self.bar
            if b0 <= x < b1 and self.length():
                self.seek(self.length() * (x - b0) / max(b1 - b0 - 1, 1))
        elif action == "press":
            self.toggle()
        return True

    # -- drawing -----------------------------------------------------------------------------------------------
    def render(self, cols, rows):
        """The screen as a list of `rows` strings, or None when nothing changed since the last call."""
        pos = self.position()
        if self.src is None and self.audio is not None and self.audio.error and not self.audio.ready:
            raise RuntimeError(self.audio.error)                     # audio-only, and the sound can't be decoded: nothing to show
        if self.audio and self.audio.ready and not self.audio.started and self.playing:
            self.audio.start(pos)                                    # sound finished decoding: join in at the right moment
        if self.audio and self.audio.error and not self.msg:
            self.say(self.audio.error, 6)
        fresh = False
        if self.src is not None:
            idx, frame = self.src.frame_for_time(pos)
            if idx != self.idx or self.frame is None:
                self.idx, self.frame, fresh = idx, frame, True
        msg = self.msg if time.monotonic() < self.msg_until else ""
        sig = (self.idx, int(pos * 2), self.playing, self.volume, self.muted, self.mode, self.half,
               self.loop, msg, cols, rows, self.ended)
        if sig == self._sig:
            return None
        self._sig = sig
        body_rows = max(rows - 1, 1)
        if self.src is not None:
            body = frame_rows(self.frame, cols, body_rows, self.mode, self.half)
        else:
            body = self.audio_screen(cols, body_rows, pos)
        return body + [self.bar_line(cols, pos, msg, rows - 1)]

    def audio_screen(self, cols, rows, pos):
        blank = "\x1b[0m" + " " * cols
        out = [blank] * rows
        title = ("♪ " if not self.ascii else "") + self.title
        lines = [(title[:cols], "\x1b[1m"), ("audio" + (" - ended" if self.ended else ""), "\x1b[2m")]
        top = max((rows - len(lines)) // 2, 0)
        for i, (text, style) in enumerate(lines):
            if top + i < rows:
                pad = max((cols - len(text)) // 2, 0)
                out[top + i] = "\x1b[0m" + " " * pad + style + text + "\x1b[0m" + " " * max(cols - pad - len(text), 0)
        return out

    def bar_line(self, cols, pos, msg, row):
        g = ({"play": ">", "pause": "|", "ended": "R", "vol": "vol", "close": "x", "fill": "=", "knob": "o", "rest": "-"} if self.ascii else
             {"play": "▶", "pause": "‖", "ended": "↻", "vol": "♪", "close": "✕", "fill": "━", "knob": "●", "rest": "─"})
        dur = self.length()
        icon = g["ended"] if self.ended else g["play"] if not self.playing else g["pause"]
        left = f" {icon} "
        times = f"{clock(pos)} / {clock(dur)} " if dur else f"{clock(pos)} "
        vol = "muted" if self.muted else f"{int(self.volume * 100)}%"
        right = f" {g['vol']} {vol}  {self.mode[:4]}{'  loop' if self.loop else ''}  [{g['close']}] "
        if msg:
            right = f" {msg} " + right
        bar_w = max(cols - len(left) - len(times) - len(right) - 1, 8)
        if len(left) + len(times) + len(right) + 8 > cols:                 # narrow terminal: drop the extras
            right = f" [{g['close']}] "
            bar_w = max(cols - len(left) - len(times) - len(right) - 1, 4)
        frac = min(pos / dur, 1.0) if dur else 0.0
        filled = min(int(frac * bar_w), bar_w - 1)
        bar = f"\x1b[31m{g['fill'] * filled}{g['knob']}\x1b[39m{g['rest'] * (bar_w - filled - 1)}"
        x = 0
        self.hit = {"row": row, "play": (0, len(left))}
        x = len(left) + len(times)
        self.bar = (x, x + bar_w)
        tail_x = x + bar_w
        self.hit["close"] = (tail_x + right.rindex("[") - 0, tail_x + len(right))
        if "mode" in right:
            self.hit["mode"] = (tail_x + right.index(self.mode[:4]), tail_x + right.index(self.mode[:4]) + 4)
        line = f"\x1b[0m\x1b[48;5;236m\x1b[38;5;252m{left}{times}{bar}\x1b[0m\x1b[48;5;236m\x1b[38;5;252m{right}"
        used = len(left) + len(times) + bar_w + len(right)
        return line + " " * max(cols - used, 0) + "\x1b[0m"


# ------------------------------------------------------------------------------------------------ live streams
class LiveAudio:
    """Sound for a stream: ffmpeg sends raw PCM to a socket on this machine, and chunks of it are queued to pygame as
    they arrive. (A socket, not a second pipe, because it works the same on Windows and needs no second ffmpeg.)"""
    CHUNK = int(RATE * 0.2) * FRAME_BYTES                      # 0.2 s of sound at a time

    def __init__(self):
        import pygame                                           # ImportError = no sound, and the caller carries on without
        import socket
        self._pg, self._socket = pygame, socket
        self.volume, self.muted, self.paused = 1.0, False, False
        self.error = None
        self.running = False
        self.server = None
        self.conn = None
        self.playing_sound = False                              # True once a first chunk has been played

    def listen(self):
        """Start waiting for ffmpeg; returns the port it should send to."""
        self.stop()
        self.server = self._socket.socket()
        self.server.bind(("127.0.0.1", 0))
        self.server.listen(1)
        self.server.settimeout(1.0)
        self.running = True
        threading.Thread(target=self._run, daemon=True).start()
        return self.server.getsockname()[1]

    def _run(self):
        pg, server = self._pg, self.server
        conn = None
        for _ in range(40):                                     # ffmpeg connects once its first audio is ready
            if not self.running:
                return
            try:
                conn, _addr = server.accept()
                break
            except OSError:
                continue
        if conn is None:
            return
        self.conn = conn
        try:
            if not pg.mixer.get_init():
                pg.mixer.pre_init(RATE, -16, CHANNELS, 1024)
                pg.mixer.init()
            channel = pg.mixer.find_channel(True)
            while self.running:
                data = bytearray()
                while len(data) < self.CHUNK and self.running:
                    part = conn.recv(self.CHUNK - len(data))
                    if not part:
                        return
                    data += part
                if self.paused or not self.running:
                    continue                                    # paused: let the stream go by unheard
                sound = pg.mixer.Sound(buffer=bytes(data))
                sound.set_volume(0 if self.muted else self.volume)
                if not channel.get_busy():
                    channel.play(sound)
                else:
                    while channel.get_queue() is not None and self.running:
                        time.sleep(0.01)
                    channel.queue(sound)
                self.playing_sound = True
        except Exception as exc:
            self.error = f"no sound: {exc}"
        finally:
            try:
                conn.close()
            except OSError:
                pass

    def set_volume(self, volume, muted):
        self.volume, self.muted = volume, muted

    def stop(self):
        self.running = False
        for s in (self.conn, self.server):
            try:
                if s is not None:
                    s.close()
            except OSError:
                pass
        self.conn = self.server = None
        if self._pg is not None and self._pg.mixer.get_init():
            try:
                self._pg.mixer.stop()
            except Exception:
                pass


class LiveSource:
    """The picture of a live stream. A background thread runs ffmpeg and keeps the newest frames; the player asks for
    the one to show. It tries each way of opening the stream (see live.candidates) until frames arrive.

    Every frame comes out of ffmpeg already the size of the terminal (letterboxed), so nothing big is ever copied."""
    fps = 0
    duration = None
    count = 0
    CONNECT_SECONDS = 25
    LOG_PATH = None                                             # where the browser wants the details of a failure written

    def __init__(self, candidates, width, height, fps=15, want_audio=True):
        """`candidates(notify)` returns the ways to open the stream (see live.candidates); notify(text) sets the status."""
        if np is None:
            raise RuntimeError("live video needs numpy: pip install numpy opencv-python")
        self.ffmpeg = find_ffmpeg()
        if self.ffmpeg is None:
            raise RuntimeError("live video needs ffmpeg (put it on PATH, or pip install imageio-ffmpeg)")
        self.make_candidates = candidates
        self.w, self.h = max(int(width) // 2 * 2, 16), max(int(height) // 2 * 2, 16)
        self.size = (self.w, self.h)
        self.rate = fps
        self.status = "Connecting..."
        self.error = None
        self.connected = False
        self.ended = False
        self.frozen = False
        self.frames = []                                        # [(arrival time, number, picture)], oldest first
        self.number = 0
        self.last = None
        self.lock = threading.Lock()
        self.closed = threading.Event()
        self.procs = []
        self.audio = None
        if want_audio:
            try:
                self.audio = LiveAudio()
            except Exception:
                self.audio = None                               # no pygame: the stream is silent
        self.delay = 0.35 if self.audio else 0.0                # the picture waits a little so it lines up with the sound
        self.thread = threading.Thread(target=self._run, daemon=True)
        self.thread.start()

    def _say(self, text):
        if not self.connected:
            self.status = text

    # -- starting ffmpeg ---------------------------------------------------------------------------------------
    def _command(self, kind, value, audio_port, extra=()):
        W, H = self.w, self.h
        vf = f"fps={self.rate},scale={W}:{H}:force_original_aspect_ratio=decrease:flags=fast_bilinear,pad={W}:{H}:(ow-iw)/2:(oh-ih)/2"
        cmd = [self.ffmpeg, "-hide_banner", "-loglevel", "error"]
        if kind == "url":
            cmd += ["-nostdin"]
            text = str(value)
            if text.lower().startswith(("http://", "https://")):
                cmd += ["-user_agent", "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0 Safari/537.36"]
                if re.search(r"youtube|googlevideo|ytimg", text, re.I):
                    cmd += ["-headers", "Referer: https://www.youtube.com/\r\nOrigin: https://www.youtube.com\r\n"]
            cmd += list(extra) + ["-re", "-i", value]
        else:
            cmd += ["-re", "-i", "pipe:0"]
        cmd += ["-map", "0:v:0", "-vf", vf, "-pix_fmt", "rgb24", "-f", "rawvideo", "pipe:1"]
        if audio_port:
            cmd += ["-map", "0:a:0", "-ac", str(CHANNELS), "-ar", str(RATE), "-f", "s16le", f"tcp://127.0.0.1:{audio_port}"]
        return cmd

    @staticmethod
    def _collect(stream, sink, prefix):
        try:
            for raw in stream:
                text = raw.decode("utf-8", "replace").strip() if isinstance(raw, bytes) else str(raw).strip()
                if text:
                    sink.append(prefix + text)
        except Exception:
            pass

    def _spawn(self, kind, value, with_audio, extra, errors):
        port = self.audio.listen() if (with_audio and self.audio) else 0
        feeder = None
        stdin = subprocess.DEVNULL
        if kind == "pipe":
            feeder = subprocess.Popen(value, stdout=subprocess.PIPE, stderr=subprocess.PIPE, stdin=subprocess.DEVNULL)
            threading.Thread(target=self._collect, args=(feeder.stderr, errors, "yt-dlp: "), daemon=True).start()
            stdin = feeder.stdout
            self.procs.append(feeder)
        proc = subprocess.Popen(self._command(kind, value, port, extra), stdin=stdin, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, bufsize=self.w * self.h * 3 * 2)
        if feeder is not None:
            feeder.stdout.close()                               # ffmpeg owns that end now
        threading.Thread(target=self._collect, args=(proc.stderr, errors, "ffmpeg: "), daemon=True).start()
        self.procs.append(proc)
        return proc

    def _read_frames(self, proc):
        """Frames from ffmpeg until it stops. Returns how many arrived."""
        nbytes = self.w * self.h * 3
        buf = bytearray(nbytes)
        view = memoryview(buf)
        got_frames = 0
        while not self.closed.is_set():
            got = 0
            while got < nbytes:
                n = proc.stdout.readinto(view[got:])
                if not n:
                    return got_frames
                got += n
            picture = np.frombuffer(buf, np.uint8).reshape(self.h, self.w, 3).copy()
            with self.lock:
                self.number += 1
                self.frames.append((time.monotonic(), self.number, picture))
                del self.frames[:-120]
            got_frames += 1
            if not self.connected:
                self.connected, self.status = True, ""
        return got_frames

    # -- why it failed -----------------------------------------------------------------------------------------
    _SPECIFIC = (r"HTTP error \d+", r"Server returned [\w ]+", r"\b(403|404|410|429)\b", r"Forbidden|Not Found|Gone", r"Sign in to confirm[^.]*",
                 r"not a bot", r"is offline|not currently live|no longer live", r"Video unavailable|Private video|members[- ]only|age[- ]restricted",
                 r"Connection (refused|reset|timed out)|timed out|Name or service not known|getaddrinfo|resolve",
                 r"Protocol not found|Unrecognized option|Option [\w_]+ not found|Unknown encoder|Unsupported", r"ERROR:?.*", r"Invalid data found.*",
                 r"No such file.*|moov atom not found|does not contain any stream|matches no streams")

    @classmethod
    def cause(cls, lines):
        """The line that says what went wrong, out of everything one attempt printed."""
        cleaned = [re.sub(r"^(ffmpeg|yt-dlp): ", "", re.sub(r"\[[^\]]*@[^\]]*\]\s*", "", ln)).strip() for ln in lines]
        cleaned = [c for c in cleaned if c]
        for pattern in cls._SPECIFIC:
            for line in cleaned:
                m = re.search(pattern, line, re.I)
                if m:
                    return re.sub(r"^ERROR:\s*(\[[^\]]*\]\s*)?[\w-]*:?\s*", "", line)[:140] if pattern.startswith("ERROR") else line[:140]
        return (cleaned[0] if cleaned else "no picture arrived")[:140]

    def _write_log(self, attempts):
        path = LiveSource.LOG_PATH
        try:
            import tempfile
            from pathlib import Path
            path = Path(path) if path else Path(tempfile.gettempdir()) / "tuibrowser-live.log"
            lines = [f"--- {time.strftime('%Y-%m-%d %H:%M:%S')} ---"]
            for label, kind, value, lines_in, timed_out in attempts:
                lines.append(f"[{label}] {kind}: {str(value if kind == 'url' else ' '.join(map(str, value)))[:300]}")
                lines += ["    " + ln for ln in lines_in[:25]] or ["    (no output)"]
                if timed_out:
                    lines.append(f"    (no picture within {self.CONNECT_SECONDS}s: stopped)")
            with open(path, "a", encoding="utf-8") as fh:
                fh.write("\n".join(lines) + "\n\n")
            return str(path)
        except Exception:
            return None

    def _failure_text(self, attempts):
        import live
        parts, seen = [], {}
        for label, kind, value, lines_in, timed_out in attempts:
            seen[label] = f"no picture within {self.CONNECT_SECONDS}s" if timed_out and not lines_in else self.cause(lines_in)
        why = getattr(live.candidates, "why", "")
        if why and not any(why[:40] in v for v in seen.values()):
            seen["yt-dlp"] = why[:140]
        for label, cause in seen.items():
            parts.append(f"{label}: {cause}")
        text = "could not open the stream - " + "; ".join(parts)
        hint = live.hint_for(text)
        if hint:
            text += ". " + hint
        path = self._write_log(attempts)
        return text[:420] + (f" (details: {path})" if path else "")

    # -- the connecting thread ---------------------------------------------------------------------------------
    def _run(self):
        attempts = []                                           # (label, kind, value, output lines, timed out)
        try:
            for item in self.make_candidates(self._say):
                kind, value = item[0], item[1]
                label = item[2] if len(item) > 2 else kind
                flavours = [((), label)]
                if kind == "url" and re.search(r"m3u8|hls", str(value), re.I):
                    flavours.append((("-allowed_extensions", "ALL"), label + ", lenient"))   # segments with unusual file names
                for extra, name in flavours:
                    for with_audio in ((True, False) if self.audio else (False,)):
                        if self.closed.is_set():
                            return
                        self.status = f"Opening the stream ({label})..."
                        errors, state = [], {"timed_out": False}
                        proc = self._spawn(kind, value, with_audio, extra, errors)

                        def stop_if_silent(p=proc, st=state):
                            if not self.connected and p.poll() is None:
                                st["timed_out"] = True
                                p.kill()
                        watchdog = threading.Timer(self.CONNECT_SECONDS, stop_if_silent)
                        watchdog.daemon = True
                        watchdog.start()
                        try:
                            got = self._read_frames(proc)
                        finally:
                            watchdog.cancel()
                        if self.closed.is_set():
                            return
                        if got:                                 # it played, and now the stream is over
                            self.ended = True
                            self.status = "The stream ended."
                            return
                        proc.wait()
                        time.sleep(0.05)                        # let the error readers finish
                        attempts.append((name, kind, value, list(errors), state["timed_out"]))
                        if with_audio and any("matches no streams" in e or "does not contain any stream" in e for e in errors):
                            continue                            # no sound track: try again without
                        break
            self.error = self._failure_text(attempts)
        except Exception as exc:
            self.error = f"live stream failed: {type(exc).__name__}: {exc}"
        finally:
            self.ended = self.ended or self.error is not None

    # -- the player's side -------------------------------------------------------------------------------------
    def frame_for_time(self, t):
        """(number, picture) of the newest frame that is old enough to match the sound."""
        if self.frozen:
            return (self.number, self.last) if self.last is not None else (0, None)
        due = time.monotonic() - self.delay
        with self.lock:
            while len(self.frames) > 1 and self.frames[1][0] <= due:
                self.frames.pop(0)
            if self.frames and self.frames[0][0] <= due:
                self.last = self.frames[0][2]
                return self.frames[0][1], self.last
        return (self.number, self.last) if self.last is not None else (0, None)

    def close(self):
        self.closed.set()
        if self.audio:
            self.audio.stop()
        for p in self.procs:
            try:
                p.kill()
            except Exception:
                pass


class LivePlayer(Player):
    """A Player for a stream: nothing to seek, no end, no length. Space pauses (the picture freezes, the sound
    is skipped, and playing again jumps back to 'now'). [ and ] line the sound up with the picture."""

    def __init__(self, source, title="", label="LIVE", ascii_ui=False, mode="normal", half=True):
        self.path, self.title = "", title or "live stream"
        self.kind, self.label = "live", label
        self.mode, self.half, self.loop = mode if mode in MODES else "normal", half, False
        self.ascii = ascii_ui or os.environ.get("TUIBROWSER_ASCII", "") not in ("", "0")
        self.src, self.audio = source, source.audio
        self.msg, self.msg_until = "", 0.0
        self.done = self.ended = False
        self.volume, self.muted = 0.8, False
        if self.audio:
            self.audio.set_volume(self.volume, self.muted)
        self.playing = True
        self.started = time.monotonic()
        self.pos, self.t_ref = 0.0, self.started
        self.frame, self.idx = None, -1
        self.bar, self.hit = (0, 0), {}
        self._sig = None
        self.duration = None
        self.fps = 15
        if self.audio is None:
            self.say("silent: pip install pygame for sound", 6)

    # -- the clock is just the wall clock ------------------------------------------------------------------------
    def position(self):
        return time.monotonic() - self.started

    def length(self):
        return None

    def seek(self, t):
        self.say("can't seek in a live stream", 2)

    def toggle(self):
        self.playing = not self.playing
        self.src.frozen = not self.playing
        if self.audio:
            self.audio.paused = not self.playing
        self.say("paused" if not self.playing else "back to live", 1.5)
        self._sig = None

    def next_wake(self):
        return 0.1 if not (self.playing and self.src.connected) else max(0.5 / self.src.rate, 0.01)

    def close(self):
        self.src.close()

    def key(self, k):
        if k in ("[", "]") and self.audio:
            self.src.delay = min(max(self.src.delay + (0.05 if k == "]" else -0.05), 0.0), 3.0)
            self.say(f"picture waits {self.src.delay:.2f}s for the sound", 2)
            return True
        return super().key(k)

    def set_volume(self, v):
        self.volume = min(max(v, 0.0), 1.0)
        if self.audio:
            self.audio.set_volume(self.volume, self.muted)
        self.say("muted" if self.muted else f"volume {int(self.volume * 100)}%", 1.5)

    # -- drawing -------------------------------------------------------------------------------------------------
    def render(self, cols, rows):
        src = self.src
        if src.error and not src.connected:
            raise RuntimeError(src.error)
        if self.audio and self.audio.error and not self.msg:
            self.say(self.audio.error, 6)
        idx, frame = src.frame_for_time(0)
        fresh = idx != self.idx or (self.frame is None and frame is not None)
        if fresh:
            self.idx, self.frame = idx, frame
        msg = self.msg if time.monotonic() < self.msg_until else ""
        if src.ended and src.connected and not msg:
            msg = src.status
        sig = (self.idx, int(self.position()), self.playing, self.volume, self.muted, self.mode, self.half,
               msg, cols, rows, src.status, src.ended)
        if sig == self._sig:
            return None
        self._sig = sig
        body_rows = max(rows - 1, 1)
        if self.frame is None:
            body = self.waiting_screen(cols, body_rows, src.status)
        else:
            body = frame_rows(self.frame, cols, body_rows, self.mode, self.half)
        return body + [self.bar_line(cols, self.position(), msg, rows - 1)]

    def waiting_screen(self, cols, rows, status):
        blank = "\x1b[0m" + " " * cols
        out = [blank] * rows
        lines = [(self.title[:cols], "\x1b[1m"), (status or "Connecting...", "\x1b[2m"), ("q closes", "\x1b[2m")]
        top = max((rows - len(lines)) // 2, 0)
        for i, (text, style) in enumerate(lines):
            if top + i < rows:
                pad = max((cols - len(text)) // 2, 0)
                out[top + i] = "\x1b[0m" + " " * pad + style + text + "\x1b[0m" + " " * max(cols - pad - len(text), 0)
        return out

    def bar_line(self, cols, pos, msg, row):
        g = ({"play": ">", "pause": "|", "vol": "vol", "close": "x", "dot": "*"} if self.ascii else
             {"play": "▶", "pause": "‖", "vol": "♪", "close": "✕", "dot": "●"})
        icon = g["play"] if not self.playing else g["pause"]
        left = f" {icon} "
        live = f"\x1b[1;31m{g['dot']} {self.label}\x1b[22;39m" if self.src.connected and not self.src.ended else self.label
        live_len = len(g["dot"]) + 1 + len(self.label) if self.src.connected and not self.src.ended else len(self.label)
        watched = f"  watching for {clock(pos)}"
        vol = "muted" if self.muted else f"{int(self.volume * 100)}%"
        right = f" {g['vol']} {vol}  {self.mode[:4]}  [{g['close']}] "
        if msg:
            right = f" {msg} " + right
        if len(left) + live_len + len(watched) + len(right) > cols:
            watched = ""
        if len(left) + live_len + len(watched) + len(right) > cols:
            right = f" [{g['close']}] "
        gap = max(cols - len(left) - live_len - len(watched) - len(right), 0)
        x_tail = len(left) + live_len + len(watched) + gap
        self.hit = {"row": row, "play": (0, len(left)), "close": (x_tail + right.rindex("["), x_tail + len(right))}
        self.bar = (0, 0)
        if "mode" in right and self.mode[:4] in right:
            self.hit["mode"] = (x_tail + right.index(self.mode[:4]), x_tail + right.index(self.mode[:4]) + 4)
        base = "\x1b[0m\x1b[48;5;236m\x1b[38;5;252m"
        return base + left + live + base + watched + " " * gap + right + "\x1b[0m"


# ------------------------------------------------------------------------------------------------ stand-alone
def play(path, **options):
    """Play a file full screen until it ends or is closed (the video.py command line)."""
    import tui
    player = Player(path, **options)
    term = tui.Terminal()
    screen = tui.Screen(term)
    term.start()
    try:
        while True:
            cols, rows = term.size()
            frame = player.render(cols, rows)
            if frame is not None:
                screen.paint(frame)
            keep = True
            for ev in term.events(player.next_wake()):
                if ev[0] == "resize":
                    screen.invalidate()
                    player._sig = None
                elif not player.handle(ev):
                    keep = False
            if not keep:
                break
    finally:
        player.close()
        term.stop()


if __name__ == "__main__":
    args = sys.argv[1:]
    if not args or args[0] in ("-h", "--help"):
        print(__doc__)
        sys.exit(0)
    opts = {"mode": "normal", "half": True, "loop": False, "ascii_ui": False}
    path = None
    i = 0
    while i < len(args):
        a = args[i]
        if a == "--mode" and i + 1 < len(args):
            opts["mode"] = args[i + 1]
            i += 1
        elif a == "--spaces":
            opts["half"] = False
        elif a == "--loop":
            opts["loop"] = True
        elif a == "--ascii":
            opts["ascii_ui"] = True
        else:
            path = a
        i += 1
    try:
        play(path, **opts)
    except RuntimeError as exc:
        print(exc)
        sys.exit(1)
