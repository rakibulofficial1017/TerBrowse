"""Terminal plumbing for the browser, standard library only: raw keyboard + SGR mouse input, a diffing
screen painter, and a small text editor used by the address bar and the form fields.

Input events are plain tuples:
    ("key", "a" | "enter" | "tab" | "shift+tab" | "ctrl+l" | "alt+left" | "pgdn" | "f5" ...)
    ("mouse", "press" | "release" | "drag" | "move" | "wheel", x, y, "left" | "middle" | "right" | "up" | "down", mods)
    ("paste", text)
    ("resize",)
Mouse coordinates are 0-based cells.
"""
import codecs
import os
import queue
import re
import shutil
import sys
import threading
import time
import unicodedata

ESC = "\x1b"


# ------------------------------------------------------------------------------------------------- widths
def cell_width(ch):
    if unicodedata.combining(ch):
        return 0
    return 2 if unicodedata.east_asian_width(ch) in ("W", "F") else 1


def text_width(s):
    return sum(cell_width(c) for c in s)


def clip_text(s, width):
    """`s` cut to at most `width` cells."""
    out, w = [], 0
    for c in s:
        cw = cell_width(c)
        if w + cw > width:
            break
        out.append(c)
        w += cw
    return "".join(out)


def pad_text(s, width):
    s = clip_text(s, width)
    return s + " " * (width - text_width(s))


# ------------------------------------------------------------------------------------------------ input parsing
_CSI = re.compile(rb"\x1b\[([0-9;:<=>?]*)([ -/]*)([@-~])")
_TILDE = {1: "home", 2: "insert", 3: "delete", 4: "end", 5: "pgup", 6: "pgdn", 7: "home", 8: "end",
          11: "f1", 12: "f2", 13: "f3", 14: "f4", 15: "f5", 17: "f6", 18: "f7", 19: "f8", 20: "f9",
          21: "f10", 23: "f11", 24: "f12"}
_LETTER = {"A": "up", "B": "down", "C": "right", "D": "left", "H": "home", "F": "end",
           "P": "f1", "Q": "f2", "R": "f3", "S": "f4"}


def _mods(code):
    m = max(code - 1, 0)
    return ("ctrl+" if m & 4 else "") + ("alt+" if m & 2 else "") + ("shift+" if m & 1 else "")


class InputParser:
    """Bytes from the terminal -> events. Feed whatever arrives; call flush() when input goes quiet
    (that is how a lone Escape key is told apart from the start of an escape sequence)."""

    def __init__(self):
        self.buf = b""
        self.decoder = codecs.getincrementaldecoder("utf-8")("replace")
        self.pasting = False

    def feed(self, data):
        self.buf += data
        out = []
        while self.buf:
            if self.pasting:
                i = self.buf.find(b"\x1b[201~")
                if i < 0:
                    break
                out.append(("paste", self.buf[:i].decode("utf-8", "replace").replace("\r\n", "\n").replace("\r", "\n")))
                self.buf = self.buf[i + 6:]
                self.pasting = False
                continue
            n = self._one(out)
            if n == 0:
                break
            self.buf = self.buf[n:]
        return out

    def flush(self):
        """Input has been quiet: a pending bare ESC really was the Escape key."""
        out = []
        if self.buf == b"\x1b":
            out.append(("key", "esc"))
            self.buf = b""
        elif self.buf.startswith(b"\x1b") and len(self.buf) < 40 and not self.pasting:
            self.buf = b""                      # an unfinished sequence: drop it
        return out

    def _utf8_len(self, b):
        return 1 if b < 0x80 else 2 if b >= 0xC0 and b < 0xE0 else 3 if b < 0xF0 and b >= 0xE0 else 4 if b >= 0xF0 else 1

    def _char_key(self, ch):
        o = ord(ch)
        if ch in "\r\n":
            return "enter"
        if ch == "\t":
            return "tab"
        if o in (0x7F, 0x08):
            return "backspace"
        if o == 0:
            return "ctrl+space"
        if 1 <= o <= 26:
            return "ctrl+" + chr(96 + o)
        if 27 <= o <= 31:
            return "ctrl+" + "[\\]^_"[o - 27]
        return ch

    def _one(self, out):
        buf = self.buf
        b = buf[0]
        if b != 0x1B:
            n = self._utf8_len(b)
            if len(buf) < n:
                return 0
            out.append(("key", self._char_key(buf[:n].decode("utf-8", "replace"))))
            return n
        if len(buf) == 1:
            return 0
        if buf[1:2] == b"[":
            m = _CSI.match(buf)
            if not m:
                return 0 if len(buf) < 32 else 1
            self._csi(m.group(1).decode(), m.group(3).decode(), out)
            return m.end()
        if buf[1:2] == b"O":
            if len(buf) < 3:
                return 0
            k = _LETTER.get(chr(buf[2]))
            if k:
                out.append(("key", k))
            return 3
        if buf[1] == 0x1B:
            out.append(("key", "esc"))
            return 1
        n = self._utf8_len(buf[1])
        if len(buf) < 1 + n:
            return 0
        key = self._char_key(buf[1:1 + n].decode("utf-8", "replace"))
        out.append(("key", "alt+" + key))
        return 1 + n

    def _csi(self, params, final, out):
        if params.startswith("<") and final in "Mm":                       # SGR mouse
            try:
                b, x, y = (int(p) for p in params[1:].split(";"))
            except ValueError:
                return
            mods = ("shift " if b & 4 else "") + ("alt " if b & 8 else "") + ("ctrl " if b & 16 else "")
            if b & 64:
                out.append(("mouse", "wheel", x - 1, y - 1, "up" if b & 1 == 0 else "down", mods))
                return
            button = ("left", "middle", "right", "none")[b & 3]
            action = "release" if final == "m" else ("move" if b & 32 and button == "none" else "drag" if b & 32 else "press")
            out.append(("mouse", action, x - 1, y - 1, button, mods))
            return
        nums = [int(p) if p.isdigit() else 0 for p in params.replace(":", ";").split(";") if p != "" or True]
        mod = _mods(nums[1]) if len(nums) > 1 else ""
        if final == "~":
            code = nums[0] if nums else 0
            if code == 200:
                self.pasting = True
            elif code in _TILDE:
                out.append(("key", mod + _TILDE[code]))
        elif final == "Z":
            out.append(("key", "shift+tab"))
        elif final in _LETTER:
            out.append(("key", mod + _LETTER[final]))
        elif final == "u" and nums:                                           # CSI-u (kitty / modifyOtherKeys)
            code, m = nums[0], (_mods(nums[1]) if len(nums) > 1 else "")
            names = {13: "enter", 9: "tab", 27: "esc", 127: "backspace", 32: " "}
            out.append(("key", m + names.get(code, chr(code) if code > 31 else "")))


# ------------------------------------------------------------------------------------------------ terminal
class Terminal:
    """Raw keyboard + mouse terminal on an alternate screen. Everything the browser needs from the OS."""

    def __init__(self):
        self.parser = InputParser()
        self.pending = queue.Queue()
        self.running = False
        self.size_seen = None
        self._saved = None
        self._frame_started = False

    # -- lifecycle ---------------------------------------------------------------------------------------
    def start(self):
        self.running = True
        if os.name == "nt":
            self._start_windows()
        else:
            import termios
            import tty
            self._fd = sys.stdin.fileno()
            self._saved = termios.tcgetattr(self._fd)
            tty.setraw(self._fd)
        # Libraries (OpenCV / ffmpeg ...) like to print warnings to stderr: while the screen is ours that would garble it
        try:
            self._stderr = os.dup(2)
            os.dup2(os.open(os.devnull, os.O_WRONLY), 2)
        except OSError:
            self._stderr = None
        # alt screen, hide cursor, mouse (any-motion + SGR), bracketed paste
        self.write(f"{ESC}[?1049h{ESC}[?25l{ESC}[?1003h{ESC}[?1006h{ESC}[?2004h{ESC}[2J")
        threading.Thread(target=self._reader, daemon=True).start()
        self.size_seen = self.size()

    def stop(self):
        if not self.running:
            return
        self.running = False
        if getattr(self, "_stderr", None) is not None:
            try:
                os.dup2(self._stderr, 2)
                os.close(self._stderr)
            except OSError:
                pass
            self._stderr = None
        self.write(f"{ESC}[?2004l{ESC}[?1003l{ESC}[?1006l{ESC}[0m{ESC}[?25h{ESC}[?1049l")
        if os.name == "nt":
            self._stop_windows()
        elif self._saved is not None:
            import termios
            termios.tcsetattr(self._fd, termios.TCSADRAIN, self._saved)

    def _reader(self):
        fd = sys.stdin.fileno()
        if os.name == "nt":
            while self.running:
                try:
                    data = os.read(fd, 4096)
                except OSError:
                    break
                if not data:
                    break
                self.pending.put(data)
            return
        import select
        while self.running:
            try:
                ready, _, _ = select.select([fd], [], [], 0.1)
                if ready:
                    data = os.read(fd, 65536)
                    if not data:
                        self.pending.put(None)
                        break
                    self.pending.put(data)
            except (OSError, ValueError):
                break

    # -- windows (best effort: needs Windows Terminal / a recent conhost with VT input) -----------------------
    def _start_windows(self):
        import ctypes
        k = ctypes.windll.kernel32
        self._k = k
        self._hin, self._hout = k.GetStdHandle(-10), k.GetStdHandle(-11)
        mode_in, mode_out = ctypes.c_uint(), ctypes.c_uint()
        k.GetConsoleMode(self._hin, ctypes.byref(mode_in))
        k.GetConsoleMode(self._hout, ctypes.byref(mode_out))
        self._saved = (mode_in.value, mode_out.value, k.GetConsoleCP(), k.GetConsoleOutputCP())
        k.SetConsoleCP(65001)                                                                # UTF-8 in and out: without
        k.SetConsoleOutputCP(65001)                                                          # this every symbol is mojibake
        k.SetConsoleMode(self._hin, (mode_in.value & ~(0x1 | 0x2 | 0x4)) | 0x200 | 0x80)   # raw + VT input
        k.SetConsoleMode(self._hout, mode_out.value | 0x4)                                   # VT output

    def _stop_windows(self):
        if self._saved:
            self._k.SetConsoleMode(self._hin, self._saved[0])
            self._k.SetConsoleMode(self._hout, self._saved[1])
            self._k.SetConsoleCP(self._saved[2])
            self._k.SetConsoleOutputCP(self._saved[3])

    # -- io -------------------------------------------------------------------------------------------------------
    def size(self):
        s = shutil.get_terminal_size(fallback=(80, 24))
        return s.columns, s.lines

    def write(self, text):
        if os.name == "nt":
            try:
                sys.stdout.write(text)
                sys.stdout.flush()
            except (OSError, ValueError):
                pass
            return
        data = text.encode("utf-8", "replace")
        fd = sys.stdout.fileno()
        try:
            sys.stdout.flush()
            while data:
                n = os.write(fd, data)
                data = data[n:]
        except OSError:
            pass

    def events(self, timeout):
        """Wait up to `timeout` seconds for input; returns a (possibly empty) list of events."""
        out = []
        size = self.size()
        if size != self.size_seen:
            self.size_seen = size
            out.append(("resize",))
        try:
            data = self.pending.get(timeout=max(timeout, 0))
        except queue.Empty:
            return out + self.parser.flush()
        if data is None:
            return out + [("key", "ctrl+c")]
        out += self.parser.feed(data)
        while True:                                                          # take everything that is waiting
            try:
                data = self.pending.get_nowait()
            except queue.Empty:
                break
            if data is None:
                out.append(("key", "ctrl+c"))
                break
            out += self.parser.feed(data)
        if self.parser.buf == b"\x1b":                                       # lone ESC: wait a moment for the rest
            try:
                data = self.pending.get(timeout=0.04)
                out += self.parser.feed(data) if data else []
            except queue.Empty:
                out += self.parser.flush()
        return out


# ------------------------------------------------------------------------------------------------ screen painter
class Screen:
    """Paints rows of ANSI text, rewriting only the rows that changed since the last paint."""

    def __init__(self, term):
        self.term = term
        self.prev = []

    def invalidate(self):
        self.prev = []

    def paint(self, rows, cursor=None):
        parts = ["\x1b[?2026h\x1b[?7l"]                                      # synchronized output (ignored if unsupported); no line wrapping
        for i, row in enumerate(rows):
            if i >= len(self.prev) or self.prev[i] != row:
                parts.append(f"\x1b[{i + 1};1H{row}\x1b[0m")
        self.prev = list(rows)
        if cursor is not None:
            parts.append(f"\x1b[{cursor[1] + 1};{cursor[0] + 1}H\x1b[?25h")
        else:
            parts.append("\x1b[?25l")
        parts.append("\x1b[?7h\x1b[?2026l")
        self.term.write("".join(parts))


# ------------------------------------------------------------------------------------------------ text editing
class LineEdit:
    """A text buffer with a caret. Handles the usual editing keys; `multiline` adds Enter / Up / Down."""

    def __init__(self, text="", multiline=False):
        self.text = text
        self.pos = len(text)
        self.multiline = multiline
        self.selected = False                     # everything selected: the next edit replaces it all

    def set(self, text):
        self.text, self.pos, self.selected = text, len(text), False

    def insert(self, s):
        if self.selected:
            self.text, self.pos, self.selected = "", 0, False
        self.text = self.text[:self.pos] + s + self.text[self.pos:]
        self.pos += len(s)

    def _line_bounds(self):
        start = self.text.rfind("\n", 0, self.pos) + 1
        end = self.text.find("\n", self.pos)
        return start, len(self.text) if end < 0 else end

    def _word_left(self):
        i = self.pos
        while i > 0 and self.text[i - 1].isspace():
            i -= 1
        while i > 0 and not self.text[i - 1].isspace():
            i -= 1
        return i

    def key(self, k):
        """Apply a key. Returns True if the text changed, False if only the caret moved, None if unhandled."""
        t = self.text
        if len(k) == 1 and k >= " ":
            self.insert(k)
            return True
        if k == "backspace":
            if self.selected:
                self.set("")
                return True
            if self.pos:
                self.text, self.pos = t[:self.pos - 1] + t[self.pos:], self.pos - 1
                return True
            return False
        if k == "delete":
            if self.selected:
                self.set("")
                return True
            if self.pos < len(t):
                self.text = t[:self.pos] + t[self.pos + 1:]
                return True
            return False
        if k == "ctrl+w" or k == "alt+backspace":
            if self.selected:
                self.set("")
                return True
            i = self._word_left()
            self.text, self.pos = t[:i] + t[self.pos:], i
            return i != self.pos or True
        if k == "ctrl+u":
            s, _ = self._line_bounds() if self.multiline else (0, 0)
            self.text, self.pos, self.selected = t[:s] + t[self.pos:], s, False
            return True
        if k == "ctrl+k":
            _, e = self._line_bounds() if self.multiline else (0, len(t))
            self.text = t[:self.pos] + t[e:]
            return True
        if k == "enter" and self.multiline:
            self.insert("\n")
            return True
        self.selected = False
        if k == "left":
            self.pos = max(self.pos - 1, 0)
        elif k == "right":
            self.pos = min(self.pos + 1, len(t))
        elif k in ("ctrl+left", "alt+left", "alt+b"):
            self.pos = self._word_left()
        elif k in ("ctrl+right", "alt+right", "alt+f"):
            i = self.pos
            while i < len(t) and not t[i].isspace():
                i += 1
            while i < len(t) and t[i].isspace():
                i += 1
            self.pos = i
        elif k in ("home", "ctrl+a"):
            self.pos = self._line_bounds()[0] if self.multiline else 0
        elif k in ("end", "ctrl+e"):
            self.pos = self._line_bounds()[1] if self.multiline else len(t)
        elif k in ("up", "down") and self.multiline:
            s, e = self._line_bounds()
            col = self.pos - s
            if k == "up":
                if s == 0:
                    return None
                ps = t.rfind("\n", 0, s - 1) + 1
                self.pos = min(ps + col, s - 1)
            else:
                if e >= len(t):
                    return None
                ne = t.find("\n", e + 1)
                ne = len(t) if ne < 0 else ne
                self.pos = min(e + 1 + col, ne)
        else:
            return None
        return False
