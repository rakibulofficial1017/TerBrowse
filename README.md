# TUI Browser

A web browser for an interactive terminal. It renders HTML and CSS as terminal text, supports links and forms, runs a subset of JavaScript, and can display images and play supported media.

## Requirements

- Python 3.10 or newer
- An interactive terminal

Install the Python dependencies:

```powershell
python -m pip install -r requirements.txt
```

## Run from source

```powershell
python main.py
python main.py https://example.com
python main.py .\index.html
```

The browser requires an interactive terminal. On Windows, use Windows Terminal or another terminal with virtual-terminal input support.

## Build a Windows executable

Install the build dependencies and run the build script:

```powershell
python -m pip install -r requirements-build.txt
.\build.bat
```

The one-file executable is created at `dist\tuibrowser.exe`. Run it from a terminal:

```powershell
.\dist\tuibrowser.exe https://example.com
```

Build on Windows to produce a Windows executable. The build directory and executable output are generated locally.

## Build a Linux executable

Install the build dependencies and run the build script on Linux (or in WSL):

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements-build.txt
bash build.sh
```

The one-file executable is created at `dist/tuibrowser`. Build on Linux to produce a Linux executable. Both build scripts avoid collecting unused Pillow plugins and optional media packages (OpenCV, NumPy, pygame, and imageio-ffmpeg); provide `ffmpeg` separately on `PATH` if needed. The Linux build also strips debug symbols. If UPX is installed and available on `PATH`, PyInstaller uses it to further compress bundled binaries.

## Keyboard shortcuts

- `Ctrl+L` or `F6`: focus the address bar
- `Tab` / `Shift+Tab`: move through page controls
- `Enter` or `Space`: activate the focused control
- `Ctrl+F`: find text on the page; `F3` / `Shift+F3` move between matches
- `Alt+Left` / `Alt+Right`: back / forward
- `F5` or `Ctrl+R`: reload
- `Ctrl+Q`: quit
- `F12`: JavaScript console

Open `about:help` in the browser for the full keyboard and mouse reference.

## Optional media support

Video downloads and many streaming sites need `yt-dlp`. Live playback and audio decoding need `ffmpeg`; see `python main.py --doctor` for a diagnostic report and setup hints. Install `yt-dlp` separately. For source runs, `ffmpeg` can be installed on `PATH` or supplied by the optional `imageio-ffmpeg` package. Compact executables exclude `imageio-ffmpeg`; install `ffmpeg` separately and put it on `PATH`.
