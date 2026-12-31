@echo off
setlocal
cd /d "%~dp0"

python -m PyInstaller --clean --noconfirm --onefile --console --name tuibrowser --exclude-module cv2 --exclude-module numpy --exclude-module pygame --exclude-module imageio_ffmpeg --distpath dist --workpath build\windows\work --specpath build\windows main.py
if errorlevel 1 exit /b %errorlevel%

echo Built dist\tuibrowser.exe
