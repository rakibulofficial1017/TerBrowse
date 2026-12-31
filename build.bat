@echo off
setlocal
cd /d "%~dp0"

python -m PyInstaller --clean --noconfirm --onefile --console --name tuibrowser --collect-all PIL --distpath dist --workpath build\work --specpath build main.py
if errorlevel 1 exit /b %errorlevel%

echo Built dist\tuibrowser.exe
