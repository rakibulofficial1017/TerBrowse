#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"

python3 -m PyInstaller --clean --noconfirm --onefile --console --strip \
    --exclude-module cv2 \
    --exclude-module numpy \
    --exclude-module pygame \
    --exclude-module imageio_ffmpeg \
    --name tuibrowser \
    --distpath dist \
    --workpath build/linux/work \
    --specpath build/linux \
    main.py

echo "Built dist/tuibrowser"
