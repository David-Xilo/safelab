#!/bin/sh
set -eu
root="$(dirname "$0")"
python3 "$root/scripts/check-ffi.py" --root "$root"
cd "$root/lean"
lake build
python3 ../scripts/check-c.py .
lake test
