#!/bin/bash
# One-pin replay: Lean v4.36.0 + Mathlib v4.36.0.
set -euo pipefail
cd "$(dirname "$0")"
lake env lean -DwarningAsError=true lean/PairedHall.lean
python3 -O check.py
python3 -O check_cube.py
echo "ALL REPLAY PASS"
