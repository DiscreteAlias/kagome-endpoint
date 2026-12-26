#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
exec python3 -B tools/kernel.py "${1:-triangle}" --stage rows
