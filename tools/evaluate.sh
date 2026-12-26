#!/usr/bin/env bash
set -euo pipefail
ulimit -s 262144 2>/dev/null || true
cd "$(dirname "$0")/.."
if (( $# == 0 )); then set -- all; fi
exec python3 -B tools/kernel.py "$@"
