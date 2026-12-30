#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
tmp="$(mktemp -d .wall.XXXXXXXXXX)"
export TMPDIR="$PWD/$tmp"
trap 'rm -rf "$tmp"' EXIT
"${CXX:-c++}" -std=c++17 -O3 verify.cpp -o "$tmp/verify"
python3 -B geometry.py
python3 -B proof.py "$tmp/verify"
