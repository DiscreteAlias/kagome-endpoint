#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
tmp="$(mktemp -d .full.XXXXXXXXXX)"
export TMPDIR="$PWD/$tmp"
trap 'rm -rf "$tmp"' EXIT
"${CXX:-c++}" -std=c++17 -O3 ../coupled-walls/verify.cpp -o "$tmp/verify"
python3 -B ../coupled-walls/geometry.py
python3 -B three.py
python3 -B full.py "$tmp/verify"
