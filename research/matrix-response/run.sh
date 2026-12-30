#!/usr/bin/env bash
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
tmp=$(mktemp -d 2>/dev/null || mktemp -d "$PWD/.matrix-response.XXXXXXXXXX")
export TMPDIR="$tmp"
trap 'rm -rf "$tmp"' EXIT
base=research/matched-cutoffs
export PYTHONPATH="$base:$base/four:research/lower-response"
export STAR_LIB="$tmp/matrix.so"
g++ -O3 -std=c++17 -ftrapv -D_GLIBCXX_ASSERTIONS -shared -fPIC "$base/four/contact_star.cpp" -o "$STAR_LIB"
python3 -B research/matrix-response/square.py
python3 -B research/matrix-response/triple.py
