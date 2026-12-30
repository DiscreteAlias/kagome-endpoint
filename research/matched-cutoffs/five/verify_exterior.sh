#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1
export PYTHONPATH="$(cd .. && pwd):$(cd ../four && pwd)"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
export STAR_LIB="$tmp/star.so"
g++ -O3 -std=c++17 -ftrapv -D_GLIBCXX_ASSERTIONS -Wall -Wextra -fPIC -shared ../four/contact_star.cpp -o "$STAR_LIB"
python3 -B ../four/direct.py
python3 -B frag5.py
python3 -B sep5.py
