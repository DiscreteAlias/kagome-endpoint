#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONPATH="$(cd .. && pwd)" OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
export STAR_LIB="$tmp/star.so"
flags=(-O3 -std=c++17 -ftrapv -D_GLIBCXX_ASSERTIONS -Wall -Wextra)
g++ "${flags[@]}" -fPIC -shared contact_star.cpp -o "$STAR_LIB"
python3 -B fragment.py
python3 -B two_price.py
python3 -B direct.py
python3 -B contact_star.py
python3 -B sepupper.py
g++ "${flags[@]}" contact4.cpp -o "$tmp/trial"
"$tmp/trial"
echo 'PASS matched total-mark comparison at four'
