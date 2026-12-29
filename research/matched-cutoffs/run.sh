#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
for source in two contact; do
    g++ -std=c++17 -O3 -ftrapv -D_GLIBCXX_ASSERTIONS -Wall -Wextra "$source.cpp" -o "$tmp/$source"
    "$tmp/$source"
done
python3 -B continuum.py
echo 'PASS matched total-mark comparisons at two and three'
