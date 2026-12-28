#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
echo 'a4b5b4bd9afd863f96c563cd35d06e869f9ad8244af340161eec27264793a461  ../../data/mobile.txt.gz
a6dd23b277b50bdf60a469252fc2de18897c31373ab7961910ac888545a07cf4  ../../data/triangle.txt.gz' | sha256sum --check
for exe in packet regroup periodic; do
  g++ -std=c++17 -D_GLIBCXX_ASSERTIONS -O3 -ftrapv "$exe.cpp" -o "$dir/$exe"
done
for name in triangle mobile; do
  c=294
  if [[ $name == mobile ]]; then c=611; fi
  gzip -dc "../../data/$name.txt.gz" > "$dir/rows"
  "$dir/packet" "$dir/correction" < "$dir/rows" > "$dir/plane"
  cmp "$name.table" "$dir/plane"
  "$dir/regroup" "$dir/rows" "$dir/correction" "$c" > "$dir/other" 2> "$dir/side"
  cmp "$dir/plane" "$dir/other"
  "$dir/periodic" "$dir/rows" "$dir/correction" "$c" 9 12 15 18 > "$dir/torus"
  cmp "$name.periodic" "$dir/torus"
  python3 check.py "$name"
done
