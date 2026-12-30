#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
old=../expanded-packet
python3 -B check.py
case "${1:-full}" in
    quick) exit 0 ;;
    full) ;;
    *) echo "Choose full or quick" >&2; exit 2 ;;
esac
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
flags=(-std=c++17 -O3 -D_GLIBCXX_ASSERTIONS -ftrapv)
for p in group scatter; do
    sed 's/q==1&&/q==0\&\&/g' "$old/$p.cpp" > "$tmp/$p.cpp"
    grep -q 'q==0&&' "$tmp/$p.cpp"
done
sed '/^int main()/,$d' "$tmp/scatter.cpp" > "$tmp/core.h"
sed -n '/^template<class F>/,/^void apply()/p' ../dressed-packets/dress.cpp |
    sed '/^void apply()/d' > "$tmp/generate.h"
g++ "${flags[@]}" -I"$tmp" construct.cpp -o "$tmp/select"
"$tmp/select" > "$tmp/rows"
echo "121c897bf013bbb8b6016be0d4f61f559628e6f12629c1cac5332da3c692ad91  $tmp/rows" | sha256sum --strict -c -
for p in group scatter; do
    g++ "${flags[@]}" "$tmp/$p.cpp" -o "$tmp/$p"
    "$tmp/$p" < "$tmp/rows" > "$tmp/$p.log"
    cmp result "$tmp/$p.log"
    echo "PASS neutral $p"
done
