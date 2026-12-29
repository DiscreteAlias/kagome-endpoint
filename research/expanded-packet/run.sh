#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
echo '620ba19d444939d3df6c48fd07961ea3bdca5d644268d317930be0773ca1a214  wave.xz' | sha256sum -c -
case "${1:-full}" in
    quick) python3 -B compare.py; exit 0 ;;
    full) ;;
    *) echo "Choose quick or full" >&2; exit 2 ;;
esac
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
xz -dc wave.xz > "$tmp/rows"
echo "0500e56e3962d499db6b31765beb38c17f11482533f3cd97d94735171c30bf95  $tmp/rows" | sha256sum -c --quiet --strict -
for name in group periodic scatter; do
    g++ -O3 -std=c++17 -D_GLIBCXX_ASSERTIONS -ftrapv "$name.cpp" -o "$tmp/$name"
    if [[ $name == periodic ]]; then
        "$tmp/$name" 9 12 15 18 21 24 < "$tmp/rows" > "$tmp/tori"
        cmp tori "$tmp/tori"
    else
        "$tmp/$name" < "$tmp/rows" > "$tmp/$name.log"
        cmp result "$tmp/$name.log"
    fi
    echo "PASS $name"
done
python3 -B compare.py
