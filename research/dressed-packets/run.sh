#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
old=../expanded-packet
echo "176b98e90de9c17b313a546fd6fa0fca2e83e15f274fbd000e5c5b3a14db2afe  result" | sha256sum -c -
echo "a464942b0432491f4de3c481f8983c4e31a1ee4fdec3523f324be1c1ff43e23e  $old/result" | sha256sum -c -
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
python3 -B spectrum.py > "$tmp/compare"
cmp compare.log "$tmp/compare"
cat "$tmp/compare"
case "${1:-full}" in
    quick) exit 0 ;;
    full) ;;
    *) echo "Choose quick or full" >&2; exit 2 ;;
esac
xz -dc "$old/wave.xz" > "$tmp/rows"
echo "0500e56e3962d499db6b31765beb38c17f11482533f3cd97d94735171c30bf95  $tmp/rows" | sha256sum -c --strict --quiet -
sed '/^int main()/,$d' "$old/scatter.cpp" > "$tmp/core.h"
flags=(-O3 -std=c++17 -D_GLIBCXX_ASSERTIONS)
g++ "${flags[@]}" -fsanitize=signed-integer-overflow -fno-sanitize-recover=all -I"$tmp" dress.cpp -o "$tmp/dress"
"$tmp/dress" 190000 710000 3 < "$tmp/rows" > "$tmp/wave"
echo "fd1a08f4f80423de876d5e82f76a6aab6c49a70938dbf6aaab9e79573fa0cd2b  $tmp/wave" | sha256sum -c --strict --quiet -
for p in group scatter; do
    g++ "${flags[@]}" -ftrapv "$old/$p.cpp" -o "$tmp/$p"
    "$tmp/$p" < "$tmp/wave" > "$tmp/$p.log"
    cmp result "$tmp/$p.log"
    echo "PASS $p"
done
