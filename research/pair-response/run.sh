#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
old=../expanded-packet
dressed=../dressed-packets
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
echo "7db9d884e0d1c06b8a2a688524583e9d7d8486b72c5b87146b3348c7bd25479e  data" | sha256sum -c --strict -
python3 -B verify.py > "$tmp/replay"
cmp replay.log "$tmp/replay"
cat "$tmp/replay"
case "${1:-full}" in
    quick) exit 0 ;;
    full) ;;
    *) echo "Choose quick or full" >&2; exit 2 ;;
esac
flags=(-O3 -std=c++17 -D_GLIBCXX_ASSERTIONS -I"$tmp")
sed '/^int main()/,$d' "$old/scatter.cpp" > "$tmp/core.h"
sed '/^struct Piece/,$d' "$old/group.cpp" > "$tmp/grouping.h"
wave=${WAVE:-$tmp/wave}
if [[ -z "${WAVE:-}" ]]; then
    xz -dc "$old/wave.xz" > "$tmp/rows"
    echo "0500e56e3962d499db6b31765beb38c17f11482533f3cd97d94735171c30bf95  $tmp/rows" | sha256sum -c --strict --quiet -
    g++ "${flags[@]}" -fsanitize=signed-integer-overflow -fno-sanitize-recover=all "$dressed/dress.cpp" -o "$tmp/dress"
    "$tmp/dress" 190000 710000 3 < "$tmp/rows" > "$wave"
fi
echo "fd1a08f4f80423de876d5e82f76a6aab6c49a70938dbf6aaab9e79573fa0cd2b  $wave" | sha256sum -c --strict --quiet -
for p in stars contract; do
    g++ "${flags[@]}" -ftrapv "$p.cpp" -o "$tmp/$p"
    "$tmp/$p" < "$wave" | python3 -B compress.py > "$tmp/$p.log"
    cmp data "$tmp/$p.log"
    echo "PASS $p"
done
