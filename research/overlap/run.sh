#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
python3 -B verify.py > "$tmp/check"
cmp replay.log "$tmp/check"
cat "$tmp/check"
case "${1:-full}" in
    quick) exit 0 ;;
    full) ;;
    *) echo "Choose quick or full" >&2; exit 2 ;;
esac
old=../expanded-packet
flags=(-O3 -std=c++17 -D_GLIBCXX_ASSERTIONS -fsanitize=signed-integer-overflow -fno-sanitize-recover=all -I"$tmp")
sed '/^int main()/,$d' "$old/scatter.cpp" > "$tmp/modes.h"
wave=${WAVE:-$tmp/wave}
if [[ -z "${WAVE:-}" ]]; then
    cp "$tmp/modes.h" "$tmp/core.h"
    xz -dc "$old/wave.xz" > "$tmp/rows"
    echo "0500e56e3962d499db6b31765beb38c17f11482533f3cd97d94735171c30bf95  $tmp/rows" | sha256sum -c --strict --quiet -
    g++ "${flags[@]}" ../dressed-packets/dress.cpp -o "$tmp/dress"
    "$tmp/dress" 190000 710000 3 < "$tmp/rows" > "$wave"
fi
echo "fd1a08f4f80423de876d5e82f76a6aab6c49a70938dbf6aaab9e79573fa0cd2b  $wave" | sha256sum -c --strict --quiet -
g++ "${flags[@]}" seam.cpp -o "$tmp/seam"
"$tmp/seam" < "$wave" > "$tmp/seam.dat"
cmp seam.dat "$tmp/seam.dat"
echo "PASS occupied seam contraction"
