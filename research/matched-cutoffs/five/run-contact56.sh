#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
g++ -O3 -std=c++17 -fsanitize=signed-integer-overflow -fno-sanitize-recover=all \
    -D_GLIBCXX_ASSERTIONS contact56.cpp -o "$tmp/contact56"
"$tmp/contact56" | tee "$tmp/replay.log"
# Compare exact contractions and thresholds. Ignore decimal display precision.
for file in contact56.log "$tmp/replay.log"; do
    sed -E 's/ upper [^ ]+ </ </' "$file" > "$tmp/$(basename "$file").integers"
done
diff -u "$tmp/contact56.log.integers" "$tmp/replay.log.integers"
echo 'PASS matched-cutoff contact upper bounds through six marks'

python3 -B compare.py
