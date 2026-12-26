#!/usr/bin/env bash
set -euo pipefail
for name in triangle mobile; do
  lake env lean --run Dump.lean "$name" | cmp - <(gzip -dc "data/$name.txt.gz")
  echo "$name decoded rows match gzip input byte for byte"
done
