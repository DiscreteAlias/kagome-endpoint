#!/usr/bin/env bash
# Run from the extracted checkpoint directory.
set -euo pipefail
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
jobs="${JOBS:-4}"
if ! [[ "$jobs" =~ ^[1-9][0-9]*$ ]]; then
  echo "JOBS must be positive" >&2
  exit 2
fi
lean --version
lake build contract
python3 -B test_contract.py
for name in triangle mobile; do
  gzip -dc "data/$name.txt.gz" | .lake/build/bin/contract "$name" | diff -u "records/contract-$name.log" -
  echo "All five $name columns match at every displacement."
  if [[ $name == triangle ]]; then
    lake build Kagome.Certificate.Data.Triangle Kagome.Certificate.Checks.Triangle \
      Kagome.Certificate.Diagonal.Triangle
  else
    # Small groups keep peak memory bounded even on high-core-count hosts.
    for d in Data Checks Diagonal; do
      for ((i=0;i<60;i+=jobs)); do
        goals=()
        for ((j=i;j<i+jobs && j<60;j++)); do
          goals+=("Kagome.Certificate.${d}.Mobile$(printf '%02d' "$j")")
        done
        lake build "${goals[@]}"
      done
      lake build "Kagome.Certificate.$d.Mobile"
    done
  fi
done
lake build
lake env lean Audit.lean
if [[ "${SKIP_DUMP:-0}" != 1 ]]; then bash tools/compare.sh; fi
