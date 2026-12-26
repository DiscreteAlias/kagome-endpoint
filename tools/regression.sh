#!/usr/bin/env bash
# Run after preparing the corresponding Lake data modules.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build Kagome.Certificate.Exterior:dynlib Kagome.Certificate.Data.Triangle Kagome.Certificate.ShiftData
lib=.lake/build/lib/lean
args=()
for m in Basis Contraction Packed Collection Readback Moment Overlap Replay Gram LocalMasks Exterior; do
  args+=("--plugin=$lib/Kagome_Certificate_$m.so")
done
lake env lean "${args[@]}" --run evaluations/Mutations.lean
if [[ "${1:-both}" == both ]]; then
  lake build Kagome.Certificate.Data.Mobile
  lake env lean "${args[@]}" --run evaluations/Regression.lean
fi
