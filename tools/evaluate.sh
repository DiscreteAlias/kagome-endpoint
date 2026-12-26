#!/usr/bin/env bash
# Run from the extracted project root after tools/replay.sh. Linux, Lean 4.24.
# Keep the four compiler reductions separate from the core and physics imports.
set -euo pipefail
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lean --version
lake build Kagome.Certificate.Exterior:dynlib Kagome.Certificate.PacketPairs Kagome.Certificate.LocalElements
lib=.lake/build/lib/lean
mkdir -p "$lib/evaluations"
args=()
for m in Basis Contraction Packed Collection Readback Moment Overlap Replay Gram LocalMasks Exterior
do
  args+=("--plugin=$lib/Kagome_Certificate_$m.so")
done
for size in Triangle Mobile
do
  for method in Rows Pairs
  do
    name="$method$size"
    echo "Checking evaluations.$name"
    time lake env lean "${args[@]}" -o "$lib/evaluations/$name.olean" "evaluations/$name.lean"
  done
done
echo "Running the triangle mutation controls"
lake env lean "${args[@]}" --run evaluations/Mutations.lean
echo "Checking evaluations.Results"
lake env lean -o "$lib/evaluations/Results.olean" evaluations/Results.lean
echo "Both contraction methods and packet identities passed."
