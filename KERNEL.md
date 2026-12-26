# Kernel verification of the finite kagome certificates

**26 December 2026 · Lean 4.24.0 · verification branch**

The 10,026-row triangle certificate passed. The concrete theorem [triangle_result](evaluations/PairsTriangle.lean) takes no computational hypothesis. Its proof covers the original rows, all five columns at seven listed displacements, and zero at every other displacement. The [fresh import report](research/logs/TriangleAudit.log) lists only `propext`, `Classical.choice` and `Quot.sound`.

The 600,000-row mobile input has a full independent numerical replay and a partial Lean replay. Neither the complete `mobile_result` nor the downstream physics rebuild is certified by this snapshot. The [public release](https://github.com/DiscreteAlias/kagome-endpoint/releases/tag/v0.1.0) and its historical logs under `records` are unchanged.

## Triangle proof

| Lean declaration | What the kernel checked |
| --- | --- |
| `Evaluated.triangle_rows` | Local tables, canonical rows and distinct words |
| `Fast.Quick.source` | Equivalence of the arithmetic decoder and the original event function on any canonical input |
| `Fast.triangleEventsAligned` | 40 source batches, 10,026 original rows and 40,390 ordered events |
| `Fast.triangleEventsSorted` | Permutation of that stream after the 65,536-lane routing network and removal of padding |
| `Fast.triangle_grouped` | 157 segments and 156 joins accounting for 10,665 groups and 626,446 ordered pairs with matching exteriors |
| `Evaluated.triangle_exteriors` | The original exterior checker returns true |
| `Evaluated.triangle_exact` | All five columns at arbitrary displacement |
| `Evaluated.triangle_quotient` | The integer sums give the exact fraction $444281162/2700549781<1/6$ with positive denominator |
| `Evaluated.triangle_packet_iff` | For every positive square side $n$, the packet quotient is below $1/6$ exactly when $n\ge388$ |

The [batch ledger](research/logs/TriangleBatches.csv) gives the exact source digest of each of the 40 alignment and 53 contraction modules. These two sets of modules count the same event stream at different stages. The [decoder log](research/logs/TriangleDecoderBatches.log), [contraction log](research/logs/TriangleContractionBatches.log) and [final theorem log](research/logs/PairsTriangle.log) record the successful checks. The contraction log combines the successful workers in completion order. The proof used incremental Lean builds, followed by a separate Lean import of the final theorem. The archive contains source and evidence. It omits compiled objects.

## Mobile proof status

The [independent routing check](research/logs/MobileRouteIndependent.log) recovered the 600,000 rows and tested 192 switch networks across all 4,194,304 lanes. The result contains 4,009,738 nonzero events and 184,566 padding lanes. A [separate check](research/logs/MobileKeyIndependent.log) tested all 1,048,576 lanes used for the uniqueness proof.

The [independent contraction](research/logs/MobileContractionIndependent.log) matched each of 15,663 proposed subtotals, every one of 15,662 joins, 1,730,612 groups and 36,172,124 ordered pairs. The guard digit for omitted displacements is zero. The [partition audit](research/logs/MobileParts.log) checked that all 1,109 grouped modules reproduce the literals, statements and joins from the original proposal. These Python checks can detect errors in the numerical proposals. They cannot discharge Lean hypotheses.

Lean checked the [first 512 original rows and 1,520 events](research/logs/MobilePrefix.log), [first key routing row](research/logs/MobileKeyPilot.log), [first grouped contraction](research/logs/MixedPilots.log), and the [proposed total against the table](research/logs/CheckMobileTable.log). The [assembly tests](research/logs/MobileAssemblyConditional.log) quantify the local permutation checks explicitly. Completing them requires the remaining individual reductions.

The [combined mobile batch audit](research/logs/MobileBatchAudit.log) extends the original-row check to 2,048 rows and 6,693 events. It imports four production source modules, the first 16,384-lane key row, the first 65,536-lane event routing row and the first 16-segment contraction join over 4,099 sorted events. The aligned prefix and the sorted prefix are independent checks. They are different subsets of the input.

The numerical target is $36264323207558/284487583090485<51/400$. The [finite quotient lemma](evaluations/FiniteQuotient.lean) and [packet threshold lemma](evaluations/PacketBounds.lean) are checked implications for the mobile input. The latter applies for $n\ge3$ and gives the cutoff 28,208. Both rely on the exact columns.


## Change in the proof interface

The original `Closed` statement includes the transition program's execution trace. It remains available with the original generic constructor. The new `ExactColumns` states the input facts, displacement uniqueness and all five mathematical columns, including the zero extension. `Closed.exactColumns` shows that the original statement supplies this evidence. All physical upper bounds retain the same numeric targets and quantifiers.

The public code used four `native_decide` calls. The development Lean sources contain none. The two Rows modules now establish `Replay.RowFacts` directly. The old concrete `Replay.output` trace equalities remain outside this proof. The direct transition computation is preserved in the executable regression tests. The two Pairs modules still target exactly `Exterior.check = true`, via `Exterior.Formula.check_true`. That converse requires distinct displacement positions.

## How the replacement works

- Packed slot ranks enforce the ordering of a ring and up to three colocated bridges. Signed amplitudes are removed before testing uniqueness. Every proposed reordering is checked by switches that preserve the multiset, including padding.
- `FastEvents` recovers the original ring and six endpoint lists from one stream. `FastCode` proves injectivity on the allowed ordered spectator lists. `FastRead` proves field recovery and the sign and displacement rules. No hash or sampling assumption is used.
- `Groups` and `GroupSegments` prove that ordered double sums split at strictly increasing spectator keys. Both orientations of a creation term are credited, including twice at displacement zero.
- `PlainDigits` proves a carry bound for 128-bit digits with fewer than 2⁴⁸ summands, each below 2⁸⁰. At most sixteen events per row imply the required bound for either input. Digit zero accumulates absolute weights at unlisted displacements. A zero guard rules out cancellation in that digit.
- `FastFormula` reconstructs the three bilinear forms for every displacement. `FastAssembly` links them to an unrestricted pair sum on the original rows. The two diagonal sums retain their previous proofs.

The [vector calculation](research/vector.md) uses a kernel-verified matrix lookup and a proof of the digit bounds. The [delivery lemma](reflection/Deliver.lean) identifies a segment decomposition with its actual destination before expanding any decoded lists.

## Reproduction

Use the pinned Lean 4.24.0 toolchain, Python 3.10 or newer and Bash on x86-64 Linux. Run from the directory containing this file. The first command checks the archive and recorded evidence offline. The second asks Lean to build the small witness and reimport its conclusions.

```bash
python3 -B verify.py
bash tools/evaluate.sh triangle --jobs 2
```

For the mobile witness, the sample can run before generating the large network. The complete build generates its input automatically. The optional numeral parser splits long hexadecimal constants in generated proposals into manageable pieces. It emits ordinary natural number literals. It never changes the original packed rows or the theorem statements.

```bash
bash tools/evaluate.sh mobile --stage sample --jobs 1
bash tools/evaluate.sh mobile --fast-literals --only evaluations.MobileBatchAudit --jobs 1
bash tools/evaluate.sh mobile --fast-literals --jobs 2
```

The mobile run is much larger. Leave several GB of free disk and adjust `--jobs` to available memory. Repeat a command with the same options to reuse its checked modules under `.lake`. Cache checks compare the source, dependencies, Lean version and compiled object, then inspect the stored log for errors or unexpected axioms. Use `--fresh` to recheck custom modules or `--regenerate` to recompute the numerical proposals. A clean source extraction is the simplest way to force a completely fresh build.

| Option | Scope |
| --- | --- |
| `--stage prepare` | Generate sources and inspect the dependency plan without checking any Lean proof |
| `--stage rows` | Canonicality and uniqueness |
| `--stage source` | Alignment and permutation |
| `--stage groups` | All ordered-pair contractions, including the final sum |
| `--only MobileGroupedPart0` | One specified proof module and its dependencies, repeatable for additional modules |

To examine the full mobile inputs independently, run the following after generation.

```bash
bash tools/evaluate.sh mobile --stage prepare
python3 -B tools/check_keys.py mobile
python3 -B tools/check_key_grid.py
python3 -B tools/check_mobile.py
python3 -B tools/check_mobile_groups.py
python3 -B tools/check_mobile_parts.py
```

For both certificates together, use `bash tools/evaluate.sh all`. The [full reproduction instructions](PROOFS.md#reproduce) cover the joint packet results and the separate physics audit. Only a successful full audit covers those downstream theorems.


## Independent attempts to refute the argument

- [Physical packets](research/packet-review.md) covers the independent contraction, geometry at the seams and cutoff arithmetic. Run `python3 -B tools/check_packet.py`.
- [Fixed-excess convergence](research/convergence-review.md) covers signed deficits, conditional entangled waves, seam collisions and scale limitations. Run `python3 -B tools/check_convergence.py`.
- [Numerical certificate](research/numerical-review.md) explains the row invariants and threat from duplicate words. Run `python3 -B tools/check_keys.py triangle` and repeat with `mobile`.
- `python3 -B tools/network/check_sources.py`, `python3 -B tools/network/check_network.py` and `python3 -B tools/local/check_total.py triangle` exercise the triangle source, routing and proposed total independently of the kernel. After mobile generation use `--mobile reflection/generated` for the source comparison and `mobile` for the total check.
- `bash tools/regression.sh` compares the two legacy executable calculations. No result from this script is imported into a proof.

## Parallel verification

The verification branch generates the large input and routing proposals from the tracked inputs. To reproduce a full parallel build on one machine, start at a clean checkout with Lean 4.24.0, Python 3.10 or later, Bash, GNU tar and zstd. Set KERNEL_JOBS to adjust memory usage. Each wave can also run on separate hosts as in the workflow. The script records the exact source and object checksums and the toolchain, commit and run IDs. It verifies prerequisite receipts and performs a fresh Lean import before the final audit. The packed permutation method checks every layer against the original source and destination with the Lean kernel.

```bash
set -euo pipefail
ulimit -s 262144
python3 -B tools/parallel.py prepare
for i in {0..19}; do python3 -B tools/parallel.py "rows-$i"; done
python3 -B tools/parallel.py bridge
for i in {0..19}; do python3 -B tools/parallel.py "pairs-$i"; done
python3 -B tools/parallel.py join
bash tools/compare.sh | tee replay.log
python3 -B tools/bootstrap_physics.py .lake/plateau
python3 -B tools/physics.py .lake/plateau/lean --with-witnesses 2>&1 | tee full-physics.log
python3 -B tools/audit.py replay.log columns.log full-physics.log
```
