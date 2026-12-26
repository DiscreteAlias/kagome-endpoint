# Kernel and physics audit

On 26 December 2026, [all 45 jobs](https://github.com/DiscreteAlias/kagome-endpoint/actions/runs/51999730461) passed at [4504f98](https://github.com/DiscreteAlias/kagome-endpoint/commit/4504f98f5481a8813adcb7b97b445cf160508222). Lean 4.24.0 checked the two finite inputs and the downstream physics. The 125 distinct certificate declarations and 118 physics declarations in the reports use only `propext`, `Classical.choice` and `Quot.sound`, or a subset of those axioms. The [proof guide](../../PROOFS.md) gives the hypotheses and the [interface comparison](../../KERNEL.md#change-in-the-proof-interface) explains the scope of the replacement for compiler evaluation.

## Reading the evidence

| File | What to look for |
| --- | --- |
| [FinalCheck.log](FinalCheck.log) | A fresh Lean process imported the joined proofs. It printed axiom dependencies for 31 declarations and the types of `mobile_quotient`, `mobile_packet_iff` and `mobile_exact`. |
| [full-physics.log](full-physics.log) | All 58 endpoint modules, opening and reverse splitting, the fixed-excess limit and rate, both independent witness specializations and the combined cutoff audit. |
| [replay.log](replay.log) | The packed rows decoded to the two original inputs byte for byte. |
| [columns.log](columns.log) | Per-module output in name order, the fresh import and the success marker. Empty module logs account for the blank lines. |
| [upstream.log](upstream.log) | The pinned upstream sources, Mathlib revision and all 156 upstream Lean modules. |
| [run.json](run.json) | Commit, run ID, Lean version and SHA-256 digests of the build plan and the two downloaded audit ZIP files. |

Relative to [the v0.1.0 physics audit](../v3/full-physics.log), exactly 20 declarations lost both `Lean.trustCompiler` and `Lean.ofReduceBool`. All other axiom dependencies stayed the same. The declarations `Tile.norm_exact`, `Tile.energy_exact`, `Tile.realize` and `Tile.from_sheet` now take `ExactColumns` in place of `Closed`. The concrete numerical statements retain their original constants, strict inequalities and quantifiers.

The logs include an unused-variable warning and a Lake warning about the local path for Mathlib. The build used the pinned Mathlib revision and checked the upstream source hashes, Lake configuration and toolchain.

## Module receipts

The four tables preserve each entry of the generated build plan and the corresponding receipt, including the source, compiled object and log digests. The import column gives the project's direct dependencies in source order. Each log length is in bytes. The tables omit compiled objects and generated Lean sources, which the [parallel build](../../KERNEL.md#parallel-verification) regenerates.

| Jobs | Modules | Records |
| --- | ---: | --- |
| Preparation, intermediate merge and final import dependencies | 207 | [common.csv](common.csv) |
| First wave, workers 0–9 | 996 | [rows-00-09.csv](rows-00-09.csv) |
| First wave, workers 10–19 | 986 | [rows-10-19.csv](rows-10-19.csv) |
| Second wave, workers 0–19 | 1,288 | [pairs.csv](pairs.csv) |
| **Total** | **3,477** | |

The final job in the certificate build checked the object and log hashes for every module before importing the conclusions. From the repository root, `python3 -B verify.py` reconstructs the build plan, checks the retained sources against the manifest, matches every log digest to the combined output, checks the reported axioms and compares the physical dependencies with v0.1.0. This offline inspection checks the saved evidence. To repeat the proofs in Lean, follow the [full build instructions](../../KERNEL.md#parallel-verification).
