# Numerical certificate review

This note records the early row checks. The [final verification](../KERNEL.md) and [Lean report](../records/kernel/FinalCheck.log) cover both complete witnesses.

## What Lean checked

The two existing packed-tree proofs imply the charge, the upper bound of five changed rings, and the exact Gram product. The new shape test checks the coefficient, origin, coordinate bounds, order, and zero padding. At each location it reserves one rank for a ring and three higher ranks for bridges. Two rings cannot share a position. A bridge can share the position of the ring. The priority relation is proved against `Replay.ordered`.

The key is the 104 bits above the amplitude. The proof restores each zero-padded token sequence, recovers its original label and location fields, and uses the 125-bit row bound to exclude unseen high bits. Hence different amplitudes cannot disguise a duplicate token word. A permutation of these keys is verified by the kernel. Strict increase of the retained keys proves distinctness. The source equality is essential. An independently sorted list by itself would prove nothing about the decoded rows.

For the 10,026-row triangle, `CanonicalTriangleUnique.lean` compiled with Lean 4.24.0. Both `Packed.triangle_canonical` and `Packed.triangle_unique` report only `propext`, `Classical.choice`, and `Quot.sound`.

## Obligations after the row checks

The row checks do not evaluate any kinetic, hopping or radial-density sum. The packet calculation needs those three columns for every displacement, including zero outside the printed support. Conjugate positions must both be covered. A creation term contributes twice at displacement zero. Signed amplitudes and all spectators, including bridges colocated with rings, must be preserved.

The v0.1.0 physics development reads validity and uniqueness from `Closed.table` in `TilePacket`, `TileJoin` and `TileDiag`. A proof using only these two facts and the exact pair formula can establish a physical result without identifying the output of the older transition program. Claiming the original `Replay.output` equality additionally requires the transition calculation, including successful error checks and sorted table recovery. No equivalence of these two claims was assumed.

The 600,000-row data use 60 leaves. Each leaf contains 625 full blocks and a final empty block, which the source conversion retains. The permutation generator inserts the corresponding 16 zero lanes after each such leaf. Another 27,976 zero blocks bring the network input to 1,048,576 lanes. The Lean source requires equality against the original packed tree and a proof that filtering discards no actual key. The subsequent [full mobile Lean run](../records/kernel/README.md) passed.

## Recovery of the original pair checker

The standalone theorem `Exterior.check_iff_formula` proves equivalence for any displacement table with distinct positions. In particular, given `f : Exterior.Formula t ds` and `h : Exterior.ExactSupport ds`, the term `f.check_true h.1` has the original conclusion `Exterior.check t ds = true`. The proof uses `compute_get` at every key of the sparse accumulator and at every printed position. No `ColumnProof` imports are required. Its compiled axiom report contains only the three standard Lean axioms.

## Adversarial checks

All 19 small kernel reductions in `CanonicalTests.lean` passed. These include a valid colocated ring with bridges, two rings at one position, duplicate bridges, an out-of-order bridge, hidden bits in padding, holes, an invalid origin, an out-of-window location, both signed zero amplitudes, and an excess magnitude. The sorted-key controls include duplicate lanes within and across blocks, a descending pair, nonzero trailing padding and a set guard bit. A second Python implementation compared both inputs to the packed literals, replayed every switch, and checked the output order and padding. The triangle run recovered 10,026 distinct nonzero keys from 64 blocks. The mobile run recovered 600,000 distinct nonzero keys from 4,096 blocks. These diagnostics contribute no Lean assumptions. They do not establish the mobile Lean theorems. Sample mobile kernel checks passed on batches 00, 01 and 02 using the direct shape test and on 05 using the byte lookup implementation.
