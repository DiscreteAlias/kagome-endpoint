# Kagome plateau · Physical packets and the two-sided convergence rate

[Overview](README.md) · Lean 4.24.0 · Verification records from 26 December 2026

**Verification status.** Lean 4.24.0 checked both numerical certificates, all 58 endpoint modules and both physical specializations in [the parallel build](https://github.com/DiscreteAlias/kagome-endpoint/actions/runs/51999730461). The [final import](records/kernel/FinalCheck.log) and [physics audit](records/kernel/full-physics.log) report only standard Lean axioms.

`Tile.realize` constructs the spin state from `ExactColumns`. `eventual_split` proves the cell decomposition and return to a target torus for fixed positive excess. The physical upper bounds require no unproved realization or numerical hypothesis.

## Main results

On the compatible square tori $L=3(n+3)$ let $E_L(m,\Delta)$ be the infimum of the normalized periodic XXZ cost at saturation field $1+2\Delta$ in the exact sector $V/9+m$. The plane infimum $\varepsilon(m,\Delta)$ ranges over guarded finite changes of the crystal. A patch with centre set $C$ has a nonzero wave with $|C|+m$ particles. Its energy includes every triangle meeting the support.

For every **fixed** integer $m>0$ and real $\Delta>-1/2$, all sufficiently large compatible sides satisfy

$$\left|E_L(m,\Delta)-\varepsilon(m,\Delta)\right|\leq \frac{C(m,\Delta)}{L}.$$

At $\Delta=1$ the two realized states prove the following bounds for the bulk width $W$ and one-excess infimum.

| Witness | Lean theorem in `Kagome.Endpoint.Witness` | Bound |
| --- | --- | --- |
| Triangle, 10,026 rows | `triangle_upper` | $W(1)\le\varepsilon(1,1)\le 444281162/2700549781<1/6$ |
| Mobile, 600,000 rows | `mobile_upper` | $W(1)\le\varepsilon(1,1)\le 36264323207558/284487583090485<51/400$ |

Theorems `triangle_xxz` and `mobile_xxz` prove $W(\Delta)\le\varepsilon(1,\Delta)\le U(\Delta)$ for $\Delta\ge -1/2$. The table of coefficients below specifies $U$. The equality $W(\Delta)=\varepsilon(1,\Delta)$ remains open here. The rate theorem requires a strict gap and does not cover $\Delta=-1/2$.

### Finite tori

The following statements prove $\mathrm{finiteWidth}(n,1)\le E_L(1,1)<b$ directly by inserting a packet. They use no convergence estimate.

| Witness | Packet side $k$ | Sufficient compatible side $L$ | $b$ | Theorem |
| --- | ---: | ---: | ---: | --- |
| Triangle | 388 | $\ge 1{,}185$ | $1/6$ | `triangle_cutoff` |
| Mobile | 35 | $\ge 126$ | $3/20$ | `mobile_short` |
| Mobile | 28,208 | $\ge 84{,}645$ | $51/400$ | `mobile_cutoff` |

In `physics/WitnessAudit.lean`, `Tile.chart_box` contains the centres in a half-open square of side $3k+20$. It uses the decoded coordinate bounds, includes the second endpoint of every occupied bridge and applies the fine-coordinate map. `Tile.periodic_box` moves the state through an injective map of the centres and fills the unoccupied region with the crystal. `Tile.finite_box` compares the resulting periodic trial with the infimum. The displayed torus sizes round up to multiples of three. They are sufficient and need not be optimal. The threshold $k=28{,}208$ **is** minimal for this specific mobile square-packet family to cross $51/400$.

## Constructing a physical packet

1. **Support and sector.** `RingGeometry*` identifies the ring sides and bridge sites in the physical spin lattice. `TileMasks` and `TileWave` identify down-spin configurations with ring masks and occupied bridges. `TilePacket` takes the union of touched rings and bridge endpoints over all rows and all $k^2$ anchors. For each translated word, the state is a tensor product of the ring modes including the unchanged crystal factors and the prescribed bridge occupations. Summing these vectors with the signed row coefficients gives `Tile.physical` in the exact sector $|C|+1$.
2. **Matrix elements.** `RingGeometryCost` reindexes the physical triangles. `TileLocal*`, `TileAction`, `TileBilinear*` and `TileVectorBlocks` prove the three-spin identities and the spectator factors. `TileLabels*`, `TileSum*`, `TileDiag*` and `TileJoin` sum over the translated words. Both hopping directions contribute, including at zero displacement.
3. **Normalization.** `TileExpand`, `TileNorm` and `TileEnergy` expand the same finite spin wave in both quadratic forms. With $s=6^{|C|}/6^6$ and unnormalized state $\psi$, the squared norm is $s k^2 D$ and twice the unnormalized cost is $s(B_h(k)+\Delta B_p(k))$. Here $B_h,B_p$ sum the integer matrix elements over **all** ordered pairs of anchors. The common factor cancels. An `ExactColumns` certificate, $D>0$ and $k>0$ give a patch with positive norm and the stated normalized energy. The wave itself need not have unit norm.
4. **Specialization.** `Realize.lean` constructs `RowRealization` from `FromRows.lean` and proves `Tile.from_sheet`. `physics/TriangleProof.lean` imports only the triangle evaluations. `physics/MobileProof.lean` imports only the mobile evaluations. Each file provides a state for arbitrary $k$, a physical trial for positive $k$ and an upper bound without a realization hypothesis. The finite sums define the state symbolically, so the check never needs to allocate an exponential spin vector.

The conditional interfaces are reusable lemmas. The comment in `FromRows.lean` describes the obligation at that stage of the proof. The construction in [Realize.lean](physics/Kagome/Endpoint/Realize.lean) discharges it for every sheet with an `ExactColumns` certificate. In particular, the stronger `PeriodicRealization` in `Periodic.lean` asks to attain the limiting quotient itself on a fixed torus. The finite packet bounds use the corresponding square-packet quotient with its boundary correction.

## Two-sided convergence

In `physics/Kagome/Endpoint/TwoSided.lean` the final theorem is

```lean
theorem fixed_excess_rate (hm : 0 < m) (hΔ : -(1/2) < Δ) :
    ∀ᶠ n in atTop, |E n m Δ - ε m Δ| ≤ convergenceConstant m Δ / side n
```

For $\Delta=1$ use `heisenberg_rate`. The bound is asymptotic. The proof gives an explicit coefficient

$$C=1+4tH(F+AH),\qquad t=\lceil 3\sqrt m\rceil,\qquad H=m(2+\Delta)+1.$$

Here $g=\min(1/2,1/2+\Delta)$, $B=\mathrm{budget}/g$, $X=12(\mathrm{budget}+18)/g$, $A=18B+X$ and $F=54+36(9/2+3|\Delta|)A$. The large project constant `LocalSpin.budget` is defined in `LocalSpinBudgets.lean`. This coefficient is conservative. The finite packet estimates above are more useful for computing an explicit size.

### Returning cells to the target torus

1. **Geometry.** On a projected source state with the cut bridges empty, `CellGeometry.partition` constructs disjoint cells with the same ring count. It checks the covering, separation of the interaction supports and exact background count on the periodic grid.
2. **Entanglement.** `CellEnergySlice` and `CellEnergyTrace` condition two complementary waves on the **same** sampled spin configuration. The two exact particle numbers add pointwise. The squared-amplitude weighted mean of the two normalized costs equals the input cost. Choosing a sample at or below the mean and iterating proves `CellEnergy.split`. This gives attainable cell states for an entangled input without assuming a product decomposition of that input.
3. **Transport.** `CellReturn.move` opens a selected positive-excess cell into a guarded plane chart. Injectivity on the ring centres suffices for the return map, even across the seam. `CellArray.lean` places selected cells by distinct slots, allowing equal energies or equal particle counts. `Stitch.selected` fills the rest with the required background and holes to achieve exactly the target excess.
4. **Infima.** `reverse_cells` and `eventual_split` discharge the remaining hypothesis of `two_sided_of_split`. Together with the physical opening estimate this controls both directions with one coefficient, without a bound on the diameter of an arbitrary near-optimal plane trial.

### How the lower bound is proved

1. **Identify the physical energy.** The `LocalSpin*` files identify spin samples with periodic configurations, express the local kinetic form as a Gram form, and bound the local form by $9/2+3|\Delta|$. The gap used here is $\min(1/2,1/2+\Delta)$. The positive-excess estimates from the pinned project control the exceptional set and the energy cost of the projections.
2. **Bound competing colours.** The two actual test rectangles are treated with wraparound. At successive offsets $3+16k$ the proof tests nine candidate up-triangle anchors. For the total surviving squared mass $f_k$ summed over all translations, and incidence sum $I$, `OpeningTests.total_step` proves
   $$163 f_{k+1}\leq162 f_k+18I.$$
   The sum for any two-colour event is bounded by $L^2(162/163)^{\lfloor L/128\rfloor}+18I$. The tail is eventually at most one. The proof uses conditional projections on disjoint tests and needs no statistical independence. See `OpeningTests.finite_pair` and `OpeningTests.eventual_pair`.
3. **Open the finite state.** A normalized surviving branch has vacant bridges along the selected cut. `Opening.open_state` gives a guarded plane patch with the same sector excess and cost, and lifting the patch gives back the original wave. `Opening.open_ready` verifies this for the projected branches. The estimates supply `physical_opening` for all sufficiently large compatible sides.
4. **Take the infimum.** The opening estimate gives the eventual lower bound in `Limit.lean`. The reverse inequality on the upper limit follows by placing each fixed finite trial on all sufficiently large tori. These statements imply convergence without a quantitative bound on the size of a near-optimal plane trial.

## Numerical certificates

| Sum over all displacements | Triangle | Mobile |
| --- | ---: | ---: |
| Rows | 10,026 | 600,000 |
| Displacements with a nonzero entry, including the origin | 7 | 13 |
| Ring kinetic | 2,099,519,021,088 | 94,984,610,625,276,696 |
| Bridge diagonal | 1,813,138,664,544 | 85,947,031,958,190,840 |
| Radial hopping | −3,617,777,782,656 | −171,876,543,554,675,856 |
| Ring density | 15,508,545,984 | 620,090,189,286,348 |
| Radial density | 73,470,475,008 | 2,219,508,794,000,996 |
| Weighted norm D | 1,166,637,505,392 | 46,655,963,626,839,540 |
| H₀ | 294,879,902,976 | 9,055,099,028,791,680 |
| P | 88,979,020,992 | 2,839,598,983,287,344 |
| U(1) | 444281162 / 2700549781 | 36264323207558 / 284487583090485 |

The table gives $U(\Delta)=(H_0+\Delta P)/(2D)$. The isotropic fractions are strictly below $1/6$ and $51/400$, respectively. See `records/contract-triangle.log` and `records/contract-mobile.log` for all entries. The local three-spin matrix is twice the corresponding physical contribution, in the integer basis.

### Proof map

| Step | Where to look | What is verified |
| --- | --- | --- |
| Embedded data | `Packed.triangle_valid`, `Packed.mobile_valid`, `Replay.decode_norm` | Signed amplitudes, labels, at most five changed rings, exact excess, counts and weighted norms. Every 125-bit row retains all eight slots. |
| Two diagonal columns | `triangle_columns`, `mobile_columns`, `small_agreement`, `large_agreement` | Exact integer sums on every row by kernel reduction. The diagonal entries are supported at the origin. |
| Local matrix | `Local.triangle_operator`, `Local.makeTables_triangle`, `Local.omitted_blocks`, `Local.closed_normalization` | Occupation matrix, charge selection, nonzero bras without duplication, crystal cancellations and spectator weights. |
| Row properties | `Replay.RowFacts`, `ExactColumns.lookup`, `Packed.triangle_unique`, `Packed.mobile_unique` | Check canonical order, signed coefficient bounds, mass and distinct words. A successful lookup corresponds to a translated bra. |
| Second computation | `Exterior.bilinear`, `Exterior.compute_get`, `Exterior.sound`, `Local.exterior_blocks` | Fix the active factors and sum over every ordered pair with equal translated spectators. Grouping by the full spectator word gives exactly that double sum. Both hop orientations count even at zero displacement. |
| Combined certificate | `Evaluated.triangle_closed`, `Evaluated.mobile_closed`, `ExactColumns.outside` | Recover all five columns at every displacement and zero outside the listed support. |
| Three new columns | `Evaluated.triangle_blocks`, `Evaluated.mobile_blocks`, `Evaluated.triangle_three`, `Evaluated.mobile_three` | Each of the three entries is a sum of local three-spin blocks. The three sums over support equal the integers above. |
| All square packets | `ExactColumns.packet`, `Evaluated.mobile_pair_polynomial`, `Witness.mobile_threshold` | Sum over every pair of square anchors, with the multiplicity clipped at zero. The first mobile square below $51/400$ is side 28,208. |

Names are relative to `Kagome.Certificate` and `Kagome.Endpoint`. The two algorithms share the packed data, basis and conventions. The second algorithm avoids the first algorithm's local word replacement and reanchored bra lookup. Lean proves the accelerated second calculation agrees with its mathematical double sum for every integer displacement. No test of hashes substitutes for equality of words.

For a mobile square of side $k\geq3$, summing all anchor pairs at $\Delta=1$ gives the numerator

$$11{,}894{,}698{,}012{,}079{,}024k^2 +72{,}571{,}864{,}321{,}119{,}408k-22{,}099{,}609{,}506{,}818{,}148.$$

The denominator is $2Dk^2$. The threshold theorem also treats $k=1,2$. The threshold and limiting price statements in `physics/WitnessAudit.lean` use `rowPrice`, a definition involving only packed amplitudes and local matrix elements. The displacement table is absent from the statement.

## What the axiom audit means

The four `native_decide` calls in v0.1.0 have been removed. `RowFacts` and `ExactColumns` expose the mathematical conclusions used by the physical construction. `Closed` retains its original, stronger program trace. The concrete direct-program equality is covered by an executable regression. Each original exterior checker equality follows from the displacement formula and distinct positions.

Run `python3 -B verify.py` to inspect the [retained evidence](records/kernel/README.md) offline. It checks the saved logs against the module receipts and compares the 118 physical declarations with v0.1.0. Exactly 20 declarations lost both compiler dependencies. See [the proof interface](KERNEL.md#change-in-the-proof-interface) for the distinction between mathematical columns and program traces.

## Reproduce

The [parallel verification instructions](KERNEL.md#parallel-verification) reproduce the build used for the saved reports. The following alternative checks each stage locally.

Use x86-64 Linux, Git, Python 3.10 or later, Bash, gzip, diff, cmp and [Elan](https://lean-lang.org/install/manual/) with Lean and Lake 4.24.0. Run the blocks from the repository root in Bash. Start from a fresh checkout to force a cold project build. The first block runs the core proofs and both numerical evaluations.

```bash
(
  set -euo pipefail
  python3 -B verify.py
  bash tools/replay.sh 2>&1 | tee replay.log
  bash tools/evaluate.sh 2>&1 | tee columns.log
)
```

The core uses Lean 4.24.0 and its standard library. Use `JOBS` for the existing core build and `CERT_JOBS` for the new reductions. The development proof run can require many hours and considerable memory.

The evaluation script generates proposed finite data and calls Lean on the proofs in dependency order. The original direct program remains available through `bash tools/regression.sh`. It has no role in the new theorem dependencies.

The physics extension uses Mathlib and the pinned [kagome-plateau checkout](https://github.com/DiscreteAlias/kagome-plateau/tree/134660152fe7447650a9f17acf45048b853a271c). The second block uses a fresh clone inside the ignored build directory. It leaves any sibling checkouts alone.

```bash
(
  set -euo pipefail
  mkdir -p .lake
  upstream=$(mktemp -d "$PWD/.lake/plateau-XXXXXX")
  git clone --no-checkout https://github.com/DiscreteAlias/kagome-plateau.git "$upstream"
  git -C "$upstream" checkout --detach 134660152fe7447650a9f17acf45048b853a271c
  (
    cd "$upstream/lean"
    lake exe cache get
    lake build Kagome.Variational.Transfer Kagome.Variational.Width Kagome.Quantum.Bulk Kagome.Plateau.Boxes
  )
  python3 -B tools/physics.py "$upstream/lean" --with-witnesses 2>&1 | tee full-physics.log
  python3 -B tools/audit.py replay.log columns.log full-physics.log
)
```

To check only the generic physics, skip the evaluation script and omit `--with-witnesses` and the final three-log audit. This does not check concrete upper bounds.

The extension build verifies 156 upstream Lean source files, the Lake configuration and the toolchain. It compiles the extension in a fresh directory under `.lake/overlay` using symbolic links to built dependencies. It checks all 58 extension modules, including the two-sided rate and the generic packet construction, before adding the evaluation modules to the import path. The numerical phase checks the triangle in isolation, the mobile witness in isolation, then the combined finite-size statements.

The historical v0.1.0 run used Lean 4.24.0, commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`. The disposable upstream build used source archives at the revisions in the release lock file, including Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, and the Mathlib build cache. Lake warned that a repository dependency was supplied as a local path. The upstream Lean sources matched the pinned hashes. The Git setup above avoids the local path override.

### Regenerate the embedded data

The repository contains every literal module. Test regeneration in a disposable copy using

```sh
python3 -B tools/pack.py
python3 -B tools/labels.py
python3 -B tools/diagonal.py
python3 -B tools/shifts.py
python3 -B tools/check_files.py
```

The proposed displacement constants are generated from the saved command-line output. A changed generator must still satisfy the evaluation equalities and every row check. The SHA-256 manifest detects byte changes and carries no signature.

## Verification records

[The complete audit](records/kernel/README.md) records the parallel run for the v0.2.0 proofs. Files under `records/v3` preserve the v0.1.0 run. Earlier pilot studies and independent checks remain in `research/logs`.
