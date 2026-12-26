# Kagome plateau · Physical packets and the two-sided convergence rate

[Overview](README.md) · Lean 4.24.0 · Verification records from 26 December 2026

`Tile.realize` constructs the spin state for any closed coefficient sheet. `eventual_split` proves the cell decomposition and return to a target torus for fixed positive excess. Both arguments use only standard Lean axioms. The two numerical applications each use two compiler-assisted certificate checks.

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
3. **Normalization.** `TileExpand`, `TileNorm` and `TileEnergy` expand the same finite spin wave in both quadratic forms. With $s=6^{|C|}/6^6$ and unnormalized state $\psi$, the squared norm is $s k^2 D$ and twice the unnormalized cost is $s(B_h(k)+\Delta B_p(k))$. Here $B_h,B_p$ sum the integer matrix elements over **all** ordered pairs of anchors. The common factor cancels. A closed sheet, $D>0$ and $k>0$ give an actual normalized patch.
4. **Specialization.** `Realize.lean` constructs `RowRealization` from `FromRows.lean` and proves `Tile.from_sheet`. `physics/TriangleProof.lean` imports only the triangle evaluations. `physics/MobileProof.lean` imports only the mobile evaluations. Each file provides a state for arbitrary $k$, a physical trial for positive $k$ and an upper bound without a realization hypothesis. The finite sums define the state symbolically, so the check never needs to allocate an exponential spin vector.

The conditional interfaces are reusable lemmas. The comment in `FromRows.lean` describes the obligation at that stage of the proof. The construction in [Realize.lean](physics/Kagome/Endpoint/Realize.lean) discharges it for every closed sheet. In particular, the stronger `PeriodicRealization` in `Periodic.lean` asks to attain the limiting quotient itself on a fixed torus. The finite packet bounds use the corresponding square-packet quotient with its boundary correction.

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
| Direct computation | `Replay.output`, `Replay.complete`, `Closed.lookup` | Check canonical order, signed coefficient bounds, mass, distinct words and all transitions. A successful lookup corresponds to an actual translated bra. |
| Second computation | `Exterior.bilinear`, `Exterior.compute_get`, `Exterior.sound`, `Local.exterior_blocks` | Fix the active factors and sum over every ordered pair with equal translated spectators. Grouping by the full spectator word gives exactly that double sum. Both hop orientations count even at zero displacement. |
| Combined certificate | `Evaluated.triangle_closed`, `Evaluated.mobile_closed`, `Closed.outside` | Both computations on the same packed rows, all five columns at every displacement, and zero outside the listed support. |
| Three new columns | `Evaluated.triangle_blocks`, `Evaluated.mobile_blocks`, `Evaluated.triangle_three`, `Evaluated.mobile_three` | Each of the three entries is a sum of local three-spin blocks. The three sums over support equal the integers above. |
| All square packets | `Closed.packet`, `Evaluated.mobile_pair_polynomial`, `Witness.mobile_threshold` | Sum over every pair of square anchors, with the multiplicity clipped at zero. The first mobile square below $51/400$ is side 28,208. |

Names are relative to `Kagome.Certificate` and `Kagome.Endpoint`. The two algorithms share the packed data, basis and conventions. The second algorithm avoids the first algorithm's local word replacement and reanchored bra lookup. Lean proves the accelerated second calculation agrees with its mathematical double sum for every integer displacement. No test of hashes substitutes for equality of words.

For a mobile square of side $k\geq3$, summing all anchor pairs at $\Delta=1$ gives the numerator

$$11{,}894{,}698{,}012{,}079{,}024k^2 +72{,}571{,}864{,}321{,}119{,}408k-22{,}099{,}609{,}506{,}818{,}148.$$

The denominator is $2Dk^2$. The threshold theorem also treats $k=1,2$. The threshold and limiting price statements in `physics/WitnessAudit.lean` use `rowPrice`, a definition involving only packed amplitudes and local matrix elements. The displacement table is absent from the statement.

## What the axiom audit means

- `Audit.lean`, `physics/Audit.lean`, `physics/LimitAudit.lean`, `physics/RateAudit.lean` and `physics/PacketAudit.lean` check the standalone proofs and the physical extension. Their reported dependencies are contained in `propext`, `Classical.choice` and `Quot.sound`.
- `evaluations/RowsTriangle.lean`, `PairsTriangle.lean`, `RowsMobile.lean` and `PairsMobile.lean` evaluate four finite equations using `native_decide`. Lean 4.24 reports `Lean.ofReduceBool` and `Lean.trustCompiler` on the resulting theorems. The numerical results in `evaluations/Results.lean`, `physics/TriangleProof.lean`, `physics/MobileProof.lean` and `physics/WitnessAudit.lean` inherit this dependency. The four equations would need new proof terms for an entirely kernel-reduced numerical certificate.
- Embedded rows are the inputs to the formal statements. The generators, SHA-256 manifest and byte comparisons check their provenance outside the logic. The direct calculation reads no table to generate its output. The second computation checks both directions of agreement, so a missing nonzero position cannot pass. The test harness separately alters six triangle tables and duplicates a word.
- The package introduces no custom axiom or proof placeholder. The axiom report describes proof dependencies. The audit script checks the module coverage, proof imports, order of specializations and the printed dependencies. Running it on existing logs is a consistency check. Recompiling the sources checks the proofs themselves.

## Data and independent checks

The two inputs are [triangle.txt.gz](data/triangle.txt.gz) and [mobile.txt.gz](data/mobile.txt.gz). Both contain integer rows. The first number is a signed amplitude, followed by up to eight triples `x y label` giving translated ring or bridge factors. Labels 1 through 63 specify non-background ring modes. Labels 64 through 66 mark the three bridge directions. The ordering, charge and admissibility conditions are in [Replay.lean](Kagome/Certificate/Replay.lean). The coefficients are fixed trial vectors. The proof checks what they achieve and makes no assumption of optimality. It does not need the original search to be repeated.

Run `python3 -B verify.py` for the offline check. A Python decoder reads the packed 125-bit words from the Lean literals, compares every coefficient and triple with the compressed rows, checks the excess, and computes the weighted norm. It then combines the **saved** displacement columns with the exact square overlap multiplicities to check both rational limits and all three finite thresholds. It checks the two adjacent prices at the mobile crossing. The proof for all positive packet sizes is in [Results.lean](physics/Kagome/Endpoint/Results.lean).

The option `--staged` also checks every path and blob in the Git index against `SHA256SUMS`, plus the manifest itself. This catches extra files and changes from Git filters. These checks establish consistency with the recorded run. Use the Lean commands below to reproduce the contractions and proof terms.

## Reproduce

Use x86-64 Linux, Git, Python 3.10 or later, Bash, gzip, diff, cmp and [Elan](https://lean-lang.org/install/manual/) with Lean and Lake 4.24.0. Run the blocks from the repository root in Bash. Start from a fresh checkout to force a cold project build. The first block runs the core proofs and both numerical evaluations.

```bash
(
  set -euo pipefail
  python3 -B verify.py
  bash tools/replay.sh 2>&1 | tee replay.log
  bash tools/evaluate.sh 2>&1 | tee columns.log
)
```

The standalone project has no external Lean packages. The replay builds the executable and runs the triangle before the mobile witness. It processes the large data in sixty batches for each kernel reduction and checks that both decoded streams exactly match the original bytes. Set `JOBS=1` on machines with limited memory. Allow time for a cold build. An optional regression, `python3 -B test_contract.py --certificates`, compares the outputs with the earlier independent bond-table digests.

The evaluation script loads only project modules compiled by Lake as shared libraries. It runs both methods on the triangle, then both on the mobile witness, followed by the mutation controls and the combined theorems. It leaves the compiled evaluation modules in a separate namespace.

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

For a proof-only replay without the four compiler evaluations, skip `tools/evaluate.sh`, remove `--with-witnesses` and skip the final three-log audit. Look for the kernel audit success message in the new physics log. The default invocation of `tools/audit.py` always reads the bundled records.

The extension build verifies 156 upstream Lean source files, the Lake configuration and the toolchain. It compiles the extension in a fresh directory under `.lake/overlay` using symbolic links to built dependencies. It checks all 58 extension modules, including the two-sided rate and the generic packet construction, before adding the evaluation modules to the import path. The numerical phase checks the triangle in isolation, the mobile witness in isolation, then the combined finite-size statements.

The recorded run used Lean 4.24.0, commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`. The disposable upstream build used source archives at the revisions in the release lock file, including Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, and the Mathlib build cache. Lake warned that a repository dependency was supplied as a local path. The upstream Lean sources matched the pinned hashes. The Git setup above avoids the local path override.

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

The recorded run is in `records/v3/replay.log`, `records/v3/columns.log` and `records/v3/full-physics.log`. The first reuses cached literal batches and repeats the executable, axiom and byte checks. The second reruns both certificate computations on each input. The third recompiles the complete physics extension in a fresh directory against the pinned built dependencies. `records/v3/rate.log` records an earlier isolated build through the two-sided theorem. The independent bond-table regression was repeated for both sizes in `records/v3/regression.log`. The original per-batch reductions and independent regression are retained in `records/kernel-*.log` and `records/regression.log`. The previous checkpoint logs remain under `records/v2`. The repository excludes object files, third-party dependency trees and the Lean distribution.
