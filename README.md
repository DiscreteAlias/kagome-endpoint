# Kagome plateau width and fixed-excess convergence

**v0.2.0 · Verified on 26 December 2026.** Lean 4.24.0 checked the [10,026-row triangle certificate](evaluations/PairsTriangle.lean), the [600,000-row mobile certificate](evaluations/PairsMobile.lean) and the [downstream physics](records/kernel/full-physics.log). [All 45 jobs passed](https://github.com/DiscreteAlias/kagome-endpoint/actions/runs/51999730461). The [audit summary](records/kernel/audit.txt) describes the change from [v0.1.0](https://github.com/DiscreteAlias/kagome-endpoint/releases/tag/v0.1.0).

**Current research · 30 December 2026.** The [critical field analysis](research/critical-field/README.md) excludes a direct magnetization drop from $7/9$ to $5/9$ or lower. Whether the one-excess gap stays positive at the lower edge is open.

A [neutral bound excitation](research/neutral-mode/README.md) lies strictly below the separated excess and hole at the Heisenberg point. The lowest nonempty neutral cost satisfies $0<e_0^\circ<e_1$. A 264,181-row trial puts it below $0.054229578352$. The neutral excitation preserves magnetization.

[Strict particle addition](research/strict-addition/README.md) gives $e_{r+1}>e_r$ for every fixed nonnegative integer $r$ with $\Delta>-1/4$. At the Heisenberg point the one-excess minimum is an isolated eigenvalue in each minimizing momentum fiber. Its [relative diameter cutoff](research/strict-addition/localization.md) gives exponentially convergent lower and upper bounds with very conservative constants. A [momentum grid](research/strict-addition/grid.md) adds error below $18/N^2$ on an $N$ by $N$ grid, uniformly in the charge and mark count. [Counting occupied boxes](research/sparse-removal/README.md) improves the gap to the breakup channel containing a hole and the onset scale of the exponential estimate.

A [quantitative disk gap](research/disk-gap/README.md) gives $e_1\ge W\ge 2^{-2^{2^{73}}}$ without any mark restriction at the Heisenberg point. This is a conditioning estimate, far below the scale needed to decide the mechanism. A [more precise use of the same counting inequalities](research/line-cuts/sharper.md#unrestricted-energy-per-excess) increases the lower bound at fixed projection factor by more than $10^9$.
[Short-path packing](research/short-paths/README.md) now gives $e_1\ge W\ge 6/D$ and fixed-square error at most $5(D/s)^2$ for $s\ge120D$, with $D=2^{2^{913000}}$. This proof uses no input disk eigenvalue. A large local conditioning estimate remains.

A [direct spatial estimate](research/filtered-windows/retention.md) gives $A_{65536}(1)-e_1\le10^{-6}$ if, along a sequence of finite principal minimizers approaching $e_1$, the mass at diameter at most 64 exceeds $3.1\cdot10^{-22}$ times the mass at diameter at most 65537. A [single ground-state overlap](research/filtered-windows/retention.md#a-sufficient-overlap-in-a-single-momentum-fiber) of at least $1.77\cdot10^{-11}$ with a normalized compact probe also suffices. The unconditional estimate keeps the [exterior alternative](research/filtered-windows/retention.md#compact-mass-and-the-exterior-alternative). The mass test remains open. A separate [local energy bound](research/filtered-windows/energy.md) and [collar filters](research/filtered-windows/README.md) require no input disk gap.

A [single isolated positive group](research/isolated-groups/README.md) can now be tested even with unrestricted spectators. A [periodic grid](research/isolated-groups/grid.md) allows arbitrary groups, including ones that touch. If $A_{65536}(1)-e_1\ge10^{-6}$, every minimizing one-excess eigenvector has more than 86.47% of its mass on supports that require more than seven squares of side 65 to cover.

With [at most five marks in total](research/exterior-five/README.md), every one-excess state supported at coarse diameter at least 22 costs at least $0.127060$ at every momentum. At diameter at least 64 the lower bound rises to $0.183180$. A distant excess and a neutral excitation together cost below $0.180322$ without the mark cap.

[Cutting along empty lines](research/line-cuts/README.md) and [counting strips of failures](research/line-cuts/windows.md) give an unrestricted one-excess enclosure in a fixed square of side $s-3$. For $s\ge2^{45}\Gamma$ the error is at most $3.57(2^{25}\Gamma/s)^2$ without a breakup gap. The same argument gives a [direct exterior radius](research/line-cuts/exterior.md) for exponential convergence in relative diameter with a [sharper hole-channel gap](research/sparse-removal/exceptional.md). The coefficient remains very large.

[The two-excess calculation](research/matched-cutoffs/README.md) gives a strict gap below separation at two and three total marks for every momentum. The [four-mark comparison](research/matched-cutoffs/four/README.md) proves a gap over a region including the off-axis test. At [five marks](research/matched-cutoffs/five/README.md) a separated trial beats the selected contact trial near zero. The unrestricted question remains open.

[One-excess matrix bounds](research/matrix-response/README.md) force more than 15.20% of the probability above two marks and more than 1.598% above three in the minimizing limit. The input can have arbitrarily many marks. A [scalar Schur estimate](research/lower-response/README.md) fails at every mark cutoff and every momentum, even at zero target energy.

The [interface estimates](research/interfaces/README.md) give a positive cost per unit length for two classes of charged walls separating crystal colors. A droplet of either geometry with at most perimeter-order excess needs a hopping energy gain proportional to its perimeter across the specified cuts to approach $W$, even with an arbitrary core. A [43-spin test](research/coupled-walls/README.md) allows physical hopping across all original crossings of one wall. It gives a lower bound relative to the reset bulk with explicit terms for parallel bridges and deeper transfers. [Coherent hopping along the wall](research/parallel-walls/README.md) retains a positive margin at 60% hopping on every parallel bridge simultaneously and gives necessary conditions at full strength. At [full hopping](research/full-walls/README.md) the periodic strip costs at least $0.0105$ per wall excess plus $1/2000$ per period after the deeper transfer is removed. A 72-spin open triple obstructs the same local approach at $0.1265$. [Corrections that cancel along the wall](research/wall-corrections/README.md) raise the guaranteed shift to $0.023$. At $0.021$ they also raise the margin to $1/1500$ per period. [Using both side parities](research/tilted-walls/README.md) extends the shift to $0.035$ and gives a margin of $1/1000$ per period at $0.030$.

How much does it cost to add a fixed number of spin flips to the $7/9$ kagome crystal? This Lean 4.24.0 project constructs trial states for one additional flip and bounds how fast the fixed-excess energy approaches its infinite-plane limit.

[Proof guide](PROOFS.md) · [Full verification](PROOFS.md#reproduce) · [Audit records](records/kernel/README.md) · [Underlying model](https://github.com/DiscreteAlias/kagome-plateau/tree/134660152fe7447650a9f17acf45048b853a271c)

## Results

For the spin-$1/2$ nearest-neighbor XXZ model, take transverse exchange one and square tori of side $L=3(n+3)$ with $V=3L^2$ sites. Let $E_L(m,\Delta)$ be the infimum of the saturation cost in the sector with exactly $V/9+m$ down spins. Its comparison value $\varepsilon(m,\Delta)$ is the infimum over guarded finite changes of the plane crystal.

**Bulk width.** In the Heisenberg case, the 600,000-row state gives

$$
W(1)\leq\varepsilon(1,1)\leq
\frac{36264323207558}{284487583090485}<\frac{51}{400}=0.1275.
$$

Here $W$ is the [bulk energy-density agreement width](https://github.com/DiscreteAlias/kagome-plateau/blob/134660152fe7447650a9f17acf45048b853a271c/lean/Kagome/Variational/Width.lean) along these tori. The proof leaves open whether this width equals the one-excess limit. An independent 10,026-row trial gives the weaker upper bound $444281162/2700549781<1/6$. Both constructions also give [anisotropy-dependent bounds](PROOFS.md#numerical-certificates) for $\Delta\geq-1/2$.

**Two-sided rate.** For each fixed integer $m>0$ and real $\Delta>-1/2$, all sufficiently large compatible tori satisfy

$$
\left|E_L(m,\Delta)-\varepsilon(m,\Delta)\right|\leq\frac{C(m,\Delta)}{L}.
$$

The argument handles entangled input states. The [coefficient](PROOFS.md#two-sided-convergence) is explicit and conservative. The theorem gives an eventual estimate. Separate [finite-size theorems](physics/WitnessAudit.lean) give $E_L(1,1)<3/20$ for compatible $L\geq126$ and $E_L(1,1)<51/400$ for compatible $L\geq84{,}645$.

**Quadratic rate (research proof).** A [separate argument](research/critical-field/second_order.md) gives $O_{m,\Delta}(L^{-2})$ for the same fixed positive excess and $\Delta>-1/2$. It also provides a lower enclosure from a finite box with empty boundary bridges. This improvement is outside Lean and its constants are too large for a useful numerical comparison at present.

### Stronger one-excess bound (computer-assisted)

Optimizing four amplitudes in the [dressed packet](research/pair-response/README.md) gives $W(1)\le\varepsilon(1,1)<0.12609228080457$. In the field convention $h_{\rm lower}=3-W(1)$ this puts the lower critical field above $2.87390771919543$. Four calculations test binding with different choices of weights and geometry.

* [Moving midpoint](research/pair-response/README.md) finds attractive local terms. Arbitrary superpositions of the allowed pairs stay at or above the optimized separated energy at every momentum.
* [Three-mark contact region](research/dressed-contact/README.md) allows the two excitations to exchange charge at short range and keeps the original packet weights. It proves equality with the separated infimum in each momentum fiber with $k_x^2+k_y^2-k_xk_y\le0.45$.
* [Four-mark contact](research/four-contact/README.md) includes all charge-two words through four marks in three columns and [occupied crossings between the clouds](research/overlap/README.md). The [full returns from occupied crossings](research/open-crossings/README.md) give equality with separation for $k_x^2+k_y^2-k_xk_y\le0.195$ even when either outer column can disappear. The crossing charge rules are still imposed separately. On arbitrary supports with at most four marks in total, a separate bound gives $H^{(2)}_{\le4}\succeq0.2768I$. [Unrestricted minimizing pairs](research/four-contact/fifth.md) must put more than 0.4332% of the probability above four marks in the limit.
* [Five-mark contact](research/five-contact/README.md) retains physical transitions on a subspace defined by two return maps. On all five-mark contact vectors, it bounds the couplings to occupied crossings at full strength and the other two at reduced strengths. For any positions the exact five-mark block has a lower bound of $0.409I$ plus $0.052$ per reference leaf.
* [Full product return](research/product-return/README.md) removes the condition on the product map. Only the unselected part of the four-to-five return remains constrained. A signed inequality tests any proposed negative direction at full physical strength. [Independent four-mark parents](research/independent-parents/README.md) of span at most one can also be retained with all their physical return amplitudes, including openings into a third column. The [joint calculation for one adjacency](research/adjacent-parents/README.md) also covers every two-column parent with exactly one marked edge, at every occupation. For [two adjacencies](research/two-adjacencies/README.md) and empty bridges, the bound includes full returns for 74 of 84 ordered count assignments. It pays 60.7% or 64.5% of the amplitude for the remaining profiles.

All four calculations use all 2,475,348 terms on each side at large separation. Each restricts how the clouds overlap. Unrestricted binding remains open.

The [2,475,348-row trial](research/dressed-packets/README.md) gives

$$
 W(1)\le\varepsilon(1,1)\le U_{\rm d}
 =\frac{394870147303365036853936299698747003}
 {3131596376311905945860369039775484002}
 <0.126092286443 .
$$

Two separated copies at the off-axis test point cost less than 0.252247127 with only ten total marks. The calculation uses the plane limit.

The earlier [expanded 1,765,390-row trial](research/expanded-packet/README.md) gives

$$
 W(1)\leq\varepsilon(1,1)<U_*=
 \frac{158005315187393265766}{1250000000057496319383}
 \approx 0.1264042521441004.
$$

The unmodified packet gives $E_L(1,1)\leq U_*$ for compatible $L\geq 12$. At $L=9$ some translates coincide. Including their signed contributions gives $E_9(1,1)<0.12640428$. A small reweighting proves the strict inequality for the plane limit.

The [previous corrected trial](research/corrected-packets/README.md) gave $U\approx 0.12734567168833734$ for all compatible $L\geq 9$. Two widely separated packets with at most [nine marked centers in total](research/expanded-packet/README.md#why-the-previous-threshold-fails-by-nine-marks) already have energy below $2U$ for a neighborhood of momenta. Their energy at the tested off-axis point exceeds $2U_*$. The example rules out using the old threshold to prove nonbinding at all cutoffs. Whether the two excitations bind remains open.

These calculations are outside the v0.2.0 Lean proofs. To reproduce them, run

```sh
bash research/dressed-packets/run.sh
bash research/expanded-packet/run.sh
bash research/corrected-packets/run.sh
```

### Two-excess interaction at equal cutoffs (computer-assisted)

With at most two or three marked centers in total, [the interacting energy lies below the separated spectrum](research/matched-cutoffs/README.md) at every momentum. At three marks the separated threshold exceeds 0.55214948525476. Contact gives energy below 0.541753 everywhere and below 0.5406191 in a rectangle including the previously tested off-axis point.

At **four total marks** the separated threshold is at least 0.428 at every momentum. The [interacting trial](research/matched-cutoffs/four/contact4.md) gives a discrete level below separation whenever $k_x^2+k_y^2-k_xk_y\le0.221$. At the off-axis test point, the energy is below 0.416611 and the gap exceeds 0.011389.

At **five total marks** the essential threshold lies in $[0.286752,0.341332)$ at the off-axis point. The selected contact trial costs more than 0.355250 there. [The failed comparison](research/matched-cutoffs/five/README.md) excludes those amplitudes. Whether a different state binds remains open. A six-mark contact trial costs less than 0.341650 at that point.

The cutoff can favor two nearby excitations because they share a bridge. The [limit argument](research/matched-cutoffs/separation.md#removing-the-cutoff) explains why a finite-cutoff gap alone cannot settle binding in the full model. These results are outside the Lean proofs. Reproduce the checks with

```sh
bash research/matched-cutoffs/run.sh
bash research/matched-cutoffs/four/run.sh
bash research/matched-cutoffs/five/verify_exterior.sh
bash research/matched-cutoffs/five/run-contact56.sh
```

### Mechanism at the lower critical field

The [unrestricted analysis](research/critical-field/README.md) gives $W(1)=\inf_{r\ge1}\varepsilon(r,1)/r$. A strict improvement over one excess would force [isolated bound excitations](research/critical-field/breakup.md) below all breakup channels at some finite charges. A separate [19-spin inequality](research/critical-field/overlap.md) bounds the jump by $49/225$ of saturation. The [intermediate magnetization interval](research/critical-field/window.md) includes $2.867\le h\le 2.873$. These results are outside Lean.

Run the local matrix checks with

```sh
bash research/critical-field/run.sh
```

## Where to inspect the proof

| Question | Lean entry point |
| --- | --- |
| What are the periodic and plane infima? | [Physical.lean](physics/Kagome/Endpoint/Physical.lean) |
| How can entangled cells be separated without increasing the cost? | [CellEnergy.split](physics/Kagome/Endpoint/CellEnergy.lean) |
| What are the quantifiers in the rate theorem? | [fixed_excess_rate](physics/Kagome/Endpoint/TwoSided.lean) |
| How are signed rows turned into a physical spin state? | [Tile.realize](physics/Kagome/Endpoint/Realize.lean) and [Tile.energy_exact](physics/Kagome/Endpoint/TileEnergy.lean) |
| Where are the two upper bounds proved? | [triangle_upper](physics/TriangleProof.lean) and [mobile_upper](physics/MobileProof.lean) |

**Proof dependencies.** All four uses of `native_decide` have been removed. The [final certificate audit](records/kernel/FinalCheck.log) and [physics audit](records/kernel/full-physics.log) report only standard Lean axioms. The [proof interface](KERNEL.md#change-in-the-proof-interface) states the exact row and column properties used by the physical argument. The direct program's execution trace is tested separately.

## Check the repository

For a quick check with Python 3.10 or newer, run from the repository root

```sh
python3 -B verify.py
```

This checks the pinned files, 3,477 module records, saved axiom reports, input rows, exact quotients and cutoffs. The separate [parallel replay instructions](KERNEL.md#parallel-verification) cover fresh Lean builds. A plain `lake build` builds the standalone core.

## Review

Development used AI assistance. Independent review is welcome, particularly of the match between spin conventions and the physical model, the cell transfer across a periodic seam, and the two numerical evaluations. Please include the commit, Lean declaration or failing command and relevant output in an issue. No priority claim is made.
