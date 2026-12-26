# Kagome plateau width and fixed-excess convergence

**Kernel verification update, 26 December 2026.** The [10,026-row triangle certificate](evaluations/PairsTriangle.lean) passed Lean 4.24.0 with the three standard axioms. The 600,000-row mobile certificate passed independent numerical checks. Its full Lean replay and the rebuilt physics audit remain open. See [the scope and reproduction guide](KERNEL.md) and [the final triangle report](research/logs/TriangleAudit.log). This verification branch leaves [v0.1.0](https://github.com/DiscreteAlias/kagome-endpoint/releases/tag/v0.1.0) unchanged.

The [parallel check](.github/workflows/kernel.yml) uses [the Lean proof driver](tools/parallel.py) and a fresh final import. Each of the 20 jobs in the first wave checks three entire mobile input blocks. The second wave handles grouped sums and the remaining permutations. A separate job builds the upstream dependencies for the physical estimates. See [Actions](https://github.com/DiscreteAlias/kagome-endpoint/actions/workflows/kernel.yml) for the current state of this run.

How much does it cost to add a fixed number of spin flips to the $7/9$ kagome crystal? This Lean 4.24.0 project constructs trial states for one additional flip and bounds how fast the fixed-excess energy approaches its infinite-plane limit.

[Proof guide](PROOFS.md) · [Full verification](PROOFS.md#reproduce) · [Triangle audit](research/logs/TriangleAudit.log) · [Underlying model](https://github.com/DiscreteAlias/kagome-plateau/tree/134660152fe7447650a9f17acf45048b853a271c)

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

## Where to inspect the proof

| Question | Lean entry point |
| --- | --- |
| What are the periodic and plane infima? | [Physical.lean](physics/Kagome/Endpoint/Physical.lean) |
| How can entangled cells be separated without increasing the cost? | [CellEnergy.split](physics/Kagome/Endpoint/CellEnergy.lean) |
| What are the quantifiers in the rate theorem? | [fixed_excess_rate](physics/Kagome/Endpoint/TwoSided.lean) |
| How are signed rows turned into a physical spin state? | [Tile.realize](physics/Kagome/Endpoint/Realize.lean) and [Tile.energy_exact](physics/Kagome/Endpoint/TileEnergy.lean) |
| Where are the two upper bounds proved? | [triangle_upper](physics/TriangleProof.lean) and [mobile_upper](physics/MobileProof.lean) |

**Trust and review.** Each of the four data-dependent proof modules now uses kernel certificates. The checked components report only the standard Lean axioms. See [the evidence and the explicitly open steps](KERNEL.md).

## Check the repository

For a quick check with Python 3.10 or newer, run from the repository root

```sh
python3 -B verify.py
```

This checks the pinned files, saved component reports, input rows, exact quotients and cutoffs. The separate [replay instructions](PROOFS.md#reproduce) cover fresh Lean builds. A plain `lake build` builds the standalone core.

## Review

Development used AI assistance. Independent review is welcome, particularly of the match between spin conventions and the physical model, the cell transfer across a periodic seam, and the two numerical evaluations. Please include the commit, Lean declaration or failing command and relevant output in an issue. No priority claim is made.
