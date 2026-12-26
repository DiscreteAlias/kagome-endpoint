# Kagome plateau width and fixed-excess convergence

How much does it cost to add a fixed number of spin flips to the $7/9$ kagome crystal? This Lean 4.24.0 project constructs trial states for one additional flip and bounds how fast the fixed-excess energy approaches its infinite-plane limit.

[Proof guide](PROOFS.md) · [Full verification](PROOFS.md#reproduce) · [Lean audit output](records/v3/full-physics.log) · [Underlying model](https://github.com/DiscreteAlias/kagome-plateau/tree/134660152fe7447650a9f17acf45048b853a271c)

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

**Trust and review.** The general realization and the two-sided rate use only the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`. Each numerical witness also uses two [finite evaluations](evaluations) through `native_decide`, which adds `Lean.ofReduceBool` and `Lean.trustCompiler`. See the [audit summary](records/v3/audit.txt) and the [scope of the checks](PROOFS.md#what-the-axiom-audit-means).

## Check the repository

For a quick check with Python 3.10 or newer, run from the repository root

```sh
python3 -B verify.py
```

This checks file digests, the recorded Lean audits, the input rows, the exact quotients and packet cutoffs. It reads the saved displacement tables. To recompute those tables and build the Lean proofs, use the [full replay instructions](PROOFS.md#reproduce). A plain `lake build` only builds the standalone core. The physics modules depend on the pinned [kagome-plateau](https://github.com/DiscreteAlias/kagome-plateau/tree/134660152fe7447650a9f17acf45048b853a271c) sources and Mathlib.

## Review

Development used AI assistance. Independent review is welcome, particularly of the match between spin conventions and the physical model, the cell transfer across a periodic seam, and the two numerical evaluations. Please include the commit, Lean declaration or failing command and relevant output in an issue. No priority claim is made.
