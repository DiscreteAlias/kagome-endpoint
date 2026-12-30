# Lower bounds for one excess and necessary mark weights

Can a finite calculation through a given number of marked centers be turned into a useful lower bound on the **unrestricted** cost $e_1$? The following results hold at unit exchange in the spin-$1/2$ kagome Heisenberg model. An improved numerical floor on $e_1$ and the sign of $e_1-W$ remain open.

* [Energy versus mark probabilities](opening.md). With no cutoff on the trial, energy at most $0.1261$ forces more than 4.02% of the mass above two marks. For sequences approaching $e_1$ the lower limit exceeds 11.67%. The calculation includes both ways a three-mark word can arise from two different parents. A [matrix refinement](../matrix-response/README.md) improves both bounds and also controls the probability above three marks.

* [A scalar Schur price fails at every cutoff](scalar.md). Even with the exact omitted operator, no single number on the last retained grade can pay for all returns while preserving positivity below the cut. This holds already at target zero, separately at each momentum. For instance, at five marks the low side requires a price below 0.757 while the high side requires more than 1.078077.
* [A separate price for every mask still fails at one mark](scalar.md#even-configuration-dependent-diagonal-prices-fail-at-one-mark). Two vectors with identical mask probabilities force a difference in price above $0.226$ at zero target.
* [How different must the matrix prices be?](spread.md) For three or more marks the obstruction survives arbitrary compact corrections to a scalar. At large cuts the necessary spread in essential spectrum exceeds a factor of eight. The two tests use coherent transitions among far-apart regions and a patch of a second crystal tapered in mark count.
* [Why bounded local charges cannot close the problem](local.md). Subtracting all coarse translates of a finite list of positive bounded-range operators while retaining a strictly positive floor must leave transitions across every fixed mark cut. Their norm grows at least linearly with the cut. The proof uses two product crystals and a directed path making a specified wave on the one-mark space. A separate version excludes diagonal prices in the physical occupation basis.

The Schur tests impose no restrictions on the allowed states inside either block. The last argument assumes bounded spatial range of the positive terms subtracted. None excludes a matrix estimate that depends on widely separated degrees of freedom. In particular the local argument does not apply directly to the [finite-cutoff prices](../matched-cutoffs/five/exterior.md), which inspect spectator information outside a fixed neighborhood.

## Verification

Run from the repository root with Bash, Python 3.10 or later, NumPy and SciPy.

```sh
bash research/lower-response/run.sh
```

The [reference run](replay.log) checks integer trial inequalities on up to 29 physical spins, rational comparisons at all cutoffs, small examples of the path and projection weights, and one- and two-mark opening matrices. Floating-point eigensolvers propose vectors. The inequalities are verified after rounding and integer projection. The arguments extending these calculations to the plane and to momentum fibers are analytic and require review. These results are outside Lean. Development used AI assistance.
