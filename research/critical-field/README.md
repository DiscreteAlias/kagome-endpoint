# What destroys the 7/9 plateau?

Consider the spin-1/2 nearest-neighbor kagome Heisenberg antiferromagnet at exchange one. The field decreases from saturation as $h=3-\mu$. Let $e_r$ be the infimum of the saturation cost of any finite change of the crystal carrying $r$ extra down spins. The lower critical field in the bulk energy-density sense is $h_c=3-W$. The one-excess cost there is $e_1-W$. Whether it is positive is **open**.

## Results without a mark cutoff

1. [Pressure and the lower field](pressure.md). The thermodynamic pressure exists and $W=\inf_{r\ge1} e_r/r=\lim_{r\to\infty} e_r/r$. The magnetization jump is twice the right derivative of pressure. A finite-box test with a boundary-size allowance recovers the jump exactly in the limit.
2. [Control of large disturbances](square_root.md). The cost controls the square root of the mark count, with an additional signed charge term. The exponent is sharp. A stretched-exponential error estimate relates mark compressions to unrestricted bottoms. The constants are too conservative to give useful numerical errors for the small cutoffs tested.
3. [Breakup and the binding test](breakup.md). In a fixed positive-charge momentum fiber the full essential threshold is the infimum over all two-region channels, including holes and nonempty neutral disturbances. If $W<e_1$, isolated bound excitations of finite charge must exist below the single-excess cost per particle, arbitrarily close in ratio to $W$. There may be no fixed charge attaining $W$.
4. [A restriction on the size of a jump](overlap.md). The downward jump in magnetization as a fraction of saturation is strictly smaller than $49/225$. This excludes a direct transition from $7/9$ to $5/9$ or lower. The proof uses a local inequality on 19 spins, with an integer check on smaller matrices.
5. [An interval of intermediate magnetization](window.md). For $2.867\le h\le2.873$, every ground state on the compatible square tori and every limiting ground-state magnetization lies strictly between $5/9$ and $7/9$, with uniform margins.
6. [What a competitive excitation needs](channels.md). Any trial costing at most $0.126405$ per excess must exploit both empty and doubly occupied rings coherently. Occupation confined to a fixed network with at most two allowed directions per center is insufficient. Explicit bounds quantify how much weight must leave such networks.
7. [Quadratic finite-size error](second_order.md). For fixed positive excess and $\Delta>-1/2$, both the torus bottom and a frozen-bridge box bottom differ from the plane limit by $O(L^{-2})$ in their respective side lengths. This gives a [finite test for a strict single-excess gap](second_order.md#a-finite-test-for-a-strict-gap), with very large constants.

[Strict increase and localization](../strict-addition/README.md) exclude all channels with a hole at a global minimum. In particular the one-excess minimum is spectrally isolated within a minimizing fiber, regardless of whether the remaining gap to the critical field is positive.

The single-excess comparison is a statement about a fixed change in total spin relative to the crystal. Inferring a dynamical response in a particular correlation function would also require matrix elements. A bound pair below two isolated excitations would establish $W<e_1$. Proving that pairs determine the edge would require controlling every higher charge as well.

## Verification status

These are research arguments and computer-assisted estimates outside the [existing Lean theorems](../../PROOFS.md). They use the [pinned periodic model](https://github.com/DiscreteAlias/kagome-plateau/tree/134660152fe7447650a9f17acf45048b853a271c), the [plane setup](../../physics/Kagome/Endpoint/Physical.lean), the [one-excess trial](../expanded-packet/README.md) and the [finite-cutoff separation proof](../matched-cutoffs/separation.md). The scripts check the local matrix inequalities and packet arithmetic in items 4 through 6. The analytic steps, including how the local inequalities are summed, require mathematical review.

On 64-bit Linux with Bash, Python 3.10 or newer, NumPy and SciPy, run from the repository root

```sh
bash research/critical-field/run.sh
```

[Reference output](replay.log). Assertions must be enabled. Numerical solvers supply candidates. The checks use integer products and explicit bounds on their sizes. To rebuild the compact trial's input table, also run `bash research/expanded-packet/run.sh`. Development used AI assistance. No priority claim is made.
