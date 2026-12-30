# A sharper bound for the exceptional lines

This note proves [the soft line inequality (2)](README.md#a-soft-count-of-occupied-lines) with $C=2^{44}\Gamma$. The previous conservative version needs only the expected defect count. Here we separate the sources of that count and use the width of the neighborhoods in the counting theorem. All constants are checked in [check.py](check.py). The deduction itself is outside Lean.

## Retaining the counting inputs

Take the same normalized finite plane test of charge one embedded in sufficiently large color-compatible square tori. Denote its energy by $E$. Use the [physical estimates](https://github.com/DiscreteAlias/kagome-plateau/blob/134660152fe7447650a9f17acf45048b853a271c/lean/Kagome/Quantum/Bulk.lean) at unit exchange. The quantity `Spin.weight` is exactly $E$ here. Indeed [faceWeight](https://github.com/DiscreteAlias/kagome-plateau/blob/134660152fe7447650a9f17acf45048b853a271c/lean/Kagome/Spin/Kernel.lean) is half the squared norm of the sum of the three removals plus the three occupied-pair probabilities. Each triangle is counted once on the torus. No comparison with another anisotropy is needed.

Take [the radii](https://github.com/DiscreteAlias/kagome-plateau/blob/134660152fe7447650a9f17acf45048b853a271c/lean/Kagome/Color/Scales.lean) $\tau=2^{20}$ and $R=\tau^5=2^{100}$. Let $f,z,i$ be the expected counts of `F`, `Z` and the disk events in [the counting estimates](https://github.com/DiscreteAlias/kagome-plateau/blob/134660152fe7447650a9f17acf45048b853a271c/lean/Kagome/Cover/Counting.lean). The [estimate fields](https://github.com/DiscreteAlias/kagome-plateau/blob/134660152fe7447650a9f17acf45048b853a271c/lean/Kagome/Closing.lean) give
$$
 i\le \Gamma E,\qquad
 z\le(f+z)2^{-100}+2^{18}E,\qquad
 f 2^{-52}-2^{21}z-2^{11}i\le-6 .
$$
Keep the two energy coefficients separate to obtain
$$
 z\le 2^{-99} f+2^{19}E,\qquad
 f\le \frac{2^{63}\Gamma+2^{92}}{1-2^{-26}} E. \tag{1}
$$
For numerical comparison use $\Gamma\ge2^{200}$. Indeed the [projection factor](https://github.com/DiscreteAlias/kagome-plateau/blob/134660152fe7447650a9f17acf45048b853a271c/lean/Kagome/Projection/Family.lean) is $\max(1,2L^2/g_L)$ with $L=6R$ and the [positive disk gap](../disk-gap/README.md) satisfies $g_L\le3$. On the one-particle sector each face term is the three-by-three all-ones matrix divided by two on its edges. The sum is nonzero and has maximum row sum at most three since each edge lies on at most two faces.

## Exceptional vertices at a smaller radius

Use the [definitions of F and Z](https://github.com/DiscreteAlias/kagome-plateau/blob/134660152fe7447650a9f17acf45048b853a271c/lean/Kagome/Color/Holes.lean), [sets](https://github.com/DiscreteAlias/kagome-plateau/blob/134660152fe7447650a9f17acf45048b853a271c/lean/Kagome/Color/Support.lean) and [events](https://github.com/DiscreteAlias/kagome-plateau/blob/134660152fe7447650a9f17acf45048b853a271c/lean/Kagome/Color/Events.lean). Thus $F$ flags failure at $\tau$, and $Z$ counts a switch at $\tau$ and an ambiguity, the latter requiring failure at $3R$ together with two colors passing at $\tau/2$. Failure means that no color passes throughout the indicated ball. The [chosen color](https://github.com/DiscreteAlias/kagome-plateau/blob/134660152fe7447650a9f17acf45048b853a271c/lean/Kagome/Color/Choice.lean) passes at every radius where any color passes.

Call a vertex exceptional if it fails at $T=\tau/2+1$ or has $Z>0$. Adjacent nonexceptional vertices have the same chosen color. If the colors differ and both vertices pass at $\tau$, there is a switch. Otherwise a failing endpoint at $\tau$ also fails at $3R$. Both chosen colors pass at radius $T-1=\tau/2$ there by ball inclusion, so the endpoint has an ambiguity.

The same two consequences used in the [defect count along lines](README.md#counting-defects-along-lines) therefore hold with this exceptional set. A nonexceptional center with $D_x=1$ must have a nonexterior winner, since the chosen color passes at radius $T\ge2$. On a complete nonexceptional line the winning color is constant. If it differs from the exterior color then each untouched reference ring centered on the line must occupy an edge touching the given color. Those independent necessary conditions have probability one half each, so the probability of such a line tends to zero.

## Projecting the exceptional set

A target line within transverse distance 64 of a failure at $T$ contains at least
$$
 2(\tau-T-64)+1=\tau-129
$$
failures at $\tau$. These are the vertices reached by moving at most $\tau-T-64$ steps in either direction along the line after reaching it transversely. Each of their $\tau$-balls contains the original $T$-ball. Take the torus large enough for these vertices to be distinct. Charge one for each such target line, and one for each target line meeting $Z>0$. The expected sum is at most $f/(\tau-129)+z$.

For every remaining target line apply the same transverse-path charge as before. A path encountering $Z>0$ costs a total at most $2\sum_{r\ge1} r c^{-r}/\kappa$ per such exceptional vertex, summed over all starts and targets. If it encounters a failure at $T$ the same bound starts at $r=65$. The number of these failures is at most the number of failures at $\tau$. Taking the torus limit as before gives the estimate
$$
 \langle m_1(D)\rangle\le
 \left(\frac1{\tau-129}+\frac2\kappa\sum_{r\ge65}r c^{-r}\right)f
 +\left(1+\frac2\kappa\sum_{r\ge1}r c^{-r}\right) z
$$
where on the right one uses the uniform upper bounds (1) before passing to the limit. Substitute this into [the ring restoration](README.md#restoring-the-full-marks) for both axes. With $c=\sqrt{44}$ and $\kappa=44^2$ the result is $m\preceq2.01\cdot2^{44}\Gamma H$ as claimed.

## Unrestricted energy per excess

The same arithmetic improves the absolute floor as a function of $\Gamma$. In the [sector estimates](https://github.com/DiscreteAlias/kagome-plateau/blob/134660152fe7447650a9f17acf45048b853a271c/lean/Kagome/Cover/Counting.lean) the last counting inequality for positive excess $r$ has right side $-6r$ in place of $-6$. Eliminate $z$ without rounding, using $(1-2^{-100})z\le 2^{-100}f+2^{18}E$. This gives
$$
 6r+\left(2^{-52}-\frac{2^{21}}{2^{100}-1}\right)f
 \ \le\ \left(2^{11}\Gamma+\frac{2^{39}}{1-2^{-100}}\right)E .
$$
The coefficient of $f$ is positive. Embed finite plane tests in the tori and use the [pressure formula](../critical-field/pressure.md) to obtain
$$
 \boxed{\qquad e_1\ge W\ge
 \frac{6}{2^{11}\Gamma+2^{39}/(1-2^{-100})}.\qquad}
$$
This increases the numerical factor in the [previous comparison](../disk-gap/README.md#5-applying-the-periodic-comparison) by more than $10^9$ for the same $\Gamma$. The small disk gap still prevents a competitive estimate. Keeping the dependence on $\Gamma$ matters here, since rounding to the earlier tower of powers of two would hide the change.
