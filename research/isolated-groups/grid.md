# A periodic grid test for widely spread states

Fix $s=65536$, $T=s+1$ and $\delta=10^{-6}$. Use the [one-excess setup](README.md). In each coarse coordinate separately, cover the projection of the **entire** marked support $S$ by intervals of $d+1$ consecutive integers. Let $N(d)$ be the larger of the two minimum counts. The intervals can occur anywhere, independently for the two coordinates. For example, $N(64)\le2$ permits all four patches of a two-by-two array of side 65 with arbitrary gaps, and in particular any two such patches. There is no restriction on the charge or connectivity of a patch.

Suppose $A_s-E\ge\delta$ on a normalized finite principal eigenvector or a normalized momentum fiber eigenvector at energy $E$. Each row gives a strict upper bound on its indicated probability.

| $n$ | $d$ | $1/\eta$ | $k$ | $\Pr(N(d)\le n)$ below |
|---:|---:|---:|---:|---:|
| 1 | 32768 | 1055 | 6 | $3.46\cdot10^{-9}$ |
| 1 | 40960 | 1071 | 7 | $7.74\cdot10^{-6}$ |
| 2 | 64 | 1055 | 3 | $9.13\cdot10^{-10}$ |
| 2 | 4096 | 1062 | 6 | $4.15\cdot10^{-8}$ |
| 2 | 16384 | 1109 | 6 | $0.00365$ |
| 3 | 64 | 1079 | 4 | $1.152\cdot10^{-5}$ |
| 3 | 4096 | 1099 | 6 | $0.00047$ |
| 4 | 64 | 1109 | 4 | $0.000962$ |
| 5 | 64 | 1148 | 4 | $0.01131$ |
| 7 | 64 | 1278 | 4 | $0.1353$ |
| 10 | 64 | 1953 | 4 | $0.5745$ |
| 12 | 0 | linear | 2 | $0.8367$ |
| 13 | 0 | linear | 2 | $0.9823$ |

Also $\mathbb E N(d)$ exceeds $13.06,12.74,9.48,5.56$ for $d=0,64,1024,4096$ respectively. For instance, if the desired spatial error fails, every minimizing fiber eigenvector puts over $86.47\%$ of its mass outside every cover by seven squares of side 65, and over $16.33\%$ above twelve marks. An amplitude of at least $3.03\cdot10^{-5}$ against **one** unit probe supported on $N(64)\le2$ in one minimizing fiber would prove $A_s-e_1<10^{-6}$. Indeed the squared overlap would exceed the third row. Whether a minimizing eigenvector has such an overlap is open.

## Applying the cut

For an offset $z$ uniform modulo $T$ in two dimensions use
$$
 a_z(x)=\sum_{i=1}^2\sum_{j\in\mathbb Z}44^{-|x_i-z_i-jT|},\qquad
 X_z(S)=\log_{44}\sum_{x\in S}a_z(x),\quad Y_z=(-X_z)_+.
$$
Set $g_z=\sinh(\eta Y_z)$ for $0<\eta\le0.1$, or $g_z=Y_z$ in the linear case. A positive multiplier leaves both families of grid lines unmarked. Consecutive lines enclose $s$ allowed centers per coordinate. No occupied bridge joins different squares. By [regional number conservation and removal](../line-cuts/README.md#what-fits-between-the-cuts), in every joint charge sector one positive square costs at least $A_s$ and every other term is nonnegative. This holds for arbitrary entanglement.

Write $F=\mathbb E_z\|g_z\psi\|^2$. Let $\mathcal C$ denote the average over offsets of the sum over openings of the absolute block pairing times $|\Delta g_z|^2$, counting each opening once. The eigenvector identity and the [hyperbolic estimate](../filtered-windows/retention.md#hyperbolic-weight-on-the-actual-box) give
$$
 \delta F\le\mathcal C\le K(1+F),\qquad K=1.037\eta^2.
$$
Indeed each summand of $a_z$ has six neighbor ratios bounded by $44$ with sum at most $2(44+1+1/44)$, also on its line. The ratios for $a_z$ are convex combinations with the same weights for all steps. Thus $|\Delta X_z|\le\log_{44}(45)<1.01$ and the opening inequality there holds with factor $1.036$. Use $\cosh(\eta Y_z)\psi$ on the full space in that inequality. For the linear multiplier use $\psi$ directly and get $\delta F\le\mathcal C\le1.036$.

In a momentum fiber lift the eigenvector to orbits under $T\mathbb Z^2$, with the restricted Bloch character. Each original orbit splits into $T^2$ orbits. Use the translated phases and divide the amplitudes by $T$ to preserve norm. The original entrywise equation holds on all the resulting representatives. The multiplier is now periodic. A fixed offset on this enlarged fiber accounts for the uniform average over offsets on the original fiber. The regional inequality transfers by taking growing translation windows in the subgroup first on finite orbit sums. Since $a_z(x)\ge44^{-T/2}$ the multipliers are bounded. The [mark moment estimate](README.md#excluding-the-tested-words-and-passing-to-fibers) and absolute row bound $306M$ justify approximation and the entrywise identity. Incoming projections keep their orthogonality by lifting edges before summing over translations.

## How often the grid misses

On $N(d)\le n$ there are at most $n^2(d+1)^2$ marks. Choose an integer $k\ge1$ with $44^k\ge5n^2(d+1)^2$. For $u\ge0$ set $r=k+\lceil u\rceil$. The probability over offsets that all marks have distance at least $r$ from every line is at least
$$
 \left(1-\frac{n(d+2r-1)}T\right)_+^2 .
$$
Indeed each interval excludes at most $d+2r-1$ offsets in that coordinate, and the coordinates are independent. On this event $a_z(x)\le4\cdot44^{-r}/(1-44^{-T})<5\cdot44^{-r}$ on the support. Hence $Y_z>u$. With $h=(T/n-d-2k-1)_+/2$, the tail probability is at least $(2n/T)^2(h-u)_+^2$. Integration against the derivative of the squared multiplier gives
$$
 \mathbb E_z g_z^2\ \ge\ U=(2n/T)^2
 \begin{cases}
 \tfrac12\big[(\sinh(\eta h)/\eta)^2-h^2\big] &\text{hyperbolic},\\
 h^4/6 &\text{linear}.
 \end{cases}
$$
Consequently the probability bounds are rounded up from $K/((\delta-K)U)$ when $K<\delta$, or $1.036/(\delta U)$ in the linear case.

For the expectation take $k=7$ and $n=N(d)$ in the linear argument. When $h>0$, $n(d+1)\le T$ suffices for this choice of $k$. When $h=0$ the lower bound is trivial. The resulting function $(T-(d+15)n)_+^4/(24T^2 n^2)$ is convex decreasing on $n>0$, being the product of two nonnegative decreasing convex factors. By Jensen its value at $\mathbb E N(d)$ is at most $1.036/\delta$. This gives the stated lower bounds.

## Joint exterior estimates

Start with all four simultaneous deletions of the [isolated positive group test](README.md). Additionally delete the words with $N(d)\le n$ for **any** of the pairs listed below. Write $B$ for the plane infimum on the remaining words, separately for each row.
$$
 e_1\ge\min\{A_{65536}-10^{-6},B-\epsilon\}.
$$

| Additional $(n,d)$ | Upper bound on $\rho$ | $\epsilon$ |
|---|---:|---:|
| $(1,40960),(2,4096),(3,64)$ | $0.000101$ | $1.04\cdot10^{-10}$ |
| $(1,40960),(2,16384),(3,4096),(5,64)$ | $0.01552$ | $2.03\cdot10^{-8}$ |

In the deletion multiplier on finite principal minimizers, add $\mathbb E_z g_z^2/U$ **under** the square root for each grid test. On each newly deleted word one of these contributions is at least one. The expected contribution is at most the corresponding tabulated probability bound, and its opening cost $\mathcal C/U$ is at most $\delta$ times that bound. Use the same common refinement of the opening blocks as in the group test. Splitting by preserved labels does not increase the Cauchy–Schwarz estimate since the input pieces and the projected output pieces are orthogonal. Thus $\rho$ can be taken as the sum of the indicated probability bounds and $0.000081$. The normalized cost is at most $\delta\rho/(1-\sqrt\rho)^2$. Pass to the infimum as before.

Run `python3 -B research/isolated-groups/check.py` and `python3 -B research/isolated-groups/grid.py` for the rational checks. The proof is outside Lean.
