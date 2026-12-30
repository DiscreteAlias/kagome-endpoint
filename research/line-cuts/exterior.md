# A direct radius for the exterior spectral estimate

Use the [sampled-strip estimate](windows.md) in the relative-diameter problem at one excess, without splitting off high mark counts. Here $K=2^{25}\Gamma$ and $\beta$ is the [neutral lower bound](../critical-field/square_root.md) on nonempty configurations. We use any
$$
 0<\sigma\le\min(\beta,e_2-e_1),\qquad e_1+\sigma\le0.1261.
$$
For example, use $\sigma=(2^{35}\Gamma(L'_2)^2)^{-1}$ from the [improved addition estimate](../sparse-removal/exceptional.md). It is smaller than $\beta=(4+3\sqrt7\,2^{96}\Gamma)^{-1}$ and the [dressed packet](../dressed-packets/README.md) leaves room for it. The proof below is outside Lean.

## Cutting the exterior itself

For every integer $s\ge2^{45}\Gamma$ the compression to words with $\operatorname{diam}_\infty S\ge s$ satisfies, uniformly over momenta,
$$
 H_{\rm ext}(s)\ \succeq\
 \left[e_1+\sigma-3.57(K/s)^2\right]I. \tag{1}
$$

First take the lowest vector of **any finite principal matrix on such words in the plane**, with energy $\lambda$. If $\lambda>0.1261$, (1) already holds. Otherwise use the same multipliers $g_z$ and width as in the [fixed-square calculation](windows.md#retained-mass-and-the-optimized-width). The mass estimate uses only $\lambda\le0.1261$. Its opening bound uses the eigenvector identity within this principal matrix. The multiplier preserves the support condition.

Every retained word has marks in at least two different rectangles. Indeed one rectangle fits in a coarse square of side $s-3$. The [empty cuts](README.md#what-fits-between-the-cuts) give independent regional Hamiltonians. Each preserves the particle count and annihilates its all-reference vector. Thus one may also split by which regions are nonempty, meaning orthogonal to that vector. The lower comparison on each joint block is valid even if the diameter constraint does not factor, since we can drop that constraint after cutting.

If a region has excess at least two, its energy is at least $e_2$ by extension to the plane and monotonicity. Otherwise choose one region with excess one, costing at least $e_1$. Such a region exists since the total excess is one. The other nonempty regions have total excess zero. They cost at least $\beta$ in sum by the [signed square-root estimate](../critical-field/square_root.md), which adds with the signed charges before the latter cancel. Equivalently, separate the remaining finite rectangles far apart in the plane to form a nonempty neutral test. Hence the cut vector costs at least $e_1+\sigma$ per squared norm. The same average over offsets proves (1) with $\lambda$ on the left. The variational principle extends this to every finite exterior vector.

For a finite relative test in a momentum fiber, apply phased translations over growing squares. They preserve diameter and the boundary contribution tends to zero for that test. The estimate passes by form closure as in the [earlier exterior argument](../strict-addition/localization.md#a-uniform-exterior-bound), since there are only finitely many excluded translation orbits.

## Consequence for exponential convergence

Put
$$
 s_0=\left\lceil\max(2^{45}\Gamma,3K/\sqrt{\sigma})\right\rceil,
 \quad L=2s_0+8\log s_0,\quad
 \eta=\min(1/8,\sqrt{\sigma/(16\cdot33)}).
$$
Then $3.57(K/s_0)^2<\sigma/2$. A support of diameter less than $s_0$ has at most $s_0^2$ centers, so the [smooth diameter coordinate](../strict-addition/grid.md#sharper-relative-localization) satisfies $P\le L$ on it. Thus $H-e_1\succeq\sigma/2$ on $P>L$, as needed in the [weighted eigenvector argument](../strict-addition/localization.md#weighted-eigenvectors). With $A_D^{\rm rel}$ the minimum over momenta at diameter at most $D$ this yields
$$
 0\le A_D^{\rm rel}-e_1\le99\exp[-2\eta(D-9-L)].
$$
The [momentum mesh](../strict-addition/grid.md) adds at most $18/N^2$ on an $N$ by $N$ grid. The relative diameter still counts all mark numbers that fit. The new sufficient radius grows as $O(K/\sqrt{\sigma})$ for small $\sigma$, improving on the grade-dependent cut. The gap estimate is still too small to give useful onset sizes.

Run `python3 -B research/line-cuts/windows.py` for the scalar checks shared with the two companion notes.
