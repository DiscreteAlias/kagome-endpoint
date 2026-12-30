# A bound on the largest possible jump

At the Heisenberg point a direct drop from $7/9$ to $5/9$ of saturation or lower at the lower critical field is impossible. In fact
$$
 0\le 2p'_+(W)<\frac{49}{225}<\frac29 .
$$
This leaves both continuity and smaller jumps open. Below is a local operator inequality for arbitrary states. The finite matrices have a [computer-assisted integer check](overlap.py) outside Lean.

Use $H,N,V,R=N-V/9$ and $p$ as in [the pressure argument](pressure.md). Define
$$
 t=2.849386,\quad u=0.126405,\quad a=0.98.
$$
All decimals here are exact. On sufficiently large compatible tori,
$$
 \boxed{\ tH-(1+tu)R+\frac{aV}{9}I\succeq0.\ } \tag{1}
$$

For example, any sector at or below $5/9$ saturation has $R\ge V/9$. Throughout $\mu\le0.1334$, (1) gives
$$
 (H-\mu R)/V\ \succeq\ \frac{1-a+t(u-0.1334)}{9t}I\ \succ 0.
$$
The crystal line is available at zero relative cost. The [one-excess packet](../expanded-packet/README.md) gives $W<u$. More generally, in a minimizing sector at $\mu=W+s$ for sufficiently small $s>0$, (1) implies
$$
 \frac{R}{V}\le\frac{a}{9(1+t(u-W-s))}.
$$
Since $p_L(W+s)-p_L(W)\le sR/V$, first take the thermodynamic limit and then $s\downarrow0$. This proves $2J\le 2a/[9(1+t(u-W))]<49/225$ for $J=p'_+(W)$. The normalized magnetization on the lower-field side tends to more than $7/9-49/225=14/25$. Also the constant $2$ multiplying $b$ in the [surface test](pressure.md#recovering-the-jump) can be reduced to $8/9$, since $J<1/9$ and $4((1+W)/9+(1-W)J)<8/9$.

## From two neighboring stars to the lattice

View physical spins as the edges of the fine triangular lattice. At **every** fine vertex $i$ use its six incident spins $r_j$ in cyclic order and the six outer spins $b_j$ spanning consecutive neighbors $j,j+1$ (indices modulo six). Write $S_i$ for the sum of the six triangle costs on $(r_j,r_{j+1},b_j)$ and
$$
 Q_i=\sum_j (n_{r_j}+n_{b_j}/2)-1.
$$
Each triangle is counted three times. Each spin is incident twice and outer twice. There are $V/3$ vertices, so $\sum_i S_i=3H$ and $\sum_i Q_i=3R$.

The stars at adjacent vertices overlap in exactly five spins. In cyclic indexing relative to the common edge $r_j$ these are
$$
 (r_j,r_{j-1},b_{j-1},r_{j+1},b_j).
$$
Changing to the neighboring center interchanges the ring and outer spins on each side, up to exchanging the two sides. Use a real symmetric, number-conserving operator $P$ on these spins, odd under $(1\,2)(3\,4)$ and even under $(1\,3)(2\,4)$ in zero-based indices. In `basis()` each unordered matrix entry and its mirror receive the same coefficient, their interchanged images receive its negative, and inconsistent orbits receive zero. The 30 coefficients in `prices` are in millionths. The two versions of $P$ at a shared edge cancel exactly.

Put $A_i=aI+tS_i-(1+tu)Q_i+\sum_{j=0}^5 P_{i,j}$. We check $A_i+A_{i'}\succ0$ for adjacent centers. Summing over all edges counts each $A_i$ six times and cancels the prices, yielding (1). No symmetry of the input state is used.

## Checking 19 spins using smaller integer matrices

For one star the checker builds the full occupation blocks of $A$. In $2S$ each triangle contributes its occupation squared on the diagonal and unit exchanges. The scalar denominator is $D=10^{12}$. At $\lambda=0.88$ an eigensolver proposes a rectangular factor $F$ with entries rounded to millionths. Each column has fixed occupation. Check
$$
 A-\lambda I+FF^*\succ0.
$$
For a neighboring pair, tensor each factor with the identity on the other seven private spins. Use the reflected cyclic order at the second center so the shared spins undergo just the indicated interchange. This is valid because $A$ itself is dihedrally invariant. The rounded factors need no symmetry. Call the resulting maps $L,R'$. It suffices to check
$$
 2\lambda I-[L\ R']^*[L\ R']\succ0
$$
since the two rectangular Gram products have the same nonzero eigenvalues. These two tests imply the desired pair bound. In particular they include all states entangled across the overlap.

In a total occupation sector the Gram matrix has identical diagonal blocks $B$ and identical cross blocks $C$. Left column $(i,v)$ means star mode $i$ and the other star's private occupation word $v$. For coordinates $F_i(x,s)$ on seven private and five shared spins,
$$
 B_{iv,jw}=\delta_{vw}\langle F_i,F_j\rangle,\qquad
 C_{iv,jw}=\sum_s F_i(w,s)F_j(v,\sigma s)
$$
where $\sigma$ interchanges ring and outer sites. Thus $C=C^T$ and it suffices to check $2\lambda I-B\pm C$. The checker visits all occupations 0 through 19. Sectors with no factor columns require no check. There are 51 proposed star columns in the reference run. The largest matrix for either sign has order 1,561.

For each required integer numerator $K$, `positive` proposes a rounded Cholesky factor $G$ and verifies that $4096K-GG^T$ is strictly diagonally dominant with positive diagonal. The check uses only integers after the proposals. Each input row in the 12-site linear combination has absolute coefficient sum below 200 with multipliers below $2D$. Factor entries have magnitude below $2\cdot10^6$ in integer units, with at most 4096 terms per dot product. In the final Gram check each row of $G$ has squared norm below $2^{61}$, checked with Python integers. Cauchy bounds all partial products. The checked entry, scaling and row-count bounds ensure the signed 64-bit residual and absolute row sums cannot overflow. A failed proposal would abort the replay.
