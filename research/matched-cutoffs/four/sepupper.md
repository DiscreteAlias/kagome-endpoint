# A trial above the separated threshold at four marks

For total momentum $k$ set $q=k_x^2+k_y^2-k_xk_y$ in axial coordinates. The separated channel with one excess in each region satisfies

$$
 C_{4,1}(k)<0.4406+0.11 q.
$$

This upper bound helps locate the continuum edge. The proof that contact lies below it uses the separate [lower bound](contact_star.md).

## Two copies at fixed total momentum

In each region take momentum $(\pi,\pi)+k/2$. Their sum is $k$ modulo the reciprocal lattice. To use these phases in the common fiber, take an increasing square window of relative translations and normalize by the square root of its area. Every fixed shift contributes its phase times an overlap fraction tending to one. This works for finite lists of shapes. The [separation argument](../separation.md) transfers each finite test to arbitrarily large separations.

In one region use the singleton, all connected triples up to translation, and all their two-site subsets. Anchor each support by its lexicographically first point. This gives 21 distinct supports and 49,149 one-excess words in the integer basis of [the lower bound](contact_star.md). Omitted words have zero amplitude. The norm matrix is diagonal.

The direct matrix keeps its support. For every transition to a smaller support compute the actual subset before reanchoring. If its first point is $t=(x,y)$, reanchoring contributes the sign $(-1)^{x+y}$ and a phase with argument $k\cdot t/2$. Include every such entry from the larger support and supply the transpose. This handles distinct translated subsets landing on the same representative. In [sepupper.py](sepupper.py), `terms` groups the resulting real symmetric matrices $H_t$ by displacement, including all direct entries in $H_0$. The real part of the doubled cost is their sum weighted by $\cos(k\cdot t/2)$.

## Joint trial and integer comparisons

A numerical eigensolver proposes columns of an integer matrix $Z$ and an integer array $X$. Each column of $Z$ is supported on a single mark grade. The amplitude matrix on the two copies is $Z X Z^T$. The checker requires $X_{ij}=0$ whenever the two column grades sum to more than four. No product-state restriction is used.

Let $D$ be the one-region norm compressed by $Z$ and $M_t=Z^TH_tZ$. Write $\langle A,B\rangle$ for the sum of entrywise products. The norm and signed contributions to the doubled numerator are

$$
 d=\langle X,DXD\rangle,\qquad
 a_t=\langle X,DXM_t+M_tXD\rangle.
$$

The imaginary part is antisymmetric on the real amplitudes. Since $(k\cdot t)^2\le (4/3)q(x^2+xy+y^2)$, the cosine lies between $1-q(x^2+xy+y^2)/6$ and 1. Put $N=\sum_t a_t$ and $B=\sum_t\max(0,-a_t)(x^2+xy+y^2)$. The quotient is bounded above by $(N+q B/6)/(2d)$. The checker verifies $d>0$, $10000N<8812d$ and $25 B<33d$.

To check the integer compression of each symmetric local matrix, bound its absolute row sums by $n$ and the squared Euclidean column norms of $Z$ by $b$. Each partial dot product has magnitude at most $nb$ by Cauchy–Schwarz. The code checks $nb<2^{62}$ and $n<10^6$. The entries of $Z$ have magnitude at most $2^{21}$ on 49,149 rows. Thus the norm bound and the preliminary matrix-vector products also fit signed 64-bit integers. Contractions with $X$ use arbitrary-precision integers. The proposal need not minimize the energy.
