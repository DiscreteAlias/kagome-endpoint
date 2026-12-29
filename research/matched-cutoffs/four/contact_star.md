# Two lower bounds for one excess through three marked centers

Use $V,U,P_2,P_3,K_j$ as in [the two-mark estimates](two_price.md). Both inequalities hold as quadratic forms on the full one-excess space through three marks, without a momentum restriction or a connectedness assumption.

$$
\begin{aligned}
 K_3 &\succeq .214 V+.170 U+.1565 P_2+.047 P_3,\\
 K_3 &\succeq .258 V+.214 U+.1265 P_2-.790 P_3.
\end{aligned}
$$

They give the $(1,1)$ separated lower bound **.428** at four total marks. Use the last row of the small estimates, weakening its pair coefficient from .215 to .214. Then take $E=.428$, $\delta=.044$. The required pair prices are .156441 and .126442. The required triple prices are .046034 and −.791. All four are covered by the displayed bounds.

## Local matrices

The direct three-mark lower bound $4/25$ from [the direct star bound](direct.md) is an input. Work first with finitely supported amplitudes in the plane. A ring label is an orthogonal unnormalized state on the six hard-core bits. Use the six integer one-particle vectors in `init` of `contact_star.cpp`, starting with the alternating reference vector $r$. The zero-particle and higher occupations use individual bit masks. An occupied bridge is recorded at both ends and counted once. The marked centers are precisely those with a nonreference ring label or an occupied incident bridge. On a support of $m$ marks use every compatible occupation with $m+1$ particles on the marked rings and the occupied bridges.

For a word define its diagonal norm $D$ by $6^{3-m}$ times the product of the squared ring norms. This is one common normalization over the whole calculation, obtained by inserting copies of $r$ at every unmarked center and dividing out the surplus powers of six. All matrices $H$ below are **doubled** energy forms with this norm. The doubled triangle operator has diagonal $n^2$ at occupation $n$ and unit off-diagonal hopping between masks exchanging an occupied and a vacant bit. The C++ code applies it to adjacent ring bits $h,h+1$ and the outgoing bridge $h$, and takes inner products in the integer basis. Untouched factors contribute the input norm divided by the actor's squared ring norm. Any reference ring added to or removed from the marked support contributes six to this rule.

The actor cannot appear or disappear since the local action kills the alternating reference with an empty outgoing bridge and is symmetric. A changed bridge can add or remove only its opposite endpoint. Hence equal-mark diagonal blocks preserve the exact support. Each triple couples down only to its two-center subsets, called parents. An entirely isolated triple has no parent coupling. At fixed support the compressed matrix depends only on the internal neighboring edges and their side labels. No truncation in the distance to an isolated spectator is needed.

## A rigorous upper bound for each triple response

Let $s$ be the desired price on $P_3$. For each triple use its direct matrix $H_3$ and the coupling $C$ from the concatenated parent columns. Write

$$
 Q=H_3-2sD_3,\quad T=500Q,\quad N=10^{10}.
$$

Since $s\le .060$, the direct lemma implies $Q\succeq D_3/5\succeq I/5$. Eliminating the triple costs the parents $C^TQ^{-1}C$. A sparse floating-point solver proposes an integer $Y$ near $NQ^{-1}C$. Compute the exact residual $R=500NC-TY$. Then

$$
 NC^TQ^{-1}C=C^TY+
 \frac{Y^TR}{500N}+\frac{R^TQ^{-1}R}{500^2N}.
$$

The last two terms have combined operator norm bounded by

$$
 \frac{\|Y\|_F\|R\|_F}{500N}
 +\frac{5\|R\|_F^2}{500^2N}.
$$

Symmetrize $C^TY$, round to integers, and add to its diagonal an integer upper bound for this error plus the number of columns to cover rounding. The resulting $J$ satisfies $J\succeq NC^TQ^{-1}C$.

For each parent choose a matrix charge $G_i$, in millionths of the raw doubled form. A singular value decomposition of each off-diagonal block in normalized coordinates proposes how to split the cost between its two parents. The exact check is

$$
 (N/10^6)\operatorname{diag}(G_1,G_2,G_3)-J\succ0.
$$

It controls arbitrary simultaneous amplitudes across the three parents, with their complete common response. For a dimer plus a distant spectator the parent consisting of the dimer has zero coupling. Restrict this inequality to the other two parents. In particular no charge is paid by that dimer for having an arbitrary isolated spectator.

## Summing charges at pairs

Let $e=(1,0)$ and rotate by $R(x,y)=(-y,x+y)$, advancing ring and bridge bits by one. The three connected triples up to translation and rotation have vertices $0,e,z$ with $z=(0,1),(-1,1),(-1,0)$ respectively. Their rotational stabilizer sizes up to translation are $3,1,2$. For each physical triple average the charge inequalities over all maps from its template. For a fixed destination pair, enumerate each parent, the two orders of its endpoints and six rotations. When the rotated displacement agrees with the destination displacement, translation is forced. Divide by the stabilizer size. This counts every physical triple once even when rounded charges lack symmetry.

For a triple with just one internal edge take $z=(8,0)$ as a spectator. Its precise position is irrelevant. Starting with a nonadjacent pair, choose either center as the actor and add a neighbor that is not adjacent to the spectator. For each such extension average the two identifications of the template edge, with rotations differing by three steps. The source parent is respectively the first or second template endpoint together with its isolated spectator. This averaging keeps the accounting rotation covariant.

There are only four destination classes. Adjacent centers have eight extensions in all. For nonadjacent centers there are twelve directed choices before duplicates. At straight distance two there is one common neighbor, at angled distance two there are two, and beyond distance two there are none. The shared choices are counted only once by the connected templates. Every more distant pair sees exactly the same twelve one-edge extensions since the spectator location is irrelevant.

Rotation pullbacks in the ring basis are computed by dot products with the rotated bit columns, dividing each source row by its squared norm. Multiplying by twelve clears denominators. The pair pullbacks therefore carry a factor $144$ and the charge matrices a factor $144^2$. The checker verifies the norm and direct pair form by congruence for each identification. A rotation can introduce a sign on a reference ring. With the unmarked references inserted, this sign is constant on each fixed support and cancels in its diagonal charge. A common denominator for the rotated sums is $6\cdot144^2\cdot10^6$.

Subtract the corresponding triple charges and $2pD_2$ from every direct pair matrix, where $p$ is the desired $P_2$ coefficient. The checker proves positivity for each of the four results. Nonadjacent pairs cannot couple to singletons. For the adjacent pair let the remainder be $B$ and the coupling to its two endpoint singletons be $Z$. Choose two new endpoint charges $L_0,L_1$ and verify

$$
 \begin{pmatrix} B & Z^T\\ Z & \operatorname{diag}(L_0,L_1)\end{pmatrix}\succ0.
$$

Each singleton pays three rotations of each charge, once in each endpoint role. In the final order-15 test subtract these six charges from its raw singleton form and compare with $2\cdot36(vV+uU)$, since the singleton norm is $36I$. The two target pairs $(v,u)$ are given above. Adding all these inequalities proves the claim for arbitrary finitely supported vectors. The same bounds hold at every momentum by translating a finite fiber test across increasingly large boxes with its Bloch phases and taking the volume average. For each finite test the boundary fraction tends to zero.

## Replay and arithmetic

Run `direct.py` for the input lemma, then run

```sh
g++ -std=c++17 -O3 -fPIC -shared -ftrapv -D_GLIBCXX_ASSERTIONS contact_star.cpp -o cs.so
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B contact_star.py
```

NumPy and SciPy are required. Assertions must be enabled. The shared library path can be overridden with `STAR_LIB`. Floating-point work provides candidates only. Positive definiteness is checked by eliminating positive pivots, rounding the Schur update quotient toward zero and subtracting the new order from the remaining diagonal. Each entrywise rounding error is below one in magnitude, so the subtracted identity multiple dominates it by the row-sum bound. Thus each test proves the original matrix positive by backward induction.

The local ring dot products are at most 108 in magnitude and word norms at most $12^3$. Matrix entries after grouping are checked below $10^5$. Signed 64-bit residual and response products are checked by absolute row or column sums before multiplication. The residual squares and solution squares use fewer than $2^{24}$ terms below $2^{88}$, accumulated in 128 bits. The square-root bound uses Python integers. Each rotated charge entry is bounded by $576^2\cdot10^{10}$ before the averaging numerator of at most six, using checked column sums. The running totals are checked as well. The order-286 endpoint test uses entries with denominators cleared by the same common factor as above. The final singleton test uses only permutations of entries below $10^9$. Schur steps use entries below $2^{62}$ in magnitude with 128-bit products and checked narrowing.
