# Retaining one isolated positive group

For the unrestricted one-excess problem at unit exchange, the [compact mass test](../filtered-windows/retention.md) can look for a **single positive group** in a word. The whole word may have arbitrarily large diameter, arbitrary spectators and any number of marks. Negative and neutral groups are allowed. This gives a smaller exterior space to check. It leaves the minimizing mass and the unrestricted energy open. The argument is outside Lean.

Use the [orthonormal ring and bridge words](../matched-cutoffs/separation.md#model-and-operators) and coarse maximum-norm distances. Write $S$ for the marked support and $A_s$ for the frozen one-excess square minimum at side $s$. In each word link marks at distance at most $d$ and take connected components. Each occupied bridge lies in a single component. Count as follows.

* $N_d$ counts components of **positive excess** and diameter below $s$. Excess sums ring counts minus one per marked center, plus occupied bridges.
* $J_d$ counts those also of diameter at most $d$ and at distance at least $s$ from every other mark outside the component. The distance to the empty set is infinite.
* $L_s$ is the minimum number of $s$ by $s$ squares needed to cover $S$.

Let $E$ be the energy of a normalized eigenvector of a finite principal matrix, or of a normalized eigenvector in any momentum fiber. For each row, if $A_s-E\ge\delta$, its word probabilities satisfy the indicated bounds. A dash omits that test.
$$
 \boxed{\quad \mathbb E J_d\le p\,\mathbb E N_d,\qquad
            \mathbb E(J_d/L_s)\le q .\quad}                         \tag{1}
$$

| $s$ | $d$ | $\delta$ | $p$ | $q$ |
|---:|---:|---:|---:|---:|
| 4096 | 64 | $0.0003$ | $5.8\cdot10^{-23}$ | $5.2\cdot10^{-22}$ |
| 65536 | 64 | $10^{-6}$ | $3.5\cdot10^{-22}$ | $2.4\cdot10^{-20}$ |
| 65536 | 4096 | $10^{-6}$ | $4.1\cdot10^{-17}$ | $1.13\cdot10^{-18}$ |
| 65536 | 16384 | $10^{-6}$ | — | $1.4\cdot10^{-13}$ |
| 65536 | 32768 | $10^{-6}$ | — | $7.6\cdot10^{-7}$ |
| 65536 | 40960 | $10^{-6}$ | — | $0.0016$ |

For example take $s=65536$, $d=4096$. In **one** minimizing fiber, an overlap amplitude at least $1.07\cdot10^{-8}$ with a normalized probe supported on $J_d\ge1$, $L_s\le100$ implies $A_{65536}-e_1<10^{-6}$. Indeed the indicated mass would be at least the squared overlap, above $100q$. [Minimizing eigenvectors exist](../strict-addition/README.md). No such overlap is assumed.

There is an unconditional consequence of (1). Delete all words with $J_d\ge1$ and $L_s\le n$, and let $B(s,d,n)$ be the Rayleigh infimum over finite plane vectors on the remaining words. For $\rho=nq<1$,
$$
 \boxed{\quad e_1\ge\min\left\{A_s-\delta,\ B(s,d,n)-
                    \frac{\delta\rho}{(1-\sqrt\rho)^2}\right\} .\quad}       \tag{2}
$$
For $s=65536$ and $n=100$, the exterior deductions in (2) admit the following upper bounds.

| $d$ | Exterior deduction |
|---:|---:|
| 64 | $2.41\cdot10^{-24}$ |
| 4096 | $1.14\cdot10^{-22}$ |
| 16384 | $1.41\cdot10^{-17}$ |
| 32768 | $7.74\cdot10^{-11}$ |
| 40960 | $4.45\cdot10^{-7}$ |

For example, the exterior at $d=32768$ excludes every word of diameter at most 32768. It also excludes a positive group of that diameter at distance at least 65536 from up to 99 further groups of combined excess zero, each fitting one square. The exterior still contains extended disturbances and close interacting groups.

The deletions can also be taken together. At the same $s=65536$, use all pairs
$$
 (d,n)=(64,10^{14}), (4096,10^{12}), (16384,10^7), (32768,100).
$$
Delete a word if **any** pair deletes it. With the infimum $B_*$ on this smaller space,
$$
 e_1\ge\min\{A_{65536}-10^{-6}, B_*-8.3\cdot10^{-11}\}.
$$

A [periodic grid test](grid.md) also controls arbitrary groups with no separation or charge restrictions. It can be combined with these four deletions.

## Selecting a group without disturbing spectators

For a square $Z$ of side $s$, let $P_Z$ require positive excess on the rings in $Z$ and its internal bridges. Use $m=d$ for the count estimate with $p$, and $m=0$ for the normalized estimate with $q$. Let $C_Z$ be the inner band of thickness $m+1$ in $Z$, consisting of sites at distance at most $m+1$ from the complement. With the triangular distance $D(i,j)=\max(|i|,|j|,|i+j|)$ put
$$
 a_Z(x)=\sum_{u\in C_Z}44^{-D(x-u)},\quad
 X_Z(S)=\log_{44}\sum_{x\in S}a_Z(x),\quad
 G_Z(S)=\sinh(\eta(-X_Z(S))_+),\qquad 0<\eta\le0.1 .
$$
Use the diagonal multipliers $g_Z=h\,G_ZP_Z$ for a positive weight $h=h(S)$ fixed below. Their outputs have no mark in $C_Z$, hence no occupied crossing bridge. The interior has energy at least $A_s$ by [removal and the frozen boundary comparison](../line-cuts/README.md#what-fits-between-the-cuts). All exterior triangle terms are positive semidefinite.

Write $D_Z$ for the indicator that some positive $d$-component is wholly in $Z$ if $m=d$. If $m=0$ just require $Z$ to meet $S$. A transition that changes $P_Z$ requires an acting ring at the inner boundary, marked on both sides. Then $G_Z=0$ on both. For every opening with either $g_Z$ nonzero, $D_Z=1$ on **both** words. To see this, the smaller support avoids the band since addition only decreases $G_Z$. Since it has positive internal excess it meets $Z$, which already suffices when $m=0$. For $m=d$ the distance between its inside and outside marks is at least $d+2$. The new endpoint is a single step from its actor, leaving the two sides disconnected at range $d$. If it enters $Z$ from outside it has the reference ring and one bridge to the outside actor. Its contribution to the internal count relative to the crystal is zero. Consequently the positive internal excess still forces a positive component wholly in $Z$. This argument permits holes in the other components.

For $m=d$ a given component is contained in at most $s^2$ translates, so $\sum_Z D_Z\le s^2 N_d$. In both cases $\sum_Z D_Z$ is bounded by the number of squares meeting $S$. For integers $r>m$, $s>d+2r$, each group counted by $J_d$ fits in at least $(s-d-2r)^2$ translates with inner margin $r$. No such translate serves two of these groups. In those translates all marks have distance at least $t=r-m$ from $C_Z$, including the exterior marks by separation. The $D$-shell of radius $j\ge1$ has $6j$ sites. Therefore
$$
 \sum_{x\in S}a_Z(x)
 \le 4s(m+1)\sum_{j\ge t}6j\,44^{-j}
 \le 4s(m+1)\,7t\,44^{-t}.
$$
Choose $k$ with $44^k\ge 4s(m+1)\,7t$ and $w=t-k>0$. Pointwise,
$$
 \sum_Z g_Z^2\ \ge\ h^2 U J_d,\qquad
 U=(s-d-2r)^2\sinh^2(\eta w).                                          \tag{3}
$$

## Costs of the changing multipliers

First use a finite principal eigenvector on the plane. Put
$$
 F=\sum_Z\|g_Z\psi\|^2,\qquad M_0=\sum_Z\|h D_Z\psi\|^2.
$$
For any diagonal scalar $f$, the eigenvector identity for the shifted energy of $f\psi$ multiplies each paired off-diagonal entry by $-(f'-f)^2$, with the real part and each pair taken once. The $g_Z$ are invariant on transitions preserving the support. Write $\mathcal C$ for the sum over openings of the absolute block pairing times $\sum_Z(g'_Z-g_Z)^2$, with the following convention. In each opening from $S$ to $S'$ split both vectors according to the common tuple of $P_Z$ for squares meeting the larger support with either $G_Z$ nonzero. The opening preserves that tuple, which is finite, and the differences are scalar on each block. Other squares contribute zero because either $P_Z$ or $G_Z$ vanishes on both words. Take absolute values **after** pairing within each block. Thus
$$
 (A_s-E)F\le\mathcal C.
$$

We use the [opening inequality](../filtered-windows/retention.md#hyperbolic-weight-on-the-actual-box) for $X_Z$, and also for $X_u=\log_{44}\sum_{x\in S}44^{-D(x-u)}$ at a single site. For either scalar $X$ we have $0\le\Delta X\le1.01$ on additions, and
$$
 \sum_{\rm openings}|\langle v_{S'},T_{x,b}v_S\rangle|\,|\Delta X|^2
 \le1.036\|v\|^2 .                                                        \tag{4}
$$
Here $b$ is the opening direction. For one center $u$, the six ratios $44^{D(x-u)-D(x+b-u)}$ are at most 44 and sum to at most $2(44+1+1/44)$. On a noncorner shell point there are two inward, two level and two outward steps. At a corner there is one inward, two level and three outward, and at the center all are outward. Summing the profiles over $u$ makes each ratio a convex combination with weights independent of $b$. This gives the same constants as in the cited Cauchy–Schwarz calculation. The tuple splitting does not increase this bound. At each fixed opening, summing the squared norms of the input pieces restores the input norm. On the output this applies after the incoming leaf projection, diagonal in the words and commuting with the split. The six incoming projections at a fixed new endpoint are still orthogonal.

For $h=1$ and either band, the hyperbolic difference estimate gives
$$
 |\Delta G_Z|^2
 \le \frac{\eta^2}{(1-0.0505^2/6)^2}\,
       |\Delta X_Z|^2\sqrt{1+G_Z^2}\sqrt{1+(G_Z')^2}.
$$
Use (4) with $v=P_Z D_Z\sqrt{1+G_Z^2}\,\psi$ and sum over $Z$. The two-endpoint property of $D_Z$ gives
$$
 \mathcal C\le K(F+M_0),\qquad K=1.037\eta^2 .                             \tag{5}
$$
For $m=d$ and $A_s-E\ge\delta>K$, (3) and $M_0\le s^2\mathbb E N_d$ give the first assertion of (1) with $p$ rounded up from $s^2 K/[U(\delta-K)]$.

## Normalizing the number of windows

Use $m=0$, $\alpha=1/s$ and the weight
$$
 V(S)=\sum_{u\in\mathbb Z^2}\exp(\alpha X_u(S)),\qquad h=V^{-1/2}.
$$
Then
$$
 \sum_Z D_Z\le e V,\qquad V\le17s^2 L_s .                                  \tag{6}
$$
Indeed the central site of any square meeting $S$ has triangular distance at most $s$ from a mark. Choose the same central offset for every square. For the upper bound, use a minimum square cover, the triangle inequality and subadditivity of the power $\alpha/\log44<1$. Each square contributes at most
$$
 s^{2\alpha/\log44} e\sum_{u}\exp(-\alpha D(u))
 =s^{2\alpha/\log44}e\left(1+\frac{6}{(e^{\alpha/2}-e^{-\alpha/2})^2}\right)
 \le17 s^2
$$
for $s\ge4096$.

On each opening put $\theta_u=e^{\alpha X_u}/V$. Convexity of log-sum-exp or Jensen's inequality at the larger support yields
$$
 0\le\Delta\log V\le\alpha\sum_u\theta'_u\Delta X_u\le1.01\alpha .
$$
Moreover $\theta'_u/\theta_u\le e^{1.01\alpha}$. Thus
$$
 \frac{|\Delta h|^2}{hh'}=4\sinh^2(\Delta\log V/4)
 \le\frac{\alpha^2 e^{0.505\alpha}}{4(1-(0.2525\alpha)^2/6)^2}
 \sum_u\sqrt{\theta_u\theta'_u}\,|\Delta X_u|^2 .                            \tag{7}
$$
Here the weighted mean square dominates the squared mean.

For a contributing block write $G=G_Z$. Expand the product difference with the smaller of $G,G'$ multiplying $|\Delta h|$, obtaining
$$
 |\Delta(hG)|\le e^{0.2525\alpha}\sqrt{hh'}\,|\Delta G|
                       +\sqrt{GG'}\,|\Delta h|.
$$
Take the weighted Euclidean norm over openings, blocks and windows with the absolute pairings as weights. For the first summand repeat (5) on $h\psi$. For the second apply (7) and (4) with $v=\sqrt{\theta_u}\,g_Z\psi$ and sum over $u,Z$. Since $\sum_u\theta_u=1$, this gives
$$
 \sqrt{\mathcal C}\le e^{0.2525\alpha}
 \left(\sqrt{1.037}\eta\sqrt{F+M_0}
   +\frac{\sqrt{1.036}\alpha\sqrt F}{2(1-(0.2525\alpha)^2/6)}\right).
$$
Consequently (5) holds for this weight with $K=1.038(\eta+\alpha/2)^2$. From (3) and (6), $M_0\le e$ and $F\ge U\mathbb E(J_d/L_s)/(17s^2)$. This proves the second assertion of (1) with $q$ rounded up from $17e s^2 K/[U(\delta-K)]$.

## Excluding the tested words and passing to fibers

Assume $A_s-E\ge\delta$ and use the normalized weight. Set
$$
 \gamma=17s^2 n/U,\qquad
 f=\left(1-\sqrt{\gamma\sum_Z g_Z^2}\right)_+ .
$$
By (3) and (6), this vanishes on all words to be deleted in (2). Also $\gamma F\le nq=\rho$ and
$$
 \|f\psi\|\ge1-\sqrt\rho,\qquad
 \langle f\psi,(H-E)f\psi\rangle\le\gamma\mathcal C\le\delta\rho .
$$
The first estimate follows by the triangle inequality. For the second use the reverse triangle inequality on the vector of window weights in each common block and the scalar localization identity. Indeed $\mathcal C\le K(F+M_0)\le\delta e K/(\delta-K)$. When $A_s-E<\delta$, the first entry of the minimum in (2) suffices. Take finite principal minima approaching $e_1$ to prove (2).

For simultaneous deletions replace the expression under the square root in $f$ by $\sum_i\gamma_i\sum_Zg_{i,Z}^2$ over the requested pairs. Use their common block refinement. The norm and cost estimates then use $\rho=\sum_i n_i q_i$ in place of $nq$, since the squared norms and the bounds on squared differences add. The four pairs give $\rho<0.000081$.

For (1) in a momentum fiber one needs care because distant marks are unrestricted. First, a normalized eigenvector has finite second moment in mark count $M$. Use [the signed mark bound](../critical-field/square_root.md) $H\succeq\beta\sqrt M$ and the [grade localization identity](../strict-addition/README.md#setup-and-constants). For $a=1/4,1/2,3/4$ in turn, multiply by $b=\min(M,m)^a$ with integer $m$. This bounded multiplier preserves the form domain since it is constant outside finitely many grades on which the form is bounded. Successive differences are bounded by $a j^{a-1}$ starting at grade $j$. The norm of the crossing block is at most $27\sqrt{j(j+1)}$. Consequently
$$
 \beta\langle\sqrt M\,b^2\rangle
 \le E\langle M^{2a}\rangle+54a^2\langle M^{2a}\rangle .
$$
Indeed the summed error is at most $54a^2\sum_{j\ge1}j^{2a-1}\|\psi_j\|\|\psi_{j+1}\|$. The identity at finite $m$ follows from form approximation because only finitely many differences are nonzero. Start with $\langle\sqrt M\rangle\le E/\beta$ and increase $m$ at each step. No value of $\beta$ enters (1).

As in [the single-square argument](../filtered-windows/retention.md#a-sufficient-overlap-in-a-single-momentum-fiber), extend the coefficients by their Bloch phases and fix one square. The multiplier and the enlarged endpoint test $D_Z$ vanish unless a mark meets the square. Each orbit therefore contributes at most $s^2 M$ translates. The multipliers are bounded at fixed $s$ since a positive square contains a mark. Thus the weighted vectors have finite mark form $\sum M|v|^2$ by the second moment. The entrywise eigenvector identity can be paired with the square of the multiplier and summed absolutely. Indeed the absolute row bound is $306M$ and on the other side of a nonzero entry at least one mark meets the square enlarged by one layer. The same multiplicity bound with $s+2$ applies there. The regional lower comparison extends by approximation since $H\preceq27M$. Keeping the square fixed and summing over translates counts the same contributions as summing the windows on each representative. This proves (1) in the fiber as well.

## Parameters and checks

Use $1/\eta$ from the corresponding column. In the normalized calculation take $k=7$ throughout.

| $s$ | $d$ | $r$ | $k$ for count | Count | Normalized |
|---:|---:|---:|---:|---:|---:|
| 4096 | 64 | 1956 | 7 | 60 | 60 |
| 65536 | 64 | 31700 | 8 | 1035 | 1044 |
| 65536 | 4096 | 29675 | 9 | 1040 | 1045 |
| 65536 | 16384 | 23525 | — | — | 1051 |
| 65536 | 32768 | 15320 | — | — | 1064 |
| 65536 | 40960 | 11208 | — | — | 1080 |

Run `python3 -B research/isolated-groups/check.py` from the repository root. It checks the scalar inequalities with rational arithmetic and samples the shell and band geometry.
