# A spatial estimate from a ratio of compact masses

Work in the plane, at charge one and unit exchange, allowing any number of marks. Write $A_s=A_s(1)$ for the [frozen square minimum](../critical-field/pressure.md#finite-boxes-and-main-conclusions) at coarse side $s$. Let $B_d$ be the Rayleigh infimum over finite linear combinations of words of coarse maximum-norm diameter **at least** $d$. The exterior restriction is a principal compression. The following inequalities have no disk coefficient and no input breakup gap.

$$
\begin{aligned}
 e_1 &\ge\min\{ A_{4096}-0.0003,\ B_{64}-3.1\cdot10^{-25}\},\\
 e_1 &\ge\min\{ A_{65536}-10^{-6},\ B_{64}-3.8\cdot10^{-24}\}.
\end{aligned}                                                        \tag{1}
$$

The second entry of each minimum matters. $B_{64}$ is still infinite dimensional. The result isolates exactly how little compact mass would suffice to dispense with that entry. For example, if the second spatial error $A_{65536}-e_1$ exceeds $10^{-6}$, **every** sequence of normalized finite principal minimizers tending to $e_1$ must eventually have
$$
 p_{64}\ \le\ 3.1\cdot10^{-22} p_{65537},\qquad
 p_j=\Pr\{\operatorname{diam}_\infty S\le j\}.                       \tag{2}
$$
Here $S$ is the complete marked support in the [orthonormal ring basis](../matched-cutoffs/separation.md#model-and-operators). Neither the absolute position of this support nor the number of intervening empty cells is fixed. A converse **sufficient** test is that one such minimizing sequence has $p_{64}>3.1\cdot10^{-22}p_{65537}$ infinitely often. The corresponding factor for the first row is $5.9\cdot10^{-24}$ with $p_{4097}$ on the right. Overlap of a single variational trial with the compact sector does not establish this property of minimizers.

## A sufficient overlap in a single momentum fiber

For the second row of (1), there is a test on just **one** [minimizing fiber](../strict-addition/README.md). Take any unit eigenvector $\psi$ there at energy $e_1$. If some unit vector $v$ on words of diameter at most 64 in this fiber satisfies
$$
 |\langle v,\psi\rangle|\ \ge\ 1.77\cdot10^{-11},
$$
then $A_{65536}-e_1<10^{-6}$. No gap above the eigenvector is required for this implication. One possible probe uses the coefficients of the [2,475,348-row packet](../dressed-packets/README.md) with translation phases at the actual minimizing momentum. Its [input format](../expanded-packet/scatter.cpp) has $0\le x<8$ and $|y|<16$ for every token. Bridge endpoints enlarge each range by at most one on each side. Thus the diameter is at most 32. This gives no lower bound on its overlap and makes no assumption that the minimizing momentum is zero.

To prove the test, extend the eigenvector coefficients to all plane translates with their Bloch phases. This array need not be square summable on the plane. Its eigenvector equation holds on each individual word by testing the fiber equation on one orbit. Each row has only finitely many neighbors, and a finite nonempty support has no translation stabilizer. Fix just **one** square $Z$. The multiplier $g_Z$ below and the restriction to $Z^+$ give finite vectors. The localization identity for this square follows by testing the entrywise equation with $g_Z^2$ times the array. Every contributing edge has both endpoints in the enlarged square in the sense of marked support. In the norm sums, keeping $Z$ fixed and summing over translates of each orbit representative gives exactly the same multiplicities as summing over $Z$ for one representative. Thus (3) through (6) hold with $F$ the single-square weighted norm squared of this array and $p_j$ the mass of the indicated orbits in the normalized fiber. If the spatial error is at least $10^{-6}$ then $p_{64}\le 3.1\cdot10^{-22}p_{65537}\le 3.1\cdot10^{-22}$, which contradicts the overlap by Cauchy–Schwarz.

## Hyperbolic weight on the actual box

Take a normalized eigenvector $\psi$ of any finite principal matrix at charge one, with energy $E$. Use the orthonormal ring-and-bridge words, so all diagonal multipliers and diameter cuts preserve this finite subspace. For each translate $Z$ of a square of $s$ coarse centers per side, let $d_j(x)$ be the four signed coordinate distances from $x$ to the first excluded lines. For $Z=[1,s]^2$ these are $x_1,x_2,s+1-x_1,s+1-x_2$. Put $a_Z(x)=\sum_{j=1}^4 44^{-d_j(x)}$. Define
$$
 X_Z(S)=\log_{44}\sum_{x\in S}a_Z(x),\qquad
 Y_Z=(-X_Z)_+,\qquad g_Z=\sinh(\eta Y_Z),\qquad 0<\eta\le0.1 .
$$
Whenever $g_Z>0$ every marked center lies in $Z$. Every occupied bridge has both endpoints in $Z$. Thus $g_Z\psi$ is a test in the actual frozen square. Put $F=\sum_Z\|g_Z\psi\|^2$. We prove
$$
 (A_s-E)F\ \le\ 1.037\eta^2\big(F+(s+2)^2 p_{s+1}\big).             \tag{3}
$$
The sum is finite. It uses no projection estimate for the unbounded exterior.

For each $Z$ the [localization identity](../line-cuts/README.md#cost-of-varying-the-cutoff) bounds the shifted energy of $g_Z\psi$ by
$$
 \sum_{\rm openings}|\langle\psi_{S'},T_{x,h}\psi_S\rangle|\,
            |g_Z(S')-g_Z(S)|^2.
$$
An opening adds $y=x+h$ neighboring $x\in S$ to form $S'$. The adjoint is already included. Here $|\Delta X_Z|\le\log_{44}45<1.01$. For $a,b\ge0$ the identity
$$
 (\sinh a-\sinh b)^2
 =4\sinh^2((a-b)/2)\cosh^2((a+b)/2)
 \le4\sinh^2((a-b)/2)\cosh a\cosh b
$$
and contraction under clamping bound the squared multiplier difference by
$$
 \frac{\eta^2\,|\Delta X_Z|^2}{(1-0.0505^2/6)^2}
 \cosh(\eta Y_Z(S))\cosh(\eta Y_Z(S')) .
$$
Indeed $\sinh u/u\le1/(1-u^2/6)$ for $|u|\le0.0505$ by the series. Every contributing pair has **both** supports inside $Z^+$, the enlargement by one layer. Use $v_S={\bf1}_{S\subseteq Z^+}\cosh(\eta Y_Z(S))\psi_S$.

For completeness the [incoming orthogonality estimate](../strict-addition/grid.md#orthogonal-incoming-leaf-projections) gives
$$
 \sum_{\rm openings}|\langle v_{S'},T_{x,h}v_S\rangle|\,|\Delta X_Z|^2
 \le 1.036 \|v\|^2 .                                               \tag{4}
$$
Write $\ell=\log44$, $c=a_Z(y)/a_Z(x)$ and let $q_x$ be the fraction of the defining sum for $X_Z(S)$ due to $x$. The new endpoint's fraction on $S'$ is $q'_y=cq_x/(1+cq_x)$. For $\phi(t)=\log^2(1+t)\sqrt{1+t}$, the ratio $\phi(t)/t$ is increasing up to 44 by the cited derivative estimate. Thus
$$
 \frac{|\Delta X_Z|^2}{\sqrt{q_xq'_y}}
 =\frac{\sqrt c}{\ell^2}\frac{\phi(cq_x)}{cq_x}
 \le\frac{\sqrt c}{\ell^2}\frac{\phi(44)}{44}.
$$
At fixed $x$, $c$ is a convex combination of the four side ratios $44^{d_j(x)-d_j(x+h)}$ with weights independent of $h$. Each side sees two steps of each signed increment $-1,0,1$. Hence $c\le44$ and $\sum_h c=2(44+1+1/44)$ exactly, including at a corner. Apply Cauchy–Schwarz with factors $\sqrt{c q_x}$ on the input and $\sqrt{q'_y}$ on the output. The opening norm is at most $1/\sqrt2$. At each fixed larger support and new endpoint, incoming projections for distinct directions are orthogonal, since the new ring is in the alternating mode with a single incident occupied bridge in the specified direction. Summing the fractions on the two sides gives the factor
$$
 \sqrt{44+1+1/44}\,\frac{\phi(44)}{44\ell^2}<1.036 .
$$
After the hyperbolic correction it is below $1.037$. Now $\cosh^2=1+\sinh^2$. A nonempty support fits in at most $(s+2)^2$ enlarged squares and fits in none at diameter above $s+1$. Sum (4) with the multiplier estimate to obtain (3).

## Compact mass and the exterior alternative

Choose integers $d\ge1$, $r\ge0$, $k\ge0$ with $s>d+2r$, $44^k\ge4(d+1)^2$ and $w=r+1-k>0$. Each support of diameter at most $d$ fits with margin $r$ in at least $(s-d-2r)^2$ translates. It has at most $(d+1)^2$ marks, so $Y_Z\ge w$ there. Hence
$$
 F\ge(s-d-2r)^2\sinh^2(\eta w)\,p_d .
$$
In particular, for $p_d>0$ we have the direct spatial estimate
$$
 A_s-E\le1.037\eta^2\left(1+
 \frac{(s+2)^2 p_{s+1}}{(s-d-2r)^2\sinh^2(\eta w)\,p_d}\right).    \tag{5}
$$
To compensate a small mass ratio one need only increase $\eta w$ logarithmically. Fix a threshold $\delta>K=1.037\eta^2$. If $A_s-E\ge\delta$ then, including $p_d=0$,
$$
 p_d\le q\,p_{s+1},\qquad q=\frac{K}{\delta-K}\,\frac{(s+2)^2}{(s-d-2r)^2\sinh^2(\eta w)}. \tag{6}
$$

Suppose $q<1$. Cut $\psi$ at diameter $d$ and keep the exterior part. Only openings from diameter $d-1$ to $d$ cross the cut. There are at most $8d$ outgoing choices per smaller support, since an extreme line has at most $d$ centers and at most two steps per center increase the range in its outward direction. At the larger support the new endpoint must be the unique point on at least one extreme line. There are at most four choices of that endpoint. For each endpoint the incoming projections for different directions are orthogonal. Thus the cross block has norm at most $\sqrt{8d\cdot4/2}=4\sqrt d$. The product of the norms on the two boundary shells is at most $p_d/2$. Taking the exterior part of the eigenvector equation, whose exterior squared norm is $1-p_{d-1}$, gives
$$
 B_d-E\le \frac{2\sqrt d\,p_d}{1-p_{d-1}}\le \frac{2\sqrt d\,q}{1-q}.
$$
A gradual cut improves this last error. With the thresholds $\delta$ in (1), take the following parameters.

| $s$ | $d$ | $r$ | $k$ | $\eta$ | upper bound on $q$ |
|---:|---:|---:|---:|---:|---:|
| 4096 | 64 | 1956 | 3 | $1/60$ | $5.9\cdot10^{-24}$ |
| 65536 | 64 | 31700 | 3 | $1/1035$ | $3.1\cdot10^{-22}$ |

For the same $r,k,\eta$ we can apply (6) at $d=128$, since $4\cdot129^2<44^3$. Then
$$
 p_{128}\le q'=q_{64}\left(\frac{s-64-2r}{s-128-2r}\right)^2<1,
$$
where $q_{64}$ is the ratio in (6) at $d=64$. In the eigenvector equation use the scalar cutoff $\min(1,\max(0,(D-63)/65))$ on diameter $D$. This vector has diameter at least 64 on every surviving word and squared norm at least $1-q'$. In the localization identity the only nonzero squared differences are $1/65^2$ between shells $j-1$ and $j$ for $64\le j\le128$. Their cross norms are at most $4\sqrt{128}<48$ by the same count. The sum of the products of consecutive shell norms is at most $p_{128}$ by $2ab\le a^2+b^2$. Thus
$$
 B_{64}-E\le\frac{48q'}{65^2(1-q')}.
$$
If the hypothesis for (6) fails, $E>A_s-\delta$ already. Take finite principal minima approaching $e_1$ in this dichotomy. Finite word tests form the defining core, proving (1).

Run `python3 -B research/filtered-windows/retention.py` from the repository root for the rational checks. This research proof is outside Lean. The unrestricted value of $B_{64}$ and the compact ratio for minimizing states are open.
