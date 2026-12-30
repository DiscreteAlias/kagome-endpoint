# Bounding the hole channel by counting occupied boxes

A [refinement using failure areas](exceptional.md) gives a stronger explicit increment and a [smaller exterior radius](../line-cuts/exterior.md) for the one-excess problem.

Take the Heisenberg point with exchange one, and write $e_r$ for the plane infimum at fixed excess $r$. Let $B=2^{96}\Gamma$ be the [coefficient of the defect bound](../critical-field/square_root.md#from-periodic-defects-to-a-diagonal-bound). We improve the [strict addition estimate](../strict-addition/README.md) at this point. Put
$$
 R_r=\left\lceil[9(27r+130)B]^4\right\rceil,\qquad
 L_r=R_r\exp(20000 B).
$$
For every positive integer $r$,
$$
 \boxed{\qquad e_r-e_{r-1}\ge \frac{1}{81000 B L_r^2}.\qquad} \tag{1}
$$

For fixed charge the logarithm of the reciprocal of this lower bound grows linearly in $B$. In the previous estimate it grew cubically. For one excess the bound with $r=2$ gives an improved gap to every breakup involving a hole and thus a sharper [exponential spatial error](#spatial-error). The constants are still extremely conservative. This argument is outside Lean.

The key is the cost of localizing a particle removal. A large region of another crystal can have very many marked centers. At long distances the cutoff only needs to count the occupied boxes once, even when many of their centers can move. We prove a first-moment estimate for these boxes and use the orthogonality of the incoming leaves to control the localization cost.

## How many boxes can be active?

Let $u$ be a unit lowest eigenvector in a finite principal matrix of charge $r$, with energy $\lambda\le27r+1$. We take such matrices with $\lambda\to e_r$. Put $R=R_r,L=L_r$ and tile the coarse plane by squares of $R$ by $R$ centers. Let $N_R(M)$ count squares containing a marked center. Use $N_R(D)$ for squares having a center whose ring count differs from one or which has an occupied incident bridge. The latter event $D_i$ is diagonal in both occupation and ring coordinates. We claim
$$
 \langle N_R(M)\rangle \le 91 B\lambda. \tag{2}
$$

Use the [third moment estimate](../critical-field/second_order.md#uniform-moment-bound) on the plane with $\alpha=\beta=(4+3\sqrt7 B)^{-1}$. Since $\beta^{-1}\le9B$, it gives $\langle D^2\rangle\le\langle M^2\rangle\le R$ by Hölder, where $M,D$ count centers.

Embed the finite vector in larger and larger compatible square tori. The [defect argument](../critical-field/square_root.md#from-periodic-defects-to-a-diagonal-bound) gives $\mathbb E d\le B\lambda$ and $B\lambda\ge 1$ using the signed term for $r>0$. Here $d$ counts defective fine vertices on measurement in the occupation basis. Except on an event of probability tending to zero, a defect-free fine coordinate line has winning color zero.

Off that exceptional event, if $d\le R$, every center with $D_i=1$ is within fine horizontal distance $d$ of a defect. Indeed a clean such center has nonzero winner. If the horizontal segment of $d+1$ vertices starting there is clean, they have the same nonzero winner. Each of the $d+1$ vertical lines through them must contain a defect, which is impossible. A horizontal fine displacement of at most $R$ changes both real coarse coordinates by at most $R$, using $(a,b)\mapsto(a-b,a+2b)$. Each defect can therefore account for at most nine occupied squares. The torus may be chosen large enough to avoid wraparound on the finite support enlarged by $R$.

On $d>R$ use $N_R(D)\le D$, so by Cauchy–Schwarz and Markov its contribution is at most $\sqrt{R\,B\lambda/R}\le B\lambda$. The exceptional event costs $o(1)$ for fixed $u$. Taking the limit gives $\langle N_R(D)\rangle\le10B\lambda$. Only quantities diagonal in physical occupation coordinates were used in this counting argument.

To restore the other marks, in each box split the centers into three independent sets in the coarse triangular graph. Multiply the local inequality $M_i\preceq4H_i+3D_i$ by the reciprocal of one plus the number of other marks in its set in the box. The multiplier commutes with that actor's star $H_i$ since it omits all neighbors. The left hand side sums to the number of nonempty sets, which dominates $N_R(M)$. The weighted $D_i$ sum is at most $3N_R(D)$ before multiplying by three. Thus $N_R(M)\preceq4H+9N_R(D)$, proving (2) since $B\ge 4$.

## Smooth distance to a removal site

For a cell $z$ and nonempty marked set $S$ put
$$
 X_z(S)=-\log_{44}\sum_{x\in S}44^{-\|z-x\|_\infty},\qquad
 d_z=\operatorname{dist}_\infty(z,S).
$$
Then $X_z\le d_z$, and $X_z\ge d_z/2$ if $d_z\ge4$. For the latter, at distance $j$ there are at most $8j$ centers for $j\ge1$. Summing the geometric series bounds the sum by $9(d_z+1)44^{-d_z}\le 44^{-d_z/2}$ for $d_z\ge4$.

As in the [incoming leaf estimate](../strict-addition/grid.md#orthogonal-incoming-leaf-projections), group each opening $S\to S'=S\cup\{x+h\}$ at actor $x$ in direction $h$ into a block $A$ and count the pair with its adjoint once. We use the plane with actual positions. Then $|\Delta X_z|<2$ and for any finite vector $v$
$$
 \sum_{\rm openings} |\langle v_{S'},A v_S\rangle|\,|\Delta X_z|^2
 \le 1.8\|v\|^2. \tag{3}
$$
In that proof use the score $-\|z-x\|_\infty$ in place of the linear coordinate. Adjacent scores differ by at most one, so the ratio $c$ of new to actor weights is at most 44, and the change in $X_z$ is bounded by $\log_{44}45$. All six outward factors can now have the worst value $G(\log44)$ from that proof. The bound is $\sqrt3\,G(\log44)/\log^2(44)\le\sqrt3(1.025)<1.8$. The incoming projections at a given new endpoint are still orthogonal.

Take $a=\log(L/R)$ with natural logarithms, and use
$$
 f_z=\left(1-\frac{\log(\max(R,X_z)/R)}{a}\right)_+,\qquad
 w_z=\frac{\mathbf1_{\{X_z\le L+2\}}}{\max(R,X_z)} .
$$
On an opening the squared change in $f_z$ is at most
$$
 a^{-2}w_z(S)w_z(S')|\Delta X_z|^2.
$$
Indeed if the cutoff changes both arguments are below $L+2$. Clamp the arguments below at $R$, use $|\log u-\log v|^2\le |u-v|^2/(uv)$ by integrating $1/x$ and applying Cauchy–Schwarz, then use contraction under clamping.

For each support,
$$
 \sum_z f_z^2\le49L^2 N_R(M),\qquad
 \sum_z w_z^2\le 60a\,N_R(M). \tag{4}
$$
Only cells within $3L$ of an occupied box contribute. Charge each to the box containing a nearest mark. The number of cells within that enlargement of a box is at most $(R+6L)^2$. For the second sum, cells at distance at most $R$ from the box cost at most $9R^2/R^2$. At each integer distance $j>R$ there are at most $12j$ cells, with $w_z\le2/j$. Thus the cost per box is at most $9+48\log(3L/R)\le60a$.

## Applying particle removal

Use all $b_j f_z u$ for sites $j$ of cell $z$ as in the [grouped commutator proof](../strict-addition/README.md#the-grouped-commutator), with $b_j$ the hard-core removal. The same identities apply. Indeed $f_z=1$ within distance one of every mark and when $f_z$ changes both words have $z$ unmarked. Consequently the summed commutator contribution is $-\langle H_{2}\rangle\le-\lambda$, and the remaining term is the localization identity for the scalar multiplier $f_z$. It is essential to use the whole cell, including the six ring sites, before taking absolute values.

Within each opening the multiplier is constant on each of the two supports. By (3) applied to $v=w_z u$, the localization error summed over $z$ is at most
$$
 \frac{1.8}{a^2}\sum_z\|w_z u\|^2
 \le \frac{1.8\cdot60\cdot91B}{a}\lambda<\lambda/2 .
$$
The summed shifted numerator at $\lambda$ is thus at most $-\lambda/2$. The summed squared norm is at most $9\cdot49L^2\cdot91B\lambda$ by (4) and (2), since a cell has nine spins. At least one removal gives a nonzero trial at charge $r-1$ with cost below $\lambda-1/(81000 B L^2)$. Passing to the infimum gives (1).

## Spatial error

In the [one-excess exponential enclosure](../strict-addition/localization.md#a-uniform-exterior-bound) one may therefore use
$$
 \sigma=(81000 B L_2^2)^{-1}.
$$
The neutral floor $\beta$ exceeds this value. For example take $t$ the next even integer at least $\max(2(28/\beta)^2,108\pi^2/\sigma)$ and $D_0$ the next integer at least $\max(16t,\sqrt{8\cdot10^6 t^3/\sigma})$. These choices satisfy both exterior tests. One can use [the weighted constant 33](../strict-addition/grid.md#sharper-relative-localization). The logarithms of the resulting radius and inverse decay rate are $O(B)$ as bounds in the defect coefficient. This improves the guaranteed exponential regime but leaves its onset too far away to compare directly with the available trial energies.

Run `python3 -B research/sparse-removal/check.py` from the project root for the scalar checks and a finite geometric test.
