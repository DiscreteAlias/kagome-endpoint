# How different must the matrix prices be?

Use the [Schur test](scalar.md), allowing a bounded Hermitian operator $Z_t$ on the whole grade-$t$ space in place of the scalar price. The two requirements are

$$
 L-E\succeq P_t Z_t P_t,\qquad
 |\langle y,Cx\rangle|^2\le
 \langle x,Z_t x\rangle\langle y,(D-E)y\rangle,
 \qquad D-E\succeq0.
$$

Use $E\ge0$. Necessity at $E=0$ follows by monotonicity for positive prices. We require $Z_t\succeq0$. Denote its lower and upper essential spectral endpoints by $a_t,b_t$. These endpoints measure the spectrum left over after discarding finite-dimensional exceptions. The following tests hold on the plane and individually in every common-momentum fiber.

* For $t\ge3$, $a_t$ is at most the upper price in the scalar argument, and $b_t$ is at least its lower price. In particular even a scalar price with an arbitrary compact correction cannot suffice.
* For any such prices along $t\to\infty$,

$$
 \boxed{\displaystyle
 \limsup \frac{a_t}{t}\le \frac{2}{141},\qquad
 \liminf \frac{b_t}{t}\ge
 \frac{3.08-\sqrt{3.08^2-4\cdot0.966}}{6}
 >0.1181.}
$$

Thus for large $t$ a factor of eight between the top and bottom is insufficient, even after ignoring finite-dimensional exceptions. Momentum and target energy can change with $t$. At $E=0$ an admissible price is the positive quadratic form obtained by minimizing the low energy at fixed top component. It is bounded by the direct top block, and positivity of the full form gives the second inequality by scaling the high vector. These restrictions concern how to prove a bound. They do not measure the actual truncation error.

## Escaping to large distances

At fixed $t\ge3$ every low and high trial in the scalar proof can be placed on two or more arbitrarily distant regions. Vary their spacings so the intervals of support diameters are disjoint. The grade-$t$ vectors form orthogonal sequences, also after removing common translation. For the high test it is the starting $u_b$ with the charged singleton that lies at grade $t$. The inequalities force the same expectation bounds on $Z_t$ along these sequences. An orthonormal sequence has projection tending to zero on every fixed finite-dimensional subspace. The spectral theorem therefore gives the asserted essential bounds.

## Many successive openings

Use $b=\lfloor (t-1)/3\rfloor$ and the second neutral choice in the scalar proof. Keep only the high vectors $u_{b+1},\ldots,u_{b+k}$, with charged singleton unchanged and $k$ fixed. Divide all matrices by $t$. The diagonal upper bounds tend to $d=3.08/3$ and all consecutive squared coupling lower bounds, including the initial one, tend to $l=0.966/9$. Alternating signs of the high coefficients give the favorable direction for both replacements. The limiting comparison matrix is strictly positive since $d>2\sqrt l$. For finite $k$ the limiting necessary return is $r_k$ defined by

$$
 r_0=0,\qquad r_{j+1}=l/(d-r_j).
$$

This follows by eliminating the last vector first, or by directly testing with the alternating maximizing amplitudes from this limiting comparison matrix. They have that sign pattern because, after changing alternating signs, its inverse is nonnegative by the geometric series for the adjacency matrix times $\sqrt l/d$. Taking first $t\to\infty$ and then $k\to\infty$ gives the smaller root of $r(d-r)=l$, as stated.

## Diagonal energy of a second crystal

Use colors $A,B$ as in [the local obstruction](local.md), with $A$ the reference. Insert $n=L^2$ alternating rings of color $B$ in a square of coarse labels, removing all adjacent $A$ rings. Compensate the deficit and attain charge one with $O(L)$ distant two-particle $A$ rings. Denote the resulting unit vector by $\psi$. Its cost is $O(L)$. Let $M$ count marks in the $A$ basis and define $D_* =\sum_j\langle P_j\psi,H P_j\psi\rangle$. Then

$$
 \langle M\rangle=\frac{47}{48}n+O(L),\qquad
 \operatorname{Var} M=O(n),\qquad
 D_*=\frac{n}{36}+O(L). \tag{1}
$$

For a bulk $A$ center, three occupied $B$ rings touch its star. Each has one edge in the $A$ ring, two on its incident bridges and three outside. For no occupied bridge and exactly one particle on the $A$ ring, one of the three $B$ rings must choose its ring edge and the others must choose outside. The three alternatives have orthogonal exteriors. The projection onto the alternating line contributes a further factor of $1/6$. Hence the probability of an unmarked center is $3(1/6)(1/2)^2/6=1/48$. Mark projectors are local, and distant pairs are independent in this product over $B$ rings and separated exterior factors. This gives the variance bound.

To compute $D_*$, remove just the grade-changing exchanges from $H$. On a bulk triangle the $B$ particle can be on the $AB$ edge $x$ or the $BC$ bridge $z$, with opposite signs. The $AC$ edge is empty, where $C$ here denotes the third color. The actor's mark is preserved by the triangle. A transfer across $z$ changes grade precisely when the *other* endpoint of that bridge has its alternating reference and no other occupied bridge. This condition commutes with the triangle. Equivalently the grade-changing part is the exchange with $z$ times that endpoint projector, since the triangle annihilates the unmarked actor.

For the exchange $x\leftrightarrow z$ the unconditioned expectation including the hopping factor is $-1/6$. With either choice fixed, the participating $B$ ring contributes no particle to the other endpoint's ring or other bridges. The remaining two $B$ rings must contribute one ring edge and one exterior choice. Their projected weight is $2(1/6)(1/2)/6=1/36$. The exchange with the $AC$ edge has zero expectation. Thus removing grade-changing entries raises each bulk triangle expectation by $1/(6\cdot36)$. There are $6n+O(L)$ such triangles. The $O(L)$ exceptional terms are bounded, proving (1).

## Tapering at the last retained grade

Choose $L=\lfloor\sqrt{(t-t^{3/4})48/47}\rfloor$, so $\langle M\rangle=t-t^{3/4}+O(\sqrt t)$. Write $\psi_j=P_j\psi$, zero outside the grade range. For a fixed positive integer $m$ let $f_k=1-k/m$ for $0\le k<m$, zero elsewhere. For each $1\le j<t$ use the low vector

$$
 x_j=\sum_{k=0}^{m-1}f_k\psi_{j-k}
$$

and tensor it with $t-j$ distant neutral one-mark rings of energy $1/2$ each. Such a ring is a one-particle Fourier mode with angular step $2\pi/3$. The resulting vector has grade-$t$ component of squared norm $\|\psi_j\|^2$. At least one extra neutral ring ensures that varying the spacing gives orthogonal grade-$t$ vectors. All quotients transfer to every total momentum since the unchanged distant singleton prevents a nonzero common translation. For terms acting at the distant singleton itself, equal grade on that singleton forces its position to be unchanged. One can place the padding on a remote line, with gaps larger than the diameter of the initial region.

The first price inequality and this orthogonal sequence give

$$
 a_t\sum_{1\le j<t}\|\psi_j\|^2
 \le\sum_{1\le j<t}\left[
     \langle x_j,Hx_j\rangle+\tfrac12(t-j)\|x_j\|^2\right].
$$

The mass on the left tends to one by (1) and Chebyshev. The padding cost is $O_m(t^{3/4})$, since for $j=i+k$ with $k\ge0$ one has $t-j\le|t-i|$ on this range and $\mathbb E|t-M|=O(t^{3/4})$. Positivity allows the first sum on the right to be extended to all integers. By grade tridiagonality it becomes exactly

$$
 \left(\sum_k f_k^2-\sum_k f_kf_{k+1}\right)D_*
  +\left(\sum_k f_kf_{k+1}\right)\langle\psi,H\psi\rangle.
$$

The first coefficient is $(1+1/m)/2$. Divide by $t$, apply (1), and take first $t\to\infty$ and then $m\to\infty$. This gives the upper bound $2/141$ on the limiting lower endpoint per mark.
