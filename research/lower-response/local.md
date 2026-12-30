# Why bounded local charges cannot close the one-excess problem

The obstruction below concerns the **unrestricted** charge-one sector. A cut on the number of marks enters only in the type of certificate being tested. There is no assumption that a low-energy vector has few marks.

Write $A$ for the reference color of hexagon centers, $B$ for a second color, and $H$ for the plane saturation cost at the Heisenberg point. Use [ring and bridge words](../expanded-packet/README.md), and let $P_j$ project to exactly $j$ marks in the charge-one sector. Consider a finite list of positive operators on finite patches, repeated under the translations preserving the colors. Denote their sum by $D$, and the remainder by $F=H-D$. Suppose

$$
 0\preceq D\preceq H
 \qquad\text{on all finite charge-one tests}. \tag{1}
$$

The positive sum may initially be interpreted as the supremum of its finite subsums. Number conservation of the patches may be imposed by averaging over the spin phase, which leaves all matrix elements in this sector unchanged.

**Theorem.** If $F\succeq cI$ on this sector with $c>0$, then for every $t\ge1$,

$$
 \|P_{>t}F P_{\le t}\|>0,\qquad
 \liminf_{t\to\infty}t^{-1}\|P_{>t}F P_{\le t}\|>0. \tag{2}
$$

In particular no bounded patches can pay for all the omitted transitions while leaving a positive remainder exactly split into low and high marks. Even allowing arbitrary hopping within the singleton space does not fix this problem. The conclusion holds also for uniform certificates on larger and larger compatible square tori at any one fixed split. A separate argument below excludes a remainder diagonal in **physical spin occupations**.

This rules out, for example, an identity $H-cR=\sum D_i$ with positive bounded-range terms, where $R$ is the excess. It rules out the same positive decomposition of $H-cI$ required only on charge one. It also excludes local positive comparisons leaving mark-diagonal prices. It does not rule out a matrix estimate that still couples the two regions, a price depending on distant spectator information, or a range growing with the volume.

## What the two crystals force

Every patch in $D$ annihilates the crystal of color $A$. Otherwise infinitely many translates have the same positive expectation in any finite charge-one disturbance, contradicting (1). By positivity zero expectation means annihilation. All patches annihilate the $B$ crystal as well. To see this, replace the reference in a large square of side $L$ by complete $B$ rings. Remove every $A$ ring touching those $B$ rings. This loses $O(L)$ particles, with no gain, since every selected $B$ has a distinct adjacent $A$ and all removed centers are in a bounded enlargement. The separated alternating rings cost zero. Add enough distant double rings to reach charge one at cost $O(L)$. A positive expectation in the $B$ crystal would contribute order $L^2$ on this test.

Both assertions use the reduced state on each patch. A positive operator annihilating such a state annihilates *any* extension with the same local density matrix. The triangle terms of $H$ have both annihilation properties too. Thus $F$ is a sum of finite-range Hermitian terms, each annihilating both crystals. Its action on any finite word is a finite sum.

## A patch with charge one and a prescribed singleton projection

This is the central step. The two crystals overlap on occupations of edges between $A$ and $B$. A directed path of such occupations lets a charge enter from the edge of a patch. Phases at the entry points produce a plane wave in the singleton projection near the origin.

Use [fine coordinates](../../physics/Kagome/Endpoint/RingGeometry.lean)
$A_{ij}=(i-j,i+2j)$, $B_{ij}=A_{ij}+(1,0)$. A physical spin is a nearest-neighbor fine edge. The three edges from $B_{ij}$ to $A$ centers are

$$
 e_{ij}=B_{ij}A_{ij},\qquad
 f_{ij}=B_{ij}A_{i+1,j},\qquad
 g_{ij}=B_{ij}A_{i+1,j-1}.
$$

The three $AB$ edges at either ring alternate with the three remaining edges. Choose signs so all $AB$ amplitudes are $+1/\sqrt6$ on both crystals.

At $z=(i,j)$ let $|z,f\rangle$ denote a singleton with its two ring particles on $e_{ij}$ and $f_{i-1,j}$, otherwise the unchanged $A$ crystal. Define $|z,g\rangle$ using $g_{i-1,j+1}$ instead. Write

$$
 \rho=e^{2\pi i/3},\quad \eta=1+\rho=e^{\pi i/3},\quad
 |z,v\rangle=(|z,f\rangle+\rho |z,g\rangle)/\sqrt2,\quad
 \theta_z=\eta^i\rho^j.
$$

Fix an integer $d$ large enough to contain the supports of all terms meeting the origin ring and all their incident rings, using a square of coarse radius $d$. In particular the singleton components of $F|0,v\rangle$ are confined to this square. Take $M>2d+4$ and let

$$
 S=[-M,M]\times[-2M,2M],\qquad T=S+[-2,2]^2
$$

with integer coordinates. Remove all $A$ rings in $T$. For each $s\in[-2M,2M]$ define $\phi_s$ by the following replacements.

1. Put alternating $B$ rings on $S$.
2. Occupy $e_{ij}$ at each $(i,j)\in T\setminus S$.
3. Occupy one more edge $f_{-M-1,s}$. All remaining changed spins are empty.

These factors are disjoint. The extra edge belongs to a $B$ ring just outside the patch. Each vector has charge one and the vectors are orthonormal, distinguished by the occupied extra edge. Form the unit vector

$$
 \phi=\frac{\eta^{1-M}}{\sqrt{4M+1}}\sum_{s=-2M}^{2M}\rho^s\phi_s.
$$

For $|i|,|j|\le d$ its entire singleton projection at $z$ is

$$
 \alpha\theta_z |z,v\rangle,\qquad
 \alpha=\sqrt{\frac{2}{4M+1}}\,6^{-(|S|+|T|-1)/2}>0. \tag{3}
$$

Indeed only $AB$ choices on the $B$ rings survive the singleton projection since the other choices occupy bridges. Every $A$ center in $T$ except $z$ must receive one particle, with $z$ receiving two. Scan columns from left to right. The extra particle enters at $(-M,s)$. Each center with no incoming particle from the left must use $e$ to be singly occupied. A center with an incoming particle passes it on by choosing $f$ or $g$ until the target, where choosing $e$ makes the double and ends the path. Induction gives just one such path, with no branching, additional doubles or cycles. No edge can exit to $T\setminus S$ since those centers already have their particles.

The path has $i+M$ steps. For a last step $f$, a history with $a$ previous $g$ steps starts at $s=j+a$. For a last $g$ it starts at $s=j+a+1$. Every history stays in $S$ by the choice of $M$. The two sums over histories are $\rho^j(1+\rho)^{i+M-1}$ and $\rho$ times that number. The common normalization comes from $|S|$ alternating ket rings and $|T|-1$ alternating bra rings, proving (3).

## The required coupling

For each local summand of $F$, either its support misses the ring at zero, so it annihilates $|0,v\rangle$, or it meets that ring, so it annihilates every $\phi_s$ because the whole required neighborhood has the $B$ crystal density matrix. Consequently

$$
 \langle 0,v|F|\phi\rangle=0.
$$

On the other hand, by (3),

$$
 \langle 0,v|F P_1|\phi\rangle
 =\alpha\sum_z\theta_z\langle 0,v|F|z,v\rangle
 \ \ge\ \alpha c.
$$

The sum is real and at least $c$ before multiplying by $\alpha$. It is the limiting Rayleigh quotient of $\sum_z\theta_z|z,v\rangle$ in increasing squares by translation invariance and finite range. Thus the singleton must couple to higher marks. This calculation uses a wave at $(\pi/3,2\pi/3)$ for a **lower-bound obstruction**. It makes no prediction about the minimizing momentum of $H$.

Choose a finite $m\ge2$ with $P_mF|0,v\rangle\ne0$. Put $u=|0,v\rangle$ and let $w$ be that component normalized, so $a=\langle w,Fu\rangle>0$. Both have charge one. To test any cutoff $t$, tensor both vectors with $t-1$ distant neutral singleton marks, each a one-particle ring orthogonal to the reference. This gives a crossing matrix element $a$ from $t$ to $t+m-1$ marks.

For the linear bound take $n=\lfloor t/(m+1)\rfloor$ well-separated copies of the pair $(u,w)$ with $n-1$ further distant holes. They give total charge one for every assignment. Take the normalized equal sum of assignments having $b=\lfloor n/2\rfloor$ copies of $w$, and the corresponding sum with $b+1$. The starting grade is $2n-1+b(m-1)\le t$. Pad both with the same neutral singleton marks to start exactly at $t$. The ending grade is $t+m-1$. No local term can affect two regions, and the crossing is

$$
 a\sqrt{(n-b)(b+1)}.
$$

This proves (2), with lower limit at least $a/(2(m+1))$. The coefficient obtained from a large patch via (3) can be extremely small. The content is strict nonvanishing and growth in grade.

## A diagonal occupation price

Suppose instead that the remainder on charge one is diagonal in physical occupations. In the plane it suffices that this holds after fixing the alternating exterior, on every large box of complete $A$ rings and internal bridges. Use $|0,f\rangle$ and $\phi_0$. As before their matrix element of $F$ vanishes. Inside the box, their common physical configurations give products of coefficients all of the same positive sign. The $B$ choices must be $AB$, with positive signs there, and the straight horizontal path from $(-M,0)$ gives a nonzero term. The identical $A$ exterior outside the changes gives squared amplitudes. A diagonal remainder bounded below by $c>0$ therefore gives a strictly positive matrix element, a contradiction. The box can be enlarged to contain all the changed spins. This argument does not assume that the diagonal prices themselves are sums of positive local terms.

## Uniform torus versions

Suppose a fixed $c>0$ and a fixed range worked on arbitrarily large compatible square tori, possibly with different positive operators at each size. Average under all coarse translations, which preserve the reference, charge and mark projections. Group the averaged positive terms into one positive operator per coarse cell, supported in a fixed patch after padding. Its norm is bounded independently of size. Indeed in the normalized trace at charge one the local density matrix on the fixed patch has smallest eigenvalue bounded away from zero. For $p$ patch spins a word with $k$ occupations has weight
$\binom{V-p}{V/9+1-k}/\binom V{V/9+1}$ tending to $(1/9)^k(8/9)^{p-k}$, with $V$ the spin count. The total cost is bounded by a constant times the volume. Positivity and translation averaging then give a uniform norm bound on the one-cell operator.

Take a convergent subsequence. For a fixed finite charge-one plane vector, the torus expectation of the patch sum is the sum over a fixed neighborhood plus the remaining cell count times its unperturbed $A$ expectation. This last scalar contribution is nonnegative. Dropping it in the limit preserves $F\succeq cI$ and gives (1). More precisely the unperturbed density vanishes in the limit, and a possible remaining total is a scalar multiple of the identity on every finite test space. Such a scalar has no crossing entries and preserves diagonality. Thus an exact split at any fixed $t$, or physical diagonality, passes to the limit and is impossible. This compactness argument does not give an efficient range requirement at a specified finite size.
