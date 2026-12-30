# Two full packets coupled to an arbitrary three-mark contact region

For the charge-two Heisenberg problem consider the following subspace of the physical plane. It includes **all** relative transverse displacements, unbounded longitudinal separations, and the complete one-excess [2,475,348-row packet](../dressed-packets/README.md) on both sides at large separation. At small separation the amplitudes on all charge-two words within the specified core are independent. In particular particles can exchange through intermediate bridge states.

**Result.** In this compression the bottom at every total momentum $k$ with
$$
 q=k_x^2+k_y^2-k_x k_y\le0.45
$$
equals the threshold of two separated packets in the compression. There is no eigenvalue below that threshold. The conclusion survives multiplying the off-diagonal coupling between the core and exterior by any real number of magnitude at most 1.02. At zero momentum the bottom is $2U_{\rm d}$, approximately 0.25218457288446. The lower bound is at least $2U_{\rm d}$ even outside this momentum region.

The comparison is with the same dressing far from contact. It does not establish nonbinding in the full spin problem. In particular the core caps the mark count, the exterior limits the inward spread of the packets and larger clouds cannot interpenetrate. Optimizing every configuration in the core cannot by itself repair those restrictions.

## Subspace

Use [orthonormal words and marks](../matched-cutoffs/separation.md#model-and-operators) on the coarse lattice. Write $R$ for the largest minus smallest horizontal coordinate of a marked center. A nonzero triangle term keeps an actor and can change the status of at most one of its neighbors, so $R$ changes by at most one.

* **Core.** Take all words of charge two with $R\le2$ and at most three marks. No vertical cutoff or connectivity condition is imposed.
* **Exterior.** For $R\ge3$ put $w=\min(4,\lfloor(R-1)/2\rfloor)$. Anchor each one-packet row at the lexicographically first **mark**, including bridge endpoints. Keep rows of horizontal extent at most $w$ with the published seven grade weights, then normalize. Write $\phi_w(a)$ for the resulting state anchored at $a$. Use its spatial inversion for the right packet, centered so its lexicographically last mark is $b$. Take the union product for every $b_x-a_x=R$ with an arbitrary complex coefficient for each $(a,b)$.

The two sets of marked columns in each product are disjoint. Distinct products are orthogonal since the two extreme marks recover $(a,b)$ and the split into strips is unique. At even $R$ the middle column is empty. At odd $R$ no occupied bridge joins the strips. The complete packet has horizontal extent at most four, so no rows are lost once $R\ge9$.

## Exterior dispersion and boundary surplus

A physical transition between exterior words acts within one packet, leaving the other unchanged. Indeed with fixed horizontal extremes the strips are unchanged. If $R$ changes by one, the new or deleted mark lies at the changed extreme, and an intervening column that switches ownership must be empty on the even side and hence also on the odd side. No other mark changes. Both packets have nonempty support at their respective extremes. This also proves the converse for independent one-packet transitions meeting both strip restrictions.

Let $D_w$ be the squared norm of the unnormalized packet through width $w$, and $T_w(d)$ its **doubled** Hamiltonian matrix element between anchors at 0 and $d$, both quantities scaled by $6^6$. The [edge contraction](edge.cpp) groups by the common exterior of each acting star. It records the individual widths, grades and differences of the new anchors. [The checker](verify.py) applies the seven integer weights and sums. It checks $T_w(d)\le0$ off the diagonal. Only $|d_x|\le1$ and $d_x^2+d_xd_y+d_y^2\le13$ occur. For $d_x=-1$ the new leftmost mark was added and the horizontal width increased by exactly one.

Fourier transform in common translations with the phase at $(a+b)/2$ and write $s=b-a$. At $s\to s-d$ the left packet can move by $d$ or the inverted right packet by $-d$. These phases combine into a cosine, including the two contributions for $d=0$. The matrix entry is
$$
 \frac{T_j(d)}{D_j}\cos(k\cdot d/2),\qquad j=\max(w(R),w(R-d_x)),
$$
when both distances are in the exterior. Indeed if the caps differ by one, the moving matrix element with both caps set to the larger one already satisfies the smaller cap at the other end by the width rule. The spectator overlap contributes the smaller squared norm. Dividing by the product of the two normalization factors leaves precisely the displayed denominator. This formula uses physical energy units.

The cosines are positive in the stated region since
$$
 0\le 1-\cos(k\cdot d/2)\le q(d_x^2+d_xd_y+d_y^2)/6.
$$
All off-diagonal entries are nonpositive. Far from the boundary their row sum including the diagonal is
$$
 C(k)=\sum_d \frac{T_4(d)}{D_4}\cos(k\cdot d/2).
$$
This is twice the packet energy with half the total momentum in this anchor convention. The row-sum bound follows from $2|xy|\le|x|^2+|y|^2$, and normalized constant vectors in expanding boxes of relative positions receding from the core attain it in the limit. Disjoint such boxes show it is also the bottom of the essential spectrum once the lower bound for the full compression is proved.

For each $R$ subtract the coefficients defining $C(k)$ from those in the exterior row sum and call the differences $a_d$. Its surplus is at least
$$
 \sum_d a_d-\frac{0.45}{6}\sum_d\max(a_d,0)(d_x^2+d_xd_y+d_y^2).
$$
Integer contractions and rational arithmetic give **more than 0.321 at $R=3$**, nonnegative values at $4\le R\le8$, and zero thereafter. Also $C(k)<0.328$. At any other momentum one may replace every off-diagonal entry by its most negative possible value at $k=0$, using absolute values of amplitudes. The same bounds then hold with $C(0)=2U_{\rm d}$ in place of $C(k)$.

## What can cross into the core

Write $B$ for the block from $R=3$ to the core. Both incoming packets have width at most one. To decrease $R$, one must erase the only mark in an outside column. The actor stays marked. The vanishing mark must have a reference ring and just one occupied bridge to the adjacent column. That bridge is emptied into the actor. Consider first the disappearance on the left. The rest of this packet is on one vertical line and has $m=1$ or $2$ marks, since the untouched right packet retains at least one. Denote the two maps by $B_{L1},B_{L2}$ and use spatial inversion for the right.

[The departing-column calculation](depart.cpp) groups output words $s$ up to vertical translation. For each it records $y$, the lowest surviving ordinate minus the former anchor ordinate, and a signed coefficient $c_{s,y}$. A word has mass $h_s=6^6\prod_i (W_i/6)$ with $W_i$ the unnormalized squared ring mode norms on changed rings. The mode action is the unnormalized doubled-H matrix element divided by the target mode norm. Multiplying that coordinate action by 12, the input amplitude and the grade weight gives the summand of $c_{s,y}$. Thus a physical one-packet departure has entries
$$
 g_{s,y}=\frac{c_{s,y}\sqrt{h_s}}{24\sqrt{D_1}}.
$$
For $m=1$ these are two columns $g_{-1},g_0$ in the fifteen two-particle ring coordinates. Set
$$
 K=2\sum_{y=-1,0}g_y g_y^* .
$$
The product of this departure map with its adjoint is bounded above by a direct sum of $K$, one per output position. Indeed at each input position the adjoint sums two inner products, whose squared modulus is bounded by twice the sum of their squared moduli. For $m=2$ the departure map has squared norm at most
$$
 \sum_\ell\left|\sum_{s,y} g_{s,y}g_{s,y+\ell}\right| <0.02770
$$
by the absolute row sum of its input Gram matrix. Here the sum over $s$ uses the two-mark words only. This preserves cancellations at a common displacement.

Let $p<0.176$ and $b_0<0.497$ be the squared masses of the one- and two-mark pieces of the normalized width-at-most-one packet. They are obtained by summing the corresponding grades of `edge.dat` including both possible widths. Different surviving spectator anchors are orthogonal. Define $\mathcal K_L$ to act by $K$ on a two-particle ring when it is the only marked center in the leftmost column of an $R=2$ core word and has no incident occupied bridge. Preserve the rest of the word. It is zero elsewhere. Use the inverted operator on the right. Let $P_V$ project onto the three-mark $R=2$ core words with marks only at the two outside columns. Then
$$
 B_{L1}B_{L1}^*\preceq(p+b_0)\mathcal K_L,\qquad
 \|B_{L2}\|^2\le 0.02770\,p .
$$
The first inequality uses the spectator restricted to at most two marks, the second uses just one. The two-mark departure images on opposite sides are orthogonal subspaces of $P_V$ because the doubled column is on opposite sides. These estimates apply in each momentum fiber. For example apply the plane estimates to finite relative support with common translations phased over growing boxes, divide by the box area and take the limit. The operators here have bounded shifts on this support. Extend by density.

## Paying for these directions inside the core

Use the [spectator-conditioned stars](../matched-cutoffs/five/exterior.md) with the charge-two, three-mark restriction and `neutral5.txt` prices. The replay checks 41 matrices, 178 price sums and the floors on the projections $P_j$ of grade $j=1,2,3$. We strengthen just the stars at eligible outside rings.

Freeze the spectator of the acting ring and its six incident bridges. Count the $k'$ persistent other marks after erasing these bridges and record the mask $f$ of its persistent neighbors. To support $\mathcal K_L$, the block must have local occupation two, and another persistent mark two columns to the right. Thus $(k',f)$ is $(1,0),(2,0),(2,1)$ or $(2,32)$, where bits 0 and 5 point to the right. With this spectator, activating either bridge in directions 2 and 3 would violate $R\le2$. Delete all such columns from the star. Additional restrictions only compress it. For the right star rotate by a half turn, using the rotation-invariant original prices.

On these four reduced stars the checker subtracts the old diagonal prices and additionally $7K$ on the fifteen coordinates with no incident occupied bridge. It gives back $0.04 I$ on just those fifteen coordinates if $f\ne0$. All four remainders are positive definite by integer elimination, in orders 39, 15, 21 and 21. The factors 14 and 80000 in the checker include the doubled energy and the price unit of one millionth. A giveback can occur only on a three-mark word with an occupied middle column, hence outside $P_V$, and at most twice on any word. All other stars use their original estimates. Summing gives
$$
 H_{\rm core}\succeq
 0.337632 P_1+0.437411 P_2+0.416244 P_3
 -0.08(P_3-P_V)+7(\mathcal K_L+\mathcal K_R).
$$
Consequently $H_{\rm core}-0.328I\succeq 0.088P_V+7(\mathcal K_L+\mathcal K_R)$.

## Coupled conclusion

For core vector $x$ and exterior boundary vector $z$, the previous estimates and completion of squares give
$$
\begin{aligned}
 2|\langle x,Bz\rangle|
 &\le 7\langle x,(\mathcal K_L+\mathcal K_R)x\rangle
 +0.088\|P_Vx\|^2\\
 &\quad+\left(\frac{2(p+b_0)}7+
             \frac{2p\cdot0.02770}{0.088}\right)\|z\|^2 .
\end{aligned}
$$
Both singleton maps are tested against the same $x$. The other two use the orthogonality of their images. No orthogonality between the singleton and two-mark arrival channels is required. The parenthesis is less than 0.303 using the exact masses (the checker gives $p<0.17530$ and $b_0<0.49614$ before rounding to three places). Scaling $B$ by 1.02 scales just this last cost by $1.02^2$, still below the 0.321 exterior surplus. This proves the claim, with the same test at every momentum in the indicated region.

## Reproduction

Run `bash research/dressed-contact/run.sh` from the repository root to regenerate the packet and compare both contractions byte for byte. An absolute `WAVE` path to the expanded dressed stream skips its generation after a SHA-256 check. Use `bash research/dressed-contact/run.sh quick` for the saved integer tables, all star checks and the rational final comparison. Requires Bash, Python with NumPy and SciPy, and for regeneration GNU C++17, xz and standard Unix tools. This is a mathematical argument with executable arithmetic outside the Lean development.
