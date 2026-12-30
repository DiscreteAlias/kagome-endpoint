# A simultaneous three-mark response with the fourth opening included

We prove the last [operator inequality](README.md) using [triple.py](triple.py). All three-mark supports are included. Write $H_3=P_3HP_3$ in physical units. The direct step proves

$$
 C_{34}^*C_{34}\preceq G,\qquad H_3-.24G\succeq .153 I, \tag{1}
$$

where $G$ is a direct sum over triples. This permits a joint return through each triple after subtracting $.15 I+.24G$ there.

## Counting every competing parent

An opening occupies an outward bridge, adds a reference ring at the new center and lowers one of the two facing ring sites of the actor. A possible last-added center in an output word must be a reference leaf, meaning that its ring is the reference and it has just one occupied incident bridge. For a given last-added center the bridge fixes the actor and the parent support. A physical output can have several such parents.

For each output apply $|\sum_j a_j|^2\le m\sum_j |a_j|^2$ with $m$ the number of reference leaves, combining all amplitudes from each parent support first. The resulting right side defines $G$. For a fixed parent, different outward edges have orthogonal outputs. So do different old bridge masks when that edge is fixed. Freeze the other two ring labels and all the old bridges. Let $l$ be the number of the other two centers that are reference leaves. The new leaf and these $l$ leaves always contribute. The actor contributes one more precisely when no old bridge touches it and its lowered ring ends in the reference.

Write $J_h$ for the sum of the two hard-core lowering maps on the facing sites in direction $h$, and $v$ for the unnormalized alternating one-particle ring of squared norm six. Per outward edge, the contribution to $24G$ is

$$
 6(1+l)J_h^* J_h+
 \mathbf1_{\text{no old bridge at actor}}J_h^* vv^* J_h.
$$

Here $vv^*$ vanishes outside the one-particle sector. This includes the physical hopping factor $1/2$ before squaring. The functions `opening` and `gram` evaluate these matrices in the orthogonal raw ring coordinates with the two spectator norms restored. The spectator bridge labels determine the actor's occupied sides. Dependence on the triple geometry is only through internal sides.

## Direct star test

Use the six triangles at one actor. Freeze its allowed internal bridge directions to the mask $z$ of neighboring centers on the triple. Up to symmetry all possibilities are $0,1,3,5,9$. Let $b$ count the occupied bridges there and $n$ count ring particles plus $b$. Since the triple has four particles, $0\le n\le4$. Put $d=n-b/2-1$, so the three $d$'s sum to one.

For the local estimate replace the factor $1+l$ above by an upper bound depending only on $n$ and retain the extra projection for the actor. This decouples the local estimate from the spectator labels.

| $n$ | Bound on $1+l$ |
|---:|---:|
| 0, 1 | 3 |
| 2 | 2 when the lowering is nonzero |
| 3 | 2 |
| 4 | 1 |

Indeed for $n\ge3$ there are at most $4-n$ spectator particles outside the actor's star. For $n=2$ with nonzero lowering the actor has at most one incident occupied bridge. Two spectator reference leaves would use the other two particles on their rings. With no remaining particles for a spectator-to-spectator bridge, both leaves would need bridges to the actor, a contradiction.

Denote this enlarged local price by $G_i'$. The [star form](../matched-cutoffs/four/direct.py) returns the doubled star $A$ and $B=2d$. In the one-particle block we add $vv^*$ on the ring with empty bridges to $A$. This changes no form value on a marked actor because the alternating line with empty bridges is unmarked. In each mask and number block the test is

$$
 500 A-42B-10(24G_i')-23 I\succ0.
$$

The two-site $J_h^*J_h$ has diagonal equal to the facing particle count and unit entries for exchange when that count is one. The additional projection is needed only for $n=2$ with no occupied bridge. Embedding each inequality in the full triple, then compressing to marked words, gives a lower bound $.084d+.023 I$ per star after charging $.24G_i'$. The sum gives $.084+3(.023)=.153$. This proves (1) even for three isolated centers.

## Returning to pairs and singletons

Use the [three-mark integer matrices and support accounting](../matched-cutoffs/four/contact_star.md). In the raw coordinates of that proof, $B_3$ denotes the doubled direct form, $D_3$ the diagonal norm and $C$ the doubled coupling from the concatenated pair parents. The price $G$ is now in the same raw coordinates. Set

$$
 T=500B_3-150D_3-10(24G),\qquad Q=T/500.
$$

By (1), $Q\succeq .006D_3\succeq .006 I$. Thus $\|Q^{-1}\|\le167$. The return is $C^*Q^{-1}C$ with all parent cross terms. For $N=10^{10}$ propose integer $Y$ near $NQ^{-1}C$. With $R=500NC-TY$, the error of $C^*Y$ relative to $NC^*Q^{-1}C$ has norm at most

$$
 \frac{\|Y\|_F\|R\|_F}{500 N}+\frac{167\|R\|_F^2}{500^2 N}.
$$

This follows by substituting $C=(QY+R/500)/N$. Symmetrize and round $C^*Y$, then add a ceiling bound on this error plus the number of columns on the diagonal. The result $J$ is a rigorous upper bound on the scaled return.

For each parent use its normalized doubled direct matrix $B$. Weight that parent by $(B-I)^{-1}$ for an adjacent pair and $.6(B-I)^{-1}$ otherwise. In normalized coordinates, apply the off-diagonal singular value split of the earlier proof after multiplying each off-diagonal block on the left and right by the two weights. Undo each weight by congruence on the proposed diagonal charges. These weights only guide a numerical proposal. In raw coordinates the integer check requires

$$
 10^4\operatorname{diag}(L_1,L_2,L_3)-J\succ0
$$

for proposed charges $L_i$ in millionths. The parent with zero coupling for a dimer with an isolated spectator can be omitted by taking the principal submatrix on the other two parents. This omission avoids charging a dimer for infinitely many possible isolated spectators.

The same rotation sum as in [the earlier proof](../matched-cutoffs/four/contact_star.md#summing-charges-at-pairs) counts incident triples. There are eight extensions of an adjacent pair, eleven for straight distance two, ten for bent distance two and twelve farther away. The direct three-mark block with no parent coupling already satisfies (1). After subtracting $.1419 I$ on pairs and summing the charges, the checker verifies all four resulting pair matrices. For the adjacent pair it also checks the two-singleton endpoint price matrix and the remaining singleton form after subtracting $.1419 I$. Summation proves the claim.

## Arithmetic

The direct test uses integer elimination with arbitrary precision. The opening matrices use six sides, ring columns of norm at most $\sqrt{12}$ and spectator norm factors at most $12^2$. Since $\|J_h\|\le2$, each contribution to $24G$ before the spectator factor has entries bounded by $24\cdot4\cdot12$. Summing three actors and six directions stays below $3\cdot10^6$ per entry after that factor. The absolute row sums of $T$ fit signed 64 bits. The residual and response products are checked against absolute row or column bounds before multiplication, and the squared sums use the same size checks as [the original return](../matched-cutoffs/four/contact_star.md#replay-and-arithmetic). The residual scaling, parent charge limits, rotation denominators, and one-sided elimination checks use the same integer sizes there. No floating inverse or eigenvalue bound is trusted.
