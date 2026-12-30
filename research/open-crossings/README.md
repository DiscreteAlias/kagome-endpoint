# Both outer columns can now disappear

The [four-mark contact bound](../four-contact/README.md) had excluded small words with occupied crossings if one move could shrink the horizontal span. Here both extreme columns can be vulnerable at once. We allow every return of a crossing state into the four-mark core and retain the simultaneous interaction of all three spaces.

**Result.** At the Heisenberg point in each of the spaces below, the bottom and essential threshold at total momentum $k$ equal the separated energy $C(k)$ for

$$
 q=k_x^2+k_y^2-k_xk_y\le 0.195 .
$$

At arbitrary momentum the lower bound $C(0)=2U_{\rm d}$ still holds. We can independently multiply each of the three off-diagonal blocks by a real factor of magnitude at most **1.02**, using the same factor for its adjoint. The estimates include all relative transverse positions.

These are computer-assisted results outside Lean. They leave open the sign of binding for unrestricted pairs. We still restrict the charge split at occupied crossings and the marks through contact.

## Trial spaces and charge rules

Keep the [three-column core](../four-contact/README.md#which-states-are-included) $P$ of all charge-two words with at most four marks and horizontal span $R\le 2$. Keep the same [product exterior](../dressed-contact/README.md#subspace) $E$ at $R\ge3$ with its original grade weights and all 2,475,348 terms per packet at $R\ge9$. Add the [occupied crossings](../overlap/README.md#definition-and-boundary-transitions) $F$ at $R=3,5,7,9$ with **no minimum number of marks and no condition on the extreme columns**. As before one may impose any common finite mark cap $M\ge15$ in $F$, and the lower bound extends to the form closure of the union.

For clarity, the seam of an odd span is the set of edges between the two middle columns. Let $S$ be the occupied seam edges and $h=|S|\ge1$. The charges remaining on the left and right after removing these edges are $1-l$ and $1-(h-l)$. The following choices of allowed $l$ work separately.

* On even $h$, allow $0,h$. On odd $h$, allow every integer except $-1,h+1$. This enlarges the previous rule and allows both directions of single-edge emission on every seam edge.
* On even $h$, allow $h/2$. On odd $h$, allow every integer except $(h+1)/2$. This permits balanced supply on every two-edge set. Its reflection works as well.
* Alternatively keep the previous [direction assignment](../overlap/README.md#definition-and-boundary-transitions) on all edges.

The common sufficient condition is that, for $h\ge2$, for each $e\in S$ and each allowed $l$, the permitted charges for $S\setminus\{e\}$ include **at most one** of $l-1,l$. On odd $h\ge3$ the first two rules work because the even choices are nonconsecutive. On even $h$ the displayed exclusions do the job. We do not combine rules into a single subspace. A [sequence of seam states](unrestricted.md) shows that extending this proof to unrestricted supply requires additional energy estimates.

A nonzero triangle action retains its marked actor and can change at most one other mark. Inside $F$ the horizontal extremes therefore stay fixed. The [earlier transition argument](../overlap/README.md#definition-and-boundary-transitions) still gives the same $E$ and $F$ couplings through single seam emissions. In particular the marked middle column left by changing an odd span cannot occur in an even product. A transition from $F$ to $P$ now occurs precisely via an allowed disappearance from span three to span two, with the mark cap respected.

### A path with both extremes vulnerable

Take $a=(0,0)$ and $b=(3,0)$. On the left occupy the bridge from $(0,0)$ to $(1,0)$, leaving the outer ring in the reference and summing the one-particle modes on $(1,0)$. On the right use the inverted bridge-only row, with coefficient 63,237,962 and both rings in the reference. Fill the horizontal seam edge by moving from $(1,0)$ and select a vacuum on that ring. The [six left coefficients](path.dat) with the common grade factor removed contract against the facing removal in direction 0 as

$$
 (0,2,3,1,1,1)\cdot
 (63237962,-13574,-5308303,15925838,20324036,-20294461)=3356.
$$

This nonzero emission has $h=l=1$ and is admitted by the first rule. Both outside marks are now reference rings on lone inward bridges. Emptying the left bridge into $(1,0)$ has nonzero projection on its constant one-particle mode. Instead emptying the right bridge into $(2,0)$ has nonzero projection on the two-particle mask with bits 0 and 2. These are two distinct three-mark core words. The estimates below cover both returns and arbitrary interference with the direct product-to-core transition.

## Paying for the two returns in the crossing space

For each span let $H_F$ denote the physical energy compressed to its occupied crossings. On a triangle write $Q$ for the sum of site removal operators and $j$ for the count. Then $2H_\triangle=Q^*Q+j(j-1)$. On the seam triangles alone, the [uncancelled bridge argument](../overlap/README.md#a-lower-bound-on-all-occupied-crossings-together) gives

$$
 H_{\text{seam}}\succeq I+N.
$$

Indeed at least one end per occupied seam edge has no competing ring removal by the charge condition. At $h=1$ both ends have no competitor inside $F$. For $h=1$ and $l=1$ or $0$, use $N$ to count particles on the two facing ring sites on the left or right supplying side respectively, from the $j(j-1)/2$ term. Else set $N=0$. This observable preserves each space.

For $R=3$ write $P_L$ for the projection in $F$ onto words whose left column consists of one marked center, its ring in the reference and just one occupied bridge leading inward. Define $P_R$ by inversion. We prove

$$
 H_F\succeq (1-0.32)I+N+0.868(P_L+P_R). \tag{1}
$$

The two projections can overlap. Consider the left side first and label the columns $0,1,2,3$.

**Inward actor.** On each triangle of column 1 facing column 0, project the output of $Q$ onto words having no marks in column 0. A ring removal cannot contribute since column 0 was marked. A bridge removal contributes exactly when it erases its sole mark. Summing these orthogonal output tests within each triangle gives at least $0.5 P_L$. The seam triangles face column 2 and were accounted for separately.

**Outer actor.** At each star centered in column 0, freeze its spectator and take the block with the following properties.

* Every other ring in column 0 is in the reference, and every bridge touching that column outside the acting star is empty.
* The acting ring and its incident bridges have two particles in total.

These tests commute with the star form before compression. The allowed bridge directions are $0,1,4,5$, since the outer column cannot extend to the left. There are 45 two-particle coordinates on the resulting ten sites. Let $A$ be the doubled star matrix, and $L$ the two columns with the alternating ring vector of squared norm six and one occupied bridge in direction 0 or 5. Give a configuration weight $w=1$ if the occupied bridge set is a single vertical edge and $w=2$ otherwise. Integer elimination verifies

$$
 375 A+60\operatorname{diag}(w)-46LL^*\succ 0 .
$$

Equivalently the physical star plus $0.16\operatorname{diag}(w/2)$ pays $0.368$ on the indicated two-dimensional projection. This proof on the full 45 coordinates survives compression to any allowed spectator.

Over all outer actors the weights $w/2$ restricted to these blocks sum to at most one. A changed ring or an occupied inward bridge forces the actor to be at that position. If all outer rings are in the reference and there is no inward bridge, the two-particle test forces a single vertical edge. Its two possible actors each receive half weight. Summing therefore costs at most $0.16I$ and contributes $0.368P_L$.

The right side uses the outer stars in column 3 and the triangles of column 2 facing them. These and the previous terms are disjoint as Hamiltonian summands. Adding gives (1).

## What the crossing space costs the core

Write $W_L:P\to F$ for the transition adding a new left column. Its image lies in $P_L$. Only a span-two core state contributes. The actor is at its left extreme and must see an occupied seam somewhere between its column and the next one, because that seam is unchanged by the move. Label directions so that 2 and 3 face the new outside column.

For each such actor and direction $d$ write $J_d$ for the sum of removals on the two facing ring sites. The amplitude is $J_d/2$ together with a new occupied bridge. The output identifies both actor and direction via that bridge. Thus $W_L^*W_L$ is bounded by the sum of $J_d^*J_d/4$ on these inputs. We dropped the remaining output restrictions, including the charge rule. This is valid because the entire input can first be projected to words with the required seam and extremes for this actor, then the output projection can be dropped. The local $J_d^*J_d$ kills the unmarked reference. The right transition obeys the inverted statement.

Use the separate $0.868P_L$ and $0.868P_R$ terms of (1) to complete squares in these two transitions. Since $1.02^2/0.868<1.2$, it suffices to subtract on each eligible star the following form, supported on the columns specified above,

$$
 0.3\sum_{d=2,3}J_d^*J_d. \tag{2}
$$

There is no need to assume independent amplitudes at both ends of a word that can shrink either way. The same component in $F$ is then tested against both parts of (1), each used once.

## Modified star inequalities

We use the [star convention](../four-contact/README.md#local-lower-bounds) with three additional cases. Keep the count $n$ on the actor and its incident bridges, the count $k'$ of persistent spectator marks and the masks $F_0,G_0$ of the earlier calculation. Here $F_0$ records the persistent neighboring marks and $G_0$ the ones with at least two particles after erasing incident bridges, set to zero unless $n=1,2,3$. Restore incident mask $b$ and use $p=0$ on the actor reference mode, $p=1$ otherwise.

* $v=0$ if there is no spectator two columns away. Use all dihedral symmetries for these prices.
* Otherwise orient the two-column displacement to the right. This excludes $b$ in directions 2 and 3. Use $v=2$ if there is an occupied seam edge **outside** the acting star, $v=1$ otherwise. The relevant seam is the boundary between the actor column and the middle column. In these cases use only reflection of direction indices $j\mapsto5-j$ modulo six after orienting.

A mark two columns away persists because no incident bridge of the actor can reach it. All labels through $v,n,k',F_0,G_0$ are fixed on a star block. In case 2 charge (2) on every column of the local basis. In case 1 charge it only when $b$ uses direction 0 or 5. The case 0 needs no adjustment. This accounts exactly for the geometric condition in (2). The modified opening form per unit coefficient is denoted by $O$.

[Enumeration](stars.py) starts from the connected supports through four marks, restores every orientation and every placement in three horizontal columns, then forms arbitrary multisets of these pieces. Disconnected components can be placed far apart vertically while preserving horizontal positions and internal edges. None of the labels detect further separation. Normalizing the first column gives 172 patterns, with duplicates by symmetry harmless. All occupied edge subsets, ring counts giving total charge two and possible reference modes are tested. There are 296 distinct star labels, 1,518 price slots and 12,359 sums after canonicalization.

In the raw basis of squared norms $d_i$ write $H_*$ for the doubled local form, $X_i$ for the [integer prices](prices.txt) in millionths. We verified

$$
 Q_0=10^6H_*-600000O-2\operatorname{diag}(d_iX_i)
 \succeq\operatorname{diag}(d_i)\succeq I .
$$

The physical coefficient of $O$ is $600000/(2\cdot10^6)=0.3$. The minimum price sums in millionths at grades one to four are $271553,271530,271511,271493$. Thus after paying (2), the core has at least $0.2714 I$ plus these star remainders in physical units.

### Direct product return

An incoming product has no occupied seam before losing its outer mark. It still has none after the move. Use the [two incoming anchors](../four-contact/README.md#return-from-the-product-exterior) and the same 899 lists of integer source columns. Its active stars are all of class 1. Use the modified $Q_0$ on the whole reduced star, including columns where the incident mask now has a seam bridge. This retains the response of the core after the two crossing transitions have been paid for.

For clarity, at any one actor the opposite extreme is two columns away and fixes which departure is being tested. The surviving vertical spectator list and the opposite packet word recover the spectator of the star. For that spectator, the previous matrix $V$ of two incoming columns is unchanged. Complete squares using the entire remainder $Q_0/(2\cdot10^6)$. The integer residual check for $V^*Q_0^{-1}V$ gives these upper bounds in the previous normalization.

| Opposite marks $r$ | 1 | 2 | 3 |
|---|---:|---:|---:|
| $\rho_r$ | 0.075136 | 0.078957 | 0.078921 |

Counting both possible actor heights and both departures, the total cost on the span-three product columns is at most $4\sum_r p_r\rho_r<0.294801$ before scaling, with $p_r$ the probabilities in the packet of width at most one. No star remainder was used twice.

## All three couplings together

Use the [weighted exterior comparison](../overlap/README.md#the-weighted-comparison) and let $c$ denote its upper bound on $C(k)$ at $q\le0.195$. We have $c<0.2714$. For the product-to-crossing map at span three, use the remaining $(1-0.32)I+N$ in (1) after charging both returns. The inverse cost is therefore at most the earlier $G_3(c+0.32)$ with no grade filter, less than $0.067237$. The extra charge sectors introduce no new entries from a product. A single emission from a product always has $l=0$ or $1$. At the other spans use the original $G_R(c)$, still with no grade filter.

Subtract $1.02^2$ times both product costs from the weighted row surplus. The [replay](replay.log) gives a positive remainder above $0.0013$ at span three, positive remainders through nine and zero thereafter. This proves the lower bound with all three couplings included. At arbitrary momentum the absolute-value comparison with zero momentum applies exactly as before. The estimates pass to fibers by testing finite relative profiles on growing boxes of common translations and then taking limits. At every $q\le0.195$, disjoint expanding boxes of relative positions receding to infinity still attain $C(k)$ in the limit. This gives the claimed essential threshold as well.

## Replay

From the repository root run

```sh
bash research/open-crossings/run.sh quick
bash research/open-crossings/run.sh
```

The first verifies the estimates using the saved product, seam and return data. The second also reconstructs the six coefficients of the example, using an optional absolute `WAVE` path to the digest-checked expanded stream. For full regeneration of all shared tables see the [earlier replay](../four-contact/README.md#replay). Requirements are the same as there.

The prices were proposed by numerical optimization. The [verifier](verify.py) uses fraction-free elimination on the outer star and the same integer Gram and inverse residual checks as the four-mark calculation. In the new opening matrices there are just two facing directions, each $J_d$ has norm at most two, and each raw column has squared norm at most 12. These bounds keep the products well within signed 64 bits before the entry and residual checks. The two-anchor comparison and final estimates use arbitrary-precision integers and rational arithmetic. The plane geometry and operator reductions require analytic review.
