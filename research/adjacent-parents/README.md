# Four-mark parents with one adjacency

In the [full product comparison](../product-return/README.md) at unit exchange we can drop every return equation at a parent with exactly one marked adjacency in two columns. The two endpoints may already share an occupied bridge. The calculation keeps all previously opened independent parents and all openings to a third column. It is a computer-assisted research proof outside Lean.

Use the same spaces $P,E,F,D$, the same packet, and one of the previous donor rules. Let $J$ project onto every four-mark parent of horizontal span at most one having either no adjacency or exactly one adjacency. This includes every occupation and every height.

The adjacency graph includes all nearest-neighbor pairs of marked centers, irrespective of bridge occupation. A nonreference ring here means any ring mode other than the alternating line, including the vacancy.

Put $R^*=(1-J)T_b^*$ with the [earlier direction rule](../five-contact/README.md#the-direction-rule). At $q=k_x^2+k_y^2-k_xk_y\le0.195$ the physical compression to
$$
 P\oplus E\oplus F\oplus\{d\in D:R^*d=0\}
$$
has spectral bottom and essential threshold $C(k)$. Its global lower bound is $C(0)$. The kernel contains the [previous one](../independent-parents/README.md). To see strict inclusion, place an adjacent pair and two distant isolated centers on one vertical line, with nonreference ring counts $1,1,2,2$ and no bridges. Emit from one double occupation to a new vertical neighbor away from the other marks, retaining a nonreference single mode on the actor. For instance use sites 0 and 2 and the face on 1 and 2. The nonzero projection can return only to the chosen support and does so at local count two.

## Form estimate and remaining test

Use $c,\sigma,e_3$ from [the product inequality](../product-return/README.md). Let $D_*$ project onto five-mark supports admitting deletion of a nonisolated vertex to leave four marks of span at most one with at most one adjacency. This definition tests geometry only. On all vectors in the comparison,
$$
\begin{aligned}
 \langle\psi,(H-C(k))\psi\rangle\ \ge &\sigma\|e_3\|^2+(0.2714-c)\|p\|^2+0.0496\|Jp\|^2\\
 &+(0.297-c)\|(1-D_*)d\|^2+(0.321-c)\|D_*d\|^2
 +2\operatorname{Re}\langle (1-J)p,R^*d\rangle .
\end{aligned} \tag{1}
$$
For the global test use $C(0)$ and the smaller $c$. In particular at $q\le0.00015$ a negative direction relative to $C(k)$ requires
$$
 \|R^*d\|^2 > 0.0192\left(0.0448\|(1-D_*)d\|^2+0.0688\|D_*d\|^2\right).
$$
The earlier necessary conditions on the larger return maps still hold separately. Parents with two or more adjacencies, wider parents and unrestricted spin binding remain open.

## Replacing complete local blocks

Start before spending the four-to-five gains in the [full product proof](../product-return/README.md#remaining-four-to-five-map). At each marked actor freeze all other rings and all nonincident bridges. Write $n$ for its ring count plus its incident bridge count, $b$ for the mask of occupied incident directions and $p_i=0$ for an alternating actor, $p_i=1$ otherwise. A reference leaf is alternating and has one occupied incident bridge. Of the directions $f$ to marked neighbors, let $e$ point to reference leaves forced to remain by retaining their incident bridges. Deleting the actor and its incident bridges leaves $k=m-1-|e|$ persistent marks at grade $m$. These spectators and $n$ are fixed by the local action.

A nonzero local action preserves the acting mark and can only toggle one neighboring mark. In particular a fixed grade preserves the whole support. A new fifth mark is a reference leaf. The physical emission on the actor is half the sum of the two facing removals and vanishes on the alternating line. We keep it in the same matrix as the incident exchanges.

Every joint matrix joining different mark counts uses an actor at span at most one or a **middle** actor at span two. No such actor is used in an exterior product inversion or in the outward crossing charge, both of which use only extreme actors at span two. When a new leaf first attains span two from span at most one, its supplying actor is in the middle. We separately tighten two diagonal prices at extreme actors and recheck the full product response.

## Three persistent spectators

Take a four-mark support of span at most one with at most one adjacency. If $k=3$, all three other marks persist. At five marks with the same $k$, there is exactly one forced leaf. Deleting it identifies the four-mark support unambiguously. Join every such parent block to all its five-mark targets. This decision uses only the spectator data.

Let $a$ be the mask of directions to persistent neighbors, of size zero or one. The parent block has $b\subseteq a$. Its children have one additional occupied direction outside $a$. All directions are allowed because the original span is at most one. These are exactly the raw star states with $|b\setminus a|\le1$, omitting the alternating actor when $b$ is empty. The joint lower prices in [the table](prices.txt) have key $(1,n,a,0,b,p_i)$ reduced by rotations and reflections. This block keeps all internal exchanges and the transfers from **every** incident mask in the parent.

## Two persistent spectators

The remaining possible emitter in $J$ is the endpoint opposite an alternating leaf. Its original edge is occupied. Clearing that edge leaves this actor and two isolated nonreference spectators, all pairwise nonadjacent, of span at most one. Fix this three-center base. There are no spectator bridges and the two spectator counts sum to $5-n$.

At $n=1$ the emitter ring is empty. Use a joint block for all $2\le n\le5$, distinguishing both possible spectator splits at $n=2$. These exhaust the possibilities.

Call a direction live if appending its leaf to the base gives span at most one and exactly one adjacency. The block consists of the base at $b=0$, all single occupied directions and a pair of occupied directions whenever at least one is live. Retain the entire action through four marks. A single direction couples to the pair only when that single direction is live. In particular the pair receives both returns coherently when both are live. Within a fixed pair the action keeps both bridges, since both leaves are forced. No direction omitted from this construction could carry a selected high-occupation return of the old rule at this actor, which requires $k=3$.

The prices in physical units for a live single with nonreference actor and a pair are as follows.

| $n$ | Live single | Pair of span at most one | Pair of span two, base in one column | Pair of span two, base in two columns |
|---|---:|---:|---:|---:|
| 2, spectators 0 and 3 | $-0.100$ | $-0.260$ | $-0.140$ | $0.380$ |
| 2, spectators 1 and 2 | $-0.050$ | $-0.280$ | $-0.100$ | $0.380$ |
| 3 | $0.267$ | $0$ | $0.420$ | $0.520$ |
| 4 | $0.600$ | $0.660$ | $0.660$ | $0.660$ |
| 5 | $0.600$ | $0.800$ | $0.800$ | $0.800$ |

Keep the original [four-mark calculation's prices](../open-crossings/prices.txt) at inactive singles. For a live single with alternating actor, possible only at $n=2$, use $0.006$ for spectator counts one and two, and keep the original $0.156137$ for counts zero and three. In the latter case the row check uses the smaller $-0.100$. Both endpoints of an occupied edge may be alternating. In particular the count split one and two can give **two** prices of $0.006$ on the same parent. We test that row as well.

The base with $b=0$ keeps the original price except at $n=2$. Two independent three-mark sums check this discount.

* At counts $0,2,3$ the three prices are $-0.052817,-0.210,0.563244$. Their sum is $0.300427$.
* At counts $1,2,2$ the three prices are $0.023893,0.124,0.124$. Their sum is $0.271893$.

These are lower bounds even if some actors have no live directions, since the old no-bridge price $0.188338$ at local count two is larger than either discounted one.

For a one-column base, test every nonempty subset of the six directions as live. A pair has span two exactly when its directions meet both the left and right outward masks $12$ and $33$. For a two-column base orient the interior to the right. Live directions are then a subset of mask $51$. A pair containing a live direction has span two exactly when it meets mask $12$. Pairs with neither direction live are decoupled and can be dropped by compression. At $n=4,5$ the pair price is constant, so tests for all masks up to dihedral symmetry suffice. This gives $78+78+78+12+12$ integer tests.

## An extra price at each end

The last occupation split, with one and two spectator particles at $n=2$, requires accounting for configurations with a reference leaf in each extreme column. We can increase their prices while retaining the full physical response.

Use the [extreme-actor proof](../product-return/README.md#inverting-the-local-five-mark-remainders). At a span-two support, assume an extreme column has a single marked actor. Suppose it has just one marked neighbor, an inward one, and no forced neighbor. After orientation, $f=1$ or $32$ and $e=0$. There is no seam outside this actor on its side. At $n=2$ assign an additional $0.2$ to the alternating actor with that occupied bridge. The subtracted amount in the doubled integer matrix is $2\cdot 6\cdot200000$, since the raw alternating vector has squared norm six. The column label is $64f$.

The checker proves the modified local residual still dominates $12I$ at the integer scale and reruns [all the signed inversions](../product-return/response.py), using the more expensive subtraction whenever the same block is requested. The response bounds are unchanged, including the total debit below $0.024704$. The matrices continue to reserve all old gains. Consequently the added prices can be used simultaneously at both ends without altering $\sigma$.

## Remaining prices and verification

The [verifier](actors.py) enumerates all four-mark supports of span at most one with at most one adjacency, and all supports in $D_*$. It uses the [same support representatives](../five-contact/README.md#the-diagonal-block-and-its-gains-per-leaf) including separated components. Deleting a candidate leaf only asks for adjacencies and horizontal coordinates, both preserved by this representation. Enumerate every occupied edge subset, every assignment of ring counts with total particle count $m+2$ on marked rings and occupied bridges, and every possible alternating label. A one-particle ring can be alternating at a mark only with an occupied incident edge.

* For a three-spectator block at five marks the forced leaf specifies the parent without ambiguity. For a two-spectator block the actor must have two forced neighbors and no other marked neighbor. At least one forced leaf must be deletable to give the required one-edge parent. This implies the two other spectators are independent of each other and of the actor. The base, the active pair and their prices are thus unambiguous, including when both deletions qualify.
* Elsewhere on $D_*$ use the [earlier five-mark inequality](../five-contact/README.md#the-diagonal-block-and-its-gains-per-leaf) at extreme actors of span two. Retain its full gains for the old direction rule. For all other unused actors take a fixed-support star with $e\subseteq b\subseteq f$. Its key is $(0,n,f,e,b,p_i)$. Deduct the entire old high-occupation gain $s(n,|f|)$ whenever $k=3$ and $4\le n\le6$, even if unused. For fixed support the labels of forced neighbors are determined by the spectator. Thus the combined and unused stars do not split a fixed-support interaction.
* On the enumerated four-mark parents keep the previous price at an unused actor. This can only occur at $k=2,n=1$, with an empty ring and thus no emission.
* Beyond the enumerated supports keep the prior bounds and selection costs. An old selected return touching a new joint block is already included there. An old selected return paid separately always has its own gain, since a three-spectator return through that actor has a unique forced leaf and hence a unique parent support and incident mask. The two-spectator transfers cannot consume this gain. The original parent allowance thus still works outside the enumerated parents.

All changed actor prices are summed on common word labels. This gives at least $0.321$ on the enumerated four-mark parents and $D_*$, with the possible base discount accounted for separately. Outside those supports the previous floors $0.2714$ on $P$ and $0.297$ on $D$ suffice. All nonzero returns to $J$ have been included, while the remaining unselected transfers give precisely the signed term in (1). The same [fiber and escaping-product argument](../product-return/README.md#remaining-four-to-five-map) proves the asserted thresholds.

### Replay

Run from the repository root with assertions enabled, NumPy and SciPy.

```sh
bash research/product-return/run.sh quick
OPENBLAS_NUM_THREADS=1 python3 -B research/adjacent-parents/actors.py
```

The table holds integer millionths in lexicographic order of the canonical keys. Numerical fitting supplied the candidates. For each star the checker starts with the doubled [physical mask matrix](../matched-cutoffs/four/direct.py), changes to orthogonal integer ring modes and subtracts twice the claimed diagonal prices times the mode squared norms. Positivity uses [integer Gram residuals](../matched-cutoffs/continuum.py). Before these tests the raw entries have magnitude at most 54, each mode uses at most six entries of magnitude at most two, and its squared norm is at most 12. Prices have magnitude below 20 in physical units. The matrix operations fit signed 64 bits. For repeated rows of price keys the smallest fixed contribution is sufficient. There are 371 table entries, 125 star tests in addition to the 258 two-spectator tests, and 13,895 different row constraints after merging. The computed minimum on these rows is 321226 millionths.
