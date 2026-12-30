# Opening all independent four-mark parents in two columns

In the [full product comparison](../product-return/README.md), delete every remaining equation on a four-mark parent of horizontal span at most one whose marks are pairwise nonadjacent. This includes openings to a third column at any local occupation. There is no vertical cutoff. The proof is outside Lean.

Let $I$ project onto those parents in $P$ and set $T_{\rm rem}^*=(1-I)T_b^*$. Use the same $P,E,F,D$, one allowed donor rule and the same $q,c,\sigma$ as in [the product bound](../product-return/README.md). On
$$
 P\oplus E\oplus F\oplus\{d\in D:T_{\rm rem}^*d=0\}
$$
the spectral bottom and essential threshold are $C(k)$ for $q\le0.195$. The global lower bound is $C(0)$ at arbitrary momentum. The new kernel strictly contains the earlier one. For example take four well separated centers on a vertical line with nonreference rings of counts $2,2,1,1$. Emit from one doubly occupied ring onto a vertical bridge to a new reference neighbor. For example, start that ring on sites 0 and 2, emit on the face with sites 1 and 2 and project the remaining site vector onto the nonreference modes. This projection is nonzero. Only the new mark can be erased, and its return has nonzero overlap with the chosen parent in $I$ at local count two.

## Estimate before imposing the kernel condition

Let $S$ project in $D$ onto supports of span at most one whose induced nearest-neighbor graph consists of one edge or a path of two edges, together with isolated vertices. Write $p_0=Ip$, $p_1=(1-I)p$. On **all vectors** in the comparison,
$$
\begin{aligned}
 \langle\psi,(H-C(k))\psi\rangle\ \ge\
 &\sigma\|e_3\|^2+(0.32-c)\|p_0\|^2+(0.2714-c)\|p_1\|^2\\
 &+(0.297-c)\|d\|^2+0.023\|Sd\|^2
 +2\operatorname{Re}\langle p_1,T_{\rm rem}^*d\rangle .
\end{aligned} \tag{1}
$$
As before use $C(0)$ and the smaller $c$ at arbitrary momentum for the global test. At $q\le0.00015$, completing the square shows that lowering below $C(k)$ requires
$$
 \|T_{\rm rem}^*d\|^2>
 0.0192\big(0.0448\|d\|^2+0.023\|Sd\|^2\big).
$$
This requires a norm larger than $0.0293\|d\|$, and larger than $0.036\|d\|$ if $Sd=d$. The earlier conditions on the unprojected map still hold separately. Unrestricted spin binding remains open.

## Geometry of the couplings

Use $H_x,q_x,u_x,p_x,g_x$ from the [five-mark estimates](../five-contact/README.md#the-diagonal-block-and-its-gains-per-leaf), with $p_x$ the local five-mark price. A parent in $I$ has no occupied bridge. It cannot exchange with any other part of $P$, since it can only add a mark or keep its support. Within five marks the entire support is fixed. No word of span at most one reaches $E$ or $F$ in a single step. Thus we can take the entire $I,S$ diagonal blocks out of the old price argument without changing the exterior estimates. In particular $I$ consists of isolated no-bridge blocks for each actor compressed to $P$, so none of the old price remainders couples to $I$.

Opening from $I$ inside two columns produces a star centered on the new mark with pairwise nonadjacent arms. There are at most two arms, since the only independent triples around a hexagon alternate and both span three columns. Thus the result belongs to $S$. In a one-edge graph erasing either leaf leaves an independent parent. On a two-edge path erasing the middle vertex gives an independent parent, while erasing either arm leaves an edge. Any selected return to $p_1$ from $S$ therefore uses the middle actor of the path, with one forced leaf and degree two.

Opening from $I$ into a third column adds an extreme mark $y$ to a middle actor $x$. Of the two inward neighbors of $y$, one is $x$ and the other is adjacent to $x$, so the latter cannot be marked. The graph has just the edge $xy$ and three isolated vertices. Thus $x$ is the unique nonisolated middle vertex.

## Local actor bounds

Freeze all rings other than the actor's, and all nonincident bridges. Take the physical action on $I$ and $S$, including their mutual transfers. Also include the action of the middle actor $x$ on the span-two targets just described **where $y$ is a forced leaf**, with its transfers to $I$. This last allocation is only of $H_x$. Within this support the forced condition is fixed by the spectator.

* In a block meeting $I$, the actor can have no bridge or a single bridge to a new reference leaf in any allowed direction. A second such edge would create a sixth mark. The same single-bridge restriction suffices for degree-zero and degree-one actors in $S$ not coupled to $I$.
* At the central actor of a two-edge path the directions have separation two or three on the hexagon. This actor cannot reach $I$ from that support. Its block in $S$ is a compression of the full star on these two directions.
* Blocks not meeting $I$ can be tested on each five-mark support separately, even when their spectators coincide, by conservation of support within five marks.

The [integer checks](independent.py) give $H_x\succeq0.16q_x$. For a two-direction central actor they leave, in addition, the full gain $s(n,2)$ at $n=4,5,6$ for the [selected emissions](../five-contact/README.md#the-direction-rule). Here $n$ counts ring and incident particles. The tests take principal submatrices of the doubled physical [star](../matched-cutoffs/four/direct.py), keeping all ring modes. For $n=0,1$ positivity and $q_x\le0$ suffice. The other counts are at most seven. Each integer matrix tested at this step is a linear combination of the star, its diagonal charge and identity, with entries below $10^8$ in absolute value. The [Gram residual test](../matched-cutoffs/continuum.py) proves the signs. Summing $0.16q_x$ gives $0.32$ on both $I$ and $S$ at total excess two.

## Targets in three columns

Only the middle actor $x$ just allocated needs a change to the comparison outside $S$. It has no outward crossing debit and is never used in the product inversions, which apply at extreme actors. Its one forced direction identifies a parent in $I$, so no selected return to $p_1$ spends this gain. Keep the old bounds at the other four actors, including the complete exterior response, and use $0.16q_x$ in place of the old local bound. The isolated prices are at least $0.139850$ each, and the extreme price at $y$ is at least $0.071138$. The local Gram tests recheck these prices. Since $u_x\ge-1$, $q_x\ge-1/2$, $\sum q_i=2$ and $\sum u_i=0$, the resulting floor before the other actors' gains is at least
$$
 2(0.14)+3(0.139850)+0.071138-0.4-0.01=0.360688.
$$
On all other words outside $S$ keep the earlier $0.297$ floor. The gains for selected transitions to $p_1$ are available everywhere, including on $S$ by the central-actor calculation. The old direction rule pays for these from the corresponding parent prices, preserving $0.2714$ on $p_1$. All returns to $p_0$ are already included in the physical actor matrices. This proves (1). The fiber and essential-threshold arguments are unchanged.

## Replay

From the repository root with NumPy and SciPy, run

```sh
bash research/product-return/run.sh quick
OPENBLAS_NUM_THREADS=1 python3 -B research/independent-parents/independent.py
```

For regeneration of the exterior tables use the [full product replay](../product-return/README.md#replay).
