# Two disjoint edges or a path in the four-mark parent

We extend the [one-adjacency comparison](../adjacent-parents/README.md) with its full product response, physical hopping and the same individual donor rules. Work at unit exchange. The new parents have horizontal span at most one, **two** adjacencies and no occupied bridge. Their marked graph is either two disjoint edges or a three-vertex path and a singleton. Both geometries and all relative heights enter the same calculation.

At these parents let $J_H$ project onto configurations with at least three particles on one ring. In increasing order of counts the seven profiles are
$$
 (0,0,0,6),\ (0,0,1,5),\ (0,0,2,4),\ (0,0,3,3),\ (0,1,1,4),\ (0,1,2,3),\ (1,1,1,3).
$$
They account for 74 of the 84 ordered count assignments. Let $J_L$ project onto the other ten, with profiles $(0,2,2,2)$ and $(1,1,2,2)$. Write $J$ for the earlier projection through one adjacency, including its parents with occupied bridges.

Split $J_L=J_0+J_1$ according to those two profiles in order. Use $T_b$ from the [five-mark direction rule](../five-contact/README.md#the-direction-rule). For the new low-count profiles every direction belongs to $T_b$. Put
$$
 R^*=(1-J-J_H-J_L)T_b^*,\qquad S_i^*=J_iT_b^*,\qquad (\rho_0,\rho_1)=(0.607,0.645) .
$$

On the full space $P\oplus E\oplus F\oplus D$ of the [product-return comparison](../product-return/README.md), with its $c,\sigma$ and $e_3$, we obtain
$$
 \langle\psi,(H-C(k))\psi\rangle\ge
 \sigma\|e_3\|^2+(0.2714-c)\|p\|^2+(0.2894-c)\|d\|^2
 +2\operatorname{Re}\langle p,R^*d+\sum_{i=0}^1(1-\rho_i)S_i^*d\rangle . \tag{1}
$$
In particular the physical compression to $R^*d=S_0^*d=S_1^*d=0$ has bottom and essential threshold equal to $C(k)$ for $q=k_x^2+k_y^2-k_xk_y\le0.195$. At every momentum the same form comparison holds with $C(0)$ and the constants for that case. Equation (1) keeps the signed sums over all unresolved parents, even on inputs violating both conditions. With $q\le0.00015$ a negative direction relative to $C(k)$ would require
$$
 \|R^*d\|^2+0.154449\|S_0^*d\|^2+0.126025\|S_1^*d\|^2>0.0267^2\|d\|^2.
$$
Indeed the three images are orthogonal. Complete the square in $p$ and use $(0.2714-0.2522)(0.2894-0.2522)>0.0267^2$.

This enlarges the earlier kernel strictly. In a single column put four marks at heights $0,1,5,6$. Use nonreference rings with counts $0,0,3,3$ and empty bridges. Emit at the last site toward height 7, choosing the three particles to include exactly one of the facing sites. The nonzero output has one alternating leaf and can lose a mark only by returning to this parent. This return is outside the earlier high-count rule. For a path use heights $0,1,2,6$ instead. The two comparisons give strict inclusion also in momentum fibers, since this one-bridge output has a unique parent up to translation.

The remaining target includes the two low profiles at full strength, two-edge parents with occupied bridges, and parents with more adjacencies or already spanning three columns. The estimates concern the specified compression. Unrestricted binding remains open. This is a computer-assisted research proof outside Lean.

## Keeping the inactive incident masks

Use the [local star reduction](../adjacent-parents/README.md#replacing-complete-local-blocks). Hold fixed all other rings and nonincident bridges of a marked actor, keeping the actor's total count $n$ including incident bridges. For a parent in $J_H+J_L$ all other marks persist. There are three such spectators, all nonreference. The spectator carries no occupied bridge. Their positions with the actor determine the two-edge base. Let $a$ be the mask of directions to persistent neighbors. Let $g\subseteq a$ select neighboring rings carrying at least two particles, taking $g=0$ unless $n=1,2,3$.

The joint star consists of all incident masks $b\subseteq a$ and all masks with exactly one direction outside $a$. All directions fit since the base has span at most one. At four marks keep the entire star, including couplings to occupied masks. At five marks keep all exchanges preserving the additional direction. Across grades retain **only** transfers from $b=0$ and their reverses. A nonzero emission from this mask adds a unique forced leaf. Conversely in a five-mark block of this type the unique forced direction identifies the four-mark support independently of the actor ring mode and the remaining incident mask. Deleting the actor and its incident bridges identifies all three spectator counts. Consequently the parent profile for $b=0$ is fixed on this joint block.

Our [price table](prices.txt) uses keys $(2,n,a,g,b,p_i)$ with $p_i=0$ for the alternating mode and $1$ otherwise, up to dihedral symmetry. There are three important restrictions on their use.

1. At every nonempty $b\subseteq a$ the four-mark price dominates the original [crossing price](../open-crossings/prices.txt). This is checked individually. An earlier selected transfer from this mask may still spend its original allowance.
2. In the five-mark sector, if $b$ contains a persistent direction, reserve the **entire** high-count gain whenever $n=4,5,6$. This includes every previous selected emission from an inactive four-mark mask in this block. When $b$ consists only of the forced direction, the old selected transfers are already present in the joint calculation. A low profile cannot have such a selection.
3. The actor is always interior in the sense of the [product proof](../product-return/README.md#inverting-the-local-five-mark-remainders). When the added direction first yields span two it is the actor in the middle column that supplied it. Thus the new joint star never uses a remainder charged to the exterior or a crossing.

## Low profiles and the simultaneous comparison

For a low profile take $\rho=\rho_i$ for that profile and split the same joint comparison differently. Write its positive remainder, after prices, as
$$
 \begin{pmatrix} A-X&T^*\\T&B-Y\end{pmatrix}\succeq0
$$
with $A$ on four marks, $B$ on five marks, and $X,Y$ the proposed prices. The earlier four-mark test gives $A-\Pi\succeq0$ with its original prices. Apply congruence by $\operatorname{diag}(\rho I,I)$ and add $(1-\rho^2)(A-\Pi)$ in the first sector. This pays $\rho T$ while keeping $Y$ and the four-mark price $\rho^2 X+(1-\rho^2)\Pi$. It still dominates $\Pi$ on all inactive masks. At $b=0$ sum the new prices over the four actors of the actual word. The check uses the same $\rho$ on the whole low profile. The result is at least 0.2714. For a high profile apply the joint comparison at coefficient one on every actor.

For clarity, the [verifier](two.py) includes **all** five-mark supports admitting deletion of a nonisolated vertex to leave a base of span at most one with at most two edges. This is the only enlargement of the support enumeration. For every such support it checks every occupied bridge subset, count split and possible reference flag. It uses the previous three-spectator joint blocks at zero or one edge with updated prices, the previous two-spectator blocks at their checked prices, and the same rule for extreme actors and unused fixed-support stars. Their proofs, gains and product-response charges still apply. In particular a two-spectator block is active only under the earlier one-edge rule. Type 0 and type 1 price keys have the [previous meanings](../adjacent-parents/README.md#remaining-prices-and-verification). Elsewhere keep the previous estimates. The earlier three-mark discounts are unchanged.

The common floor on the enumerated five-mark sector and the earlier four-mark parents is 0.289429. The new low profiles have four-mark floors 0.272839 and 0.272037 at the displayed strengths. The high profiles have floor at least 0.293510. The same checks give a lower bound of 0.283275 when using 0.60 for both low profiles. Outside the enumerated five-mark supports the earlier 0.297 floor applies. At any other four-mark parent, all changed prices dominate their old values, so the original direction allowance remains valid. Any prior selected transfer that is paid separately retains its full gain, since a fixed actor with one forced leaf has just one possible parent support and incident mask. Thus the only omitted part is precisely the last term in (1). The [fiber and escaping-product argument](../product-return/README.md#remaining-four-to-five-map) proves the claimed thresholds.

## Replay

Run from the project root with assertions enabled, NumPy and SciPy.

```sh
bash research/product-return/run.sh quick
OPENBLAS_NUM_THREADS=1 python3 -B research/two-adjacencies/two.py
```

Numerical optimization only supplied the prices. The 865 entries are integer millionths in lexicographic order. There are 55,572 merged row checks, including the inactive mask comparisons, and 214 joint and fixed-support integer tests in addition to the old two-spectator and extreme-actor checks. Repeated price rows keep the least constant. The local changes of basis use at most six entries of magnitude at most two per column, original entries bounded by 54, squared mode norms at most 12 and prices smaller than 20 in magnitude. Thus all products before the [integer Gram test](../matched-cutoffs/continuum.py) fit signed 64 bits. The arithmetic for mixing prices and summing rows uses Python integers.
