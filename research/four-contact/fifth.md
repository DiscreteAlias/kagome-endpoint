# Necessary weight above four marks for unrestricted pairs

How much of the charge-two wave function must extend beyond the first four marks? At the Heisenberg point the following probability bounds allow arbitrary support and arbitrarily many marked centers.

| Normalized input | Probability on five or more marks |
|---|---:|
| Energy at most $0.2522$ | $>0.1117\%$ |
| Lower limit on a minimizing sequence with infimum at most $0.2522$ | $>0.4332\%$ |

The first statement also holds for mixtures. The second applies to the whole plane and in particular to every momentum fiber with $q=k_x^2+k_y^2-k_xk_y\le0.00015$. This includes the [off-axis test point](../matched-cutoffs/four/README.md). Indeed two separated packets give an upper bound on the unrestricted infimum. The [dispersion check](verify.py) gives $C(k)\le C(0)+0.098200573154\,q$ on $q\le0.195$ and hence $C(k)<0.2522$ on the smaller region.

The restriction on probability is necessary both for a possible bound state and for sequences describing separated particles. It cannot distinguish those possibilities by itself.

## Matrix bound at four marks

Write $P_i$ for the projection to exactly $i$ marks, $K$ for the compression of $H$ through four marks and $C=P_5HP_4$ (extended by zero on lower grades). This $C$ denotes a map, distinct from the dispersion $C(k)$. In physical units,

$$
 K\succeq gI+tC^*C,\qquad g=0.2658,\quad t=0.079992.
$$

We trade some of the [four-mark floor](README.md#local-lower-bounds) for a bound on the whole transition to five marks. A fifth mark appears when an actor puts a particle on an unoccupied bridge to an unmarked neighbor. The new ring is in the alternating reference mode. The transition amplitude is $J_h/2$ for direction $h$, where $J_h$ is the sum of the two facing site removals.

As in the [three-mark response](../matrix-response/triple.md#counting-every-competing-parent), group paths to each output word by which vertex was last added. That vertex must be a reference leaf, meaning a ring in the alternating mode incident to just one occupied bridge. A choice of vertex fixes its edge, actor and parent support. Combine all amplitudes from that parent before applying Cauchy–Schwarz with the number of reference leaves. This bounds the squared total by that number times the sum of the squared parent amplitudes.

For one parent support and one outward edge, freeze the spectator and the old occupied bridges. The opening adds one leaf, preserves the leaf status of every old spectator, and may turn the actor into a leaf. This last case requires an empty incident mask $b$ and two particles on the actor before lowering. Its contribution is projection onto the alternating vector $v$ with $\|v\|^2=6$ after lowering. Thus an upper bound on $24C^*C$ is the sum of local forms with one term per outward edge,

$$
 6(1+\ell)J_h^*J_h+\mathbf1_{\{b=0,\ n=2\}}J_h^*vv^*J_h.
$$

Here $\ell$ bounds the number of spectator leaves and $n$ counts the actor's ring and incident particles. The factor six includes the square of the physical hopping coefficient. Within a fixed parent support distinct new edges give orthogonal outputs, as do distinct spectator words and old bridge masks at a fixed edge.

In the [star enumeration](spectators.py), take the maximum number of spectator leaves over every four-mark realization of each price label with a nonreference actor. This suffices because $J_hv=0$ on a reference actor, including when that ring is marked by another bridge. For each star, insert the raw form $A$ above only on columns with three other marks after restoring $b$, and sum over directions outside $F_0\cup b$. All other columns receive zero. The original star still acts across different masks and grades.

With [new prices](fifth.txt) in millionths the [integer test](fifth.py) proves
$$
 10^6 H_*-6666 A-2\operatorname{diag}(d_i X_i)\succeq\operatorname{diag}(d_i).
$$
Here $H_*$ is doubled and $d_i$ are the raw squared norms as in [the contact proof](README.md#local-lower-bounds). Each $J_h$ has norm at most two and the raw basis vectors have norms at most $\sqrt{12}$. With $\ell\le3$, the six contributions to an entry of $A$ together have magnitude below 10,000. The integer Gram check uses the same size guards as for the contact. The minimum price sums at grades one through four are $265861,265843,265825,265808$ in millionths. Summing the stars gives $g$ and $t=24\cdot6666/(2\cdot10^6)$. Finite relative tests pass to each fiber by the same growing-box argument as for the contact.

## From the lower bound to probabilities

For a normalized trial $\psi$ let $x=P_{\le4}\psi$, $r=\|x\|^2$, $p_5=\|P_5\psi\|^2$, $u=\|Cx\|$ and $E=\langle H\rangle$. One triangle changes at most one mark. Positivity tested on $\psi-sx$ with $0<s<2$ gives

$$
 E\ge (2s-s^2)(gr+tu^2)-2su\sqrt{p_5}
 \ge (2s-s^2)gr-\frac{s}{t(2-s)}p_5 .
$$

This affine estimate extends to mixtures and the closed energy form. With $s=0.95$, use $p_5\le1-r$ and $E\le0.2522$ to obtain the first row.

Along a sequence approaching the infimum $e\le0.2522$, positivity of $H-e$ gives $\langle x,(H-e)\psi\rangle=o(1)$ by Cauchy–Schwarz, since $K$ is bounded. It follows that

$$
 (g-e)r+tu^2\le u\sqrt{p_5}+o(1),\qquad
 p_5\ge4t(g-e)r-o(1).
$$

Using $p_5\le1-r$ again gives the second row. If $r$ itself tends to zero, these inequalities allow $p_5$ to vanish as well. The table controls the total tail.

Run `bash research/four-contact/run.sh quick` from the repository root. The [fifth-opening log](fifth.log) gives the integer floors and both rational probability tests. This research calculation is outside Lean.
