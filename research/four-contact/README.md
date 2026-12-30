# Four-mark contact with two dressed packets and occupied crossings

At the Heisenberg point the two-excess problem has two useful comparisons and an unrestricted probability estimate.

* **Any four marks.** In the whole plane, at all momenta and with no support restriction except at most four marks in total, $H^{(2)}_{\le 4}\succeq 0.2768 I$. Thus even the [level below the four-mark continuum](../matched-cutoffs/four/README.md) costs over $0.0246154$ more than two separated [dressed packets](../dressed-packets/README.md) at zero momentum. A trial with four marks alone cannot establish binding below the unrestricted global two-packet threshold.
* **Four marks at contact, full packets at infinity.** In each of the two spaces below, the spectral bottom and the bottom of the essential spectrum both equal the separated energy $C(k)$ for $q=k_x^2+k_y^2-k_xk_y\le 0.195$. This includes the off-axis test point. At every other momentum the bottom is at least $C(0)=2U_{\rm d}\simeq 0.25218457288446$. These statements survive multiplying the direct coupling from products into the core and its adjoint by a real factor of magnitude at most $1.07$.

For [unrestricted pairs](fifth.md) approaching the plane infimum, more than 0.4332% of the probability must lie above four marks in the limit. This also holds in every momentum fiber with $q\le0.00015$.

These are computer-assisted results outside Lean. The first comparison allows arbitrary geometry. The second permits many more marks but constrains how the two clouds approach and cross. Neither settles unrestricted binding.

## Which states are included?

Use the [orthogonal ring and bridge words](../matched-cutoffs/separation.md#model-and-operators). A mark is a changed ring or an endpoint of an occupied bridge. Count every marked center once. Write $R$ for the difference of the extreme horizontal coordinates of marked centers. Always impose total charge two.

1. Take every word with $R\le 2$ and at most four marks, with independent complex amplitudes. This core has no vertical cutoff, connectivity requirement or allocation of charge to the two sides.
2. Include the [product exterior](../dressed-contact/README.md#subspace) $E$ at $R\ge3$ with arbitrary coefficients $z_{a,b}$ on the first and last marks. The packet on each side is restricted to span at most $\min(4,\lfloor(R-1)/2\rfloor)$, then normalized. At $R\ge9$ both have all 2,475,348 terms. Use the original seven grade multipliers, with the right packet spatially inverted. This fixes the [separated dispersion](../dressed-contact/README.md#exterior-dispersion-and-boundary-surplus) $C(k)$.
3. Add the [occupied crossings](../overlap/README.md#definition-and-boundary-transitions) $F$ at $R=3,5,7,9$, with independent amplitudes. Either donor rule works separately. At $R=3$ **also admit words with fewer than six marks when both outside columns are protected**. A protected column has at least two marks or its only mark cannot be erased by emptying a single inward bridge. The latter test excludes precisely an alternating reference ring with exactly one occupied incident bridge leading inward. As in the crossing estimate one can impose any fixed finite mark cap of at least 15 on $F$ and then take the union in the form sense.

A nonzero triangle term keeps its acting center marked and can erase at most one other mark. Thus a protected small word cannot shrink inward, and a word with at least six marks cannot fall to four. This proves zero coupling between $F$ and the core. The protection condition is unchanged by the occupation observable $N$ in the crossing estimate, which acts only at internal columns. The bound there on the whole of $H_F$ still applies. For the cost of transitions into $F$, use the same formula with the source grade filter dropped entirely.

For example, put the extreme marks at $(0,0)$ and $(3,0)$. Use the left row `-53904 0 0 1 1 0 7` and its inverted copy on the right. The outside rings are vacant and the two inner rings each have three particles. Move from $(1,0)$ onto the bridge to $(2,0)$ and select mask 6 on the left. Of the two facing sites only site 0 can be added to mask 6, so the only precursor has mask 7. The product amplitude gives a nonzero transition to a protected four-mark word. Under the assigned-direction rule a second transfer from $(2,0)$ to the bridge ending at $(1,1)$ can take site 3 from the inverted mask. Now both packets have supplied a crossing particle. The [longer path](../overlap/README.md#a-path-from-the-actual-product-to-mixed-supply) works with the other donor rule.

## Local lower bounds

Use the [six triangles of each star](../matched-cutoffs/five/exterior.md) with the ring at its center as actor. Every triangle belongs to one star. The actor and its six incident bridges have fixed particle number $n$. Freeze everything else, erasing those bridges temporarily to label the spectator.

* $k'$ counts persistent marks other than the actor. Let $F_0$ mark the directions of persistent neighbors.
* On this mask keep a second mask $G_0$ for neighbors with at least two particles counting the ring **and all its other occupied bridges**. An implicit reference ring contributes one. Use $G_0=0$ unless $n=1,2,3$.
* Restore incident bridge mask $b$. Require $k'+|b\setminus F_0|<4$ and a marked actor. Let $p=0$ on its alternating ring mode and $p=1$ on all other modes.

The diagonal price $X(n,k',F_0,G_0,b,p)$ is in millionths. Canonicalize the three masks under the same rotation or reflection. The [enumeration](spectators.py) takes every support up to four marks, every occupied edge subset and every ring occupation consistent with charge. Disconnected pieces can be placed far apart because the labels only depend on adjacency inside the marked support. Each connected piece can be rotated or reflected independently. Successive neighbor addition generates every connected piece. This gives 155 distinct star labels, 972 prices and 3,906 different sums over a word.

In the raw orthogonal ring basis write $d$ for the squared norms, and $H_*$ for the matrix of the **doubled** local energy form. On each triangle with $j$ particles the diagonal is $j^2$ and every allowed exchange has entry one. The [verifier](verify.py) checks

$$
 Q_0=10^6 H_*-2\operatorname{diag}(d_i X_i)\succeq \operatorname{diag}(d_i)\succeq I.
$$

The first lower bound is invariant under changes of orthogonal coordinates induced by the dihedral symmetries. The single-particle mode norms need not all agree. The [integer Gram test](../matched-cutoffs/continuum.py) rounds a proposed factor at scale $2^{15}$ and checks strict diagonal dominance with positive diagonal of the exact residual. Its bounds on row norms and residual entries protect the signed integer products and sums.

| Price file | One mark | Two | Three | Four |
|---|---:|---:|---:|---:|
| [Global](global.txt) | 276874 | 276854 | 276833 | 276814 |
| [With boundary response](coupled.txt) | 271522 | 271501 | 271481 | 271462 |

These are the minimum sums in millionths. We found the prices by numerical optimization. Only the displayed inequalities and the sums are needed for verification. The first row proves the all-geometry assertion. Compressing the second to $R\le2$ gives at least $0.2714 I$ **plus** the sum of the star remainders $Q_0/(2\cdot10^6)$ in their raw coordinates. We now spend some of these remainders on the boundary.

## Return from the product exterior

Only $R=3$ can reach the core. If the left column disappears, its only mark was a reference ring incident to a single bridge. The particle on that bridge moves to the actor $(x,y)$ in the surviving column. The whole surviving left packet is vertical, with $m=1,2,3$ marks including the actor. The unchanged right packet has $r$ marks with $m+r\le4$ and last mark $b$ in column $x+2$. The right departure is the spatial inverse.

Fix the actor and its spectator. A persistent mark two columns to the right excludes all incident bridges to the left in the core. Therefore take the principal submatrix of $Q_0$ with directions 2 and 3 empty. Additional restrictions can be handled by zero extension. No star remainder is spent on both departures. With the same actor, a persistent mark two columns to the left and one two columns to the right cannot coexist in a core spectator. Images on the full core need not be orthogonal.

For fixed right word, let $h$ indicate the persistent right neighbors in directions 0 and 5. Then $|h|<r$ because one mark is in column $x+2$. Let $g\subset h$ specify those neighbors having occupation at least two, with bridges counted as in the star. The remaining left tokens outside the actor and its incident bridges form a list $L$ relative to the actor. These include any remaining vertical bridges. This gives $k_L,F_L,G_L$ for the left part of the spectator. Use the reduced star at labels

$$
 (n,k_L+r,F_L\cup h,G_L\cup g),
$$

clearing the last mask as before. The right word and $L$ recover the complete spectator. The right anchor is uniquely recovered as well.

For that spectator the only possible old left anchors are $a_2=(x-1,y+1)$ and $a_3=(x-1,y)$. Build a two-column integer matrix $V_L$ with rows indexed by the restored vertical bridge mask and raw actor mode. For a departure along direction $i=2,3$ add the packet coefficient times its grade multiplier $v_{m+1}$ times the raw matrix element of the doubled triangle action to column $i$. This is a bilinear form against the raw target coordinate, so no division by the target norm is taken. Sum all amplitudes for the same entry before squaring. Discard rows absent from the reduced star. The [contraction](ports.cpp) gives [899 lists](ports.dat), one line per $L$. After $n,k_L,F_L,G_L,\eta_L$ each triple gives the target label (64 times the bridge mask plus the ring mode) and the two entries.

Write $D=D_1$ for the full squared norm of the width-at-most-one packet, scaled by $6^6$ with grade weights. The other left rings give $\eta_L=6^5\prod_{j\in L,\ j\text{ a changed ring}}(W_j/6)$ for raw squared norms $W_j$. This removes the actor's reference normalization. Thus the incoming bilinear form uses the matrix $\sqrt{\eta_L/(4D)}V_L$ times the normalized right-word amplitude, acting on $(z_{a_2,b},z_{a_3,b})$. The factor $1/2$ converts doubled to physical energy.

Complete squares against the raw star remainders for the given actor and right word. Before multiplying by the squared right amplitude the two-by-two cost is bounded by

$$
 \frac{10^6}{2D}\sum_L\eta_L V_L^*Q_{0,L}^{-1}V_L\preceq \rho_r I.
$$

All allowed $h,g$ are tested. For any rounded integer proposal $Y$ to $Q^{-1}V$, put $T=V-QY$. Since $Q\succeq I$,

$$
 V^*Q^{-1}V=V^*Y+Y^*T+T^*Q^{-1}T
 \preceq V^*Y+Y^*T+T^*T.
$$

Arbitrary-precision integers, both diagonal tests and the determinant give the following bounds.

| $r$ | 1 | 2 | 3 |
|---|---:|---:|---:|
| $\rho_r$ | 0.071689 | 0.079991 | 0.079914 |

Each input coefficient occurs for two actor ordinates. For each fixed $b$ the squared spectator amplitudes at grade $r$ sum to the probability $p_r$ from the [edge data](../dressed-contact/edge.dat). Including the other departure by inversion gives a total cost on the product projection $P_3$ of at most

$$
 4\sum_{r=1}^3p_r\rho_r<0.295511<0.296.
$$

## Comparison with separation

On $q\le0.195$ the [weighted exterior estimate](../overlap/README.md#the-weighted-comparison), with the full debit for $F$ and no grade filter, gives $C(k)<0.2714$, surplus above $0.340$ on $P_3$ and nonnegative surplus everywhere else. The [rational replay](replay.log) checks through $R=10$, after which the difference vanishes. Since $1.07^2\cdot0.296<0.340$, the core cost fits. At any momentum use absolute hopping magnitudes and the zero-momentum comparison to get $C(0)$.

The form estimates pass to fibers by cutting off common translations of finite relative tests in growing squares with the desired phase. The boundary contribution per unit area vanishes. For any fixed mark cap all the operators are bounded. The lower bounds persist on taking the form closure of the increasing union. On the stated momentum region, expanding boxes of relative positions receding to large $R$ have energies tending to $C(k)$. Choosing disjoint boxes gives a weakly null sequence and hence the essential infimum as well.

## Replay

Run from the repository root with Bash, GNU C++17 with signed 128-bit integers, Python 3.10 or newer, NumPy, SciPy, xz and standard Unix tools. Keep assertions enabled.

```sh
bash research/four-contact/run.sh quick
bash research/dressed-contact/run.sh
bash research/overlap/run.sh
bash research/four-contact/run.sh
```

The quick command checks the inequalities with the stored contractions. The three full commands independently rebuild the exterior data, occupied crossings and incoming columns. To reuse an expanded dressed stream set `WAVE` to its absolute path. Each command verifies its SHA-256 digest before use.
