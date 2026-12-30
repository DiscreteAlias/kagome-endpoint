# Two dressed packets with occupied bridges across their common boundary

The [dressed exterior](../dressed-contact/README.md) keeps the centers marked by the two packets in disjoint strips. Here **both packets can put particles on bridges crossing between the strips**. The inner marked columns can overlap on both sides at once. Every allowed word with occupied crossings has its own amplitude, including the amplitudes on the rings and bridges away from the crossings.

Write $E$ for the original exterior and $F$ for the additional states below. Let $P_3$ be the projection onto the original product columns at $R=3$. In units of the physical Hamiltonian, for the momentum invariant $q=k_x^2+k_y^2-k_xk_y$ the result is

$$
 H_{E\oplus F}(k)\succeq C(k) I+\beta P_3.
$$

Here $C(k)$ is the separated energy **with the same full 2,475,348-row dressing** and phase convention as the dressed exterior. The constants are uniform on the indicated regions.

| Region | Both directions available on every bridge | One direction assigned to each bridge |
|---|---:|---:|
| $q\le0.45$ | $\beta=0.334$ | $\beta=0.350$ |
| $q\le0.15$ | $\beta=0.350$ | $\beta=0.365$ |
| $q\le0.01$ | $\beta=0.357$ | $\beta=0.372$ |

These are two separate subspaces. The first is used throughout unless indicated. The estimate with $C(0)=2U_{\rm d}$ and the corresponding constants at zero holds at every momentum.

One consequence is that the [full three-mark core](../dressed-contact/README.md#subspace) can be attached to either space without lowering its separated threshold for $q\le0.45$. Its cost from the previous proof is less than $0.303$ on $P_3$, and multiplying the coupling by $1.02$ raises the cost to at most $0.303(1.02)^2<0.334$. For a four-mark core the table gives the available cost on the very same boundary projection. The [four-mark estimate](../four-contact/README.md) uses a larger crossing space with a narrower momentum region.

The packet strips remain restricted before a crossing is occupied. Small $R=3$ words with occupied crossings are excluded, and the charges on the two sides obey the rules below. This comparison does not determine binding in the unrestricted charge-two sector.

## Definition and boundary transitions

Use the [orthonormal words](../matched-cutoffs/separation.md#model-and-operators) and let $R$ be the horizontal span of their marked centers, including occupied bridge endpoints. For $R\ge3$, $E$ consists of the normalized packet products with arbitrary coefficients on their two extreme anchors $a,b$. The left packet is anchored at the lexicographically first mark and the right is its spatial inversion anchored at the last. Each packet has span at most $\min(4,\lfloor(R-1)/2\rfloor)$. At $R\ge9$ the span restriction removes no rows.

For $R=2w+1\in\{3,5,7,9\}$ take the seam to be all bridges between columns $a_x+w$ and $a_x+w+1$. Write $h$ for the number occupied. In $F$ require $h\ge1$. Temporarily remove the occupied seam bridges and call the charges left in the two strips $1-l$ and $1-(h-l)$. Equivalently each changed ring contributes its occupation minus one and each remaining occupied bridge contributes one to its own side. Require

$$
 l\in A_h=\begin{cases}
 \{0,h\} & h\ \text{even},\\
 \{0,1,h-1,h\} & h\ \text{odd}.
 \end{cases}
$$

For example, with three occupied crossings the two sides can supply two particles and one particle. At $R=3$ require **at least six marks**. An arbitrary finite upper mark limit $M\ge15$ may be used throughout $F$, with the same estimates independent of $M$. There is no vertical cutoff or connectedness condition. The mark limit gives bounded operators, and the form bound also holds on the union over $M$.

In the second variant assign each seam edge going from left to right in direction $(1,0)$ to the left and each in direction $(1,-1)$ to the right. Replace $A_h$ by the requirement that $l$ count the occupied edges assigned to the left. This allows both sides to supply one particle already at $h=2$.

All these words are orthogonal to $E$. A triangle can change only one mark besides its persistent actor. Hence a change in $R$ moves just one horizontal extreme by one. A seam transition cannot move either extreme, because both its endpoints are strictly internal. Conversely, changing $R$ preserves the occupied seam. The middle column of the new even span is one of the former seam columns. That column contains a marked endpoint, whereas in every even product in $E$ the middle column is empty. Thus there is no such coupling between $F$ and $E$. The same reasoning forbids transitions between different odd spans in $F$. A move from $F$ to $R\le2$ would start at $R=3$ with at least six marks and leave at least five. It cannot reach a core capped at four marks.

Consequently the only $E$ to $F$ transition activates a single seam bridge at fixed $R$. All original core transitions are unchanged.

## A lower bound on all occupied crossings together

Fix the horizontal extremes in $F$. There are no matrix elements to another such block in $F$ since that would require changing both extremes or the span. On one triangle write $Q$ for the sum of the three particle removal operators and $j$ for the number of particles. Then $2H_\triangle=Q^*Q+j(j-1)$.

Consider a word with an occupied seam edge $e$ and the output obtained by removing its particle. At either incident triangle the bridge part of $Q$ has coefficient one. A competing input for that output must have exactly the remaining $h-1$ occupied seam bridges and supply the removed particle from the incident ring. At the left triangle this requires $l-1\in A_{h-1}$, at the right it requires $l\in A_{h-1}$. For $h=1$ neither is possible in $F$. For even $h\ge2$ the endpoints $l=0,h$ allow at most one. For odd $h\ge3$ the two elements $0,h-1$ of $A_{h-1}$ are nonconsecutive, again allowing at most one. In the assigned-direction variant only the assigned side could supply the particle.

Thus at least one triangle per occupied bridge has a bridge-removal amplitude free of cancellation, and at $h=1$ both do. At a fixed triangle distinct inputs with that bridge occupied give orthogonal removal outputs. The charge and bridge labels used to exclude cancellation define orthogonal subspaces even when a ring state is a superposition. Summing just these contributions to $Q^*Q$ gives

$$
 H_F\succeq P_{h=1}^{F}+\sum_{h\ge2}\tfrac h2 P_h^{F}\succeq I .
$$

Here $P_h^F$ selects the $h$ occupied crossings in $F$. The estimate bounds the full quadratic form, including transitions that change $h$. Treating the sectors of fixed $h$ separately would omit these transitions.

We can also keep part of $j(j-1)/2$. When $h=1$, the two remaining charges identify the side that supplied the particle. Let $N$ count the occupation of the two ring sites facing that edge on the supplying side. Put $N=0$ on all other sectors. Since $j=1+N$ on this triangle, $j(j-1)/2\ge N$, and hence $H_F\succeq I+N$. This observable preserves the allowed space. It changes neither the bridge configuration nor the ring particle count, and the ring is already marked by the occupied bridge.

## Bounding the coupling to the new directions

Let $D_{u,m}$ be the squared norm of the part of the left packet with span exactly $u$ and $m$ marks. Use the scale $6^6$ and include the square of the [grade multiplier](../dressed-packets/README.md#trial-selection). Write $D_w=\sum_{u\le w,m}D_{u,m}$. For a direction $s$ let $L_s$ remove a particle from either of the two ring sites facing that bridge, with the two operators added. Set $S_{w,m}$ equal to the expectation without division by the norm, in the exact span $w$, grade $m$ part of the left packet, of

$$
 \sum_{z_x=a_x+w}\big(L_{0,z}^*L_{0,z}+L_{5,z}^*L_{5,z}\big).
$$

Here directions 0 and 5 are $(1,0)$ and $(1,-1)$. The scale and multipliers are the same as for $D_{u,m}$. Since each $L_s$ kills the alternating reference mode, only changed rings contribute. The product $L_s^*L_s$ can neither create nor remove a changed ring. It preserves all marks and both anchors. Define $B_{w,m}$ with the same conventions but inserting the occupation of the two facing sites between each removal operator and its adjoint. The resulting local operator is twice the projection onto a doubly occupied facing pair. Only such a pair leaves a particle on these sites after removal.

For the map $J_R$ from the original products to $F$, a single creation has coefficient $L_s/2$ with the bridge filled. Different created edges give orthogonal outputs. On the same edge, the two possible sides give different remaining charges. Different anchor pairs also have orthogonal outputs since neither outside column changes. The squared norm of the sum over one side is therefore given by a one-packet contraction times a spectator norm. Inversion exchanges the two sides.

At $R=3$, if the source packets have $m,n$ marks, there are at most $m+n+1$ after creation. We may retain every source with $m+n+1\ge6$ in the norm upper bound. This relaxation is valid even for coherent sums. First project the input to the selected grades, which leaves the map unchanged, then drop the output projection. In the enlarged Gram form $L_s^*L_s$ preserves the source marks. The same projection argument applies after weighting the output by $(1-c+N)^{-1/2}$ for $c<1$, since $N$ preserves the allowed words as a subspace. On outputs of $L_s$ the number left on the two facing sites is zero or one. Thus the inverse weight squared is $1/(1-c)$ except on outputs from double occupation, where it is $1/(2-c)$. With $f_3=6$ and $f_R=0$ elsewhere, completing squares costs at most

$$
 J_R^*(H_F-cI)^{-1}J_R\preceq G_R(c) I,\qquad
 G_R(c)=\frac{\displaystyle\sum_{m,n,\ u\le w,\ m+n+1\ge f_R}
 \big(S_{w,m}-B_{w,m}/(2-c)\big)D_{u,n}}{2(1-c)D_w^2}.
$$

Here the denominator includes a factor of four for physical matrix elements squared and the numerator receives two equal contributions from the two supplying sides, giving a net factor of two in the denominator. The assigned-direction variant costs at most $G_R(c)/2$. Indeed the left direction 0 contribution and the inverted right direction 5 contribution together use each direction just once. At even spans the cost is zero.

[The integer contraction](seam.cpp) takes the triangle action in unscaled orthogonal modes. Its entries for creating a bridge are the matrix elements of $L_s$. Contracting two entries over their common output mode requires division by that mode's squared norm. All such norms divide 12. The other ring factors and the input coefficients give the [saved sums](seam.dat) before the grade multipliers. After the header and path record, each row lists $w,m,S_{w,m}/v_m^2,B_{w,m}/v_m^2$, where $v_m$ is the grade multiplier. The checker in C++ also verifies the empty-bridge identity $L_s^*L_s=2H_\triangle-j(j-1)$ on the ring block. The calculation never forms pairs of whole packets.

## A path from the actual product to mixed supply

For a concrete nonzero path at $R=3$, take $a=(0,0)$ and $b=(3,0)$. On the left put vacant rings at $(0,0),(0,1)$, occupy the bridges from $(0,0)$ to $(0,1)$ and $(1,0)$, and sum the two-particle masks at $(1,0)$ with their packet coefficients. On the right take the inverted copy with the pre-inversion mask 3, which occupies sites 0 and 1. These are the spectator data selected by projection onto the first output word.

1. Move from $(1,0)$ onto the bridge to $(2,0)$ and project the remaining left particle onto mode 2, the constant one-particle mode. The line `path` in the integer table gives $-10863309$ for the contraction over all possible left masks and $4332749$ for the right spectator coefficient. Every contributing mask has the same grade.
2. Move the remaining left particle onto the bridge to $(2,-1)$. The removal sum on the constant mode is 2.
3. Move a particle from $(2,0)$ onto the bridge to $(1,1)$ and project its remaining particle onto mode 2. Exactly one of the two occupied sites faces this bridge.

The successive $(h,l)$ are $(1,1),(2,2),(3,2)$ with 6, 7 and 8 marks. The second variant permits steps 1 and 3 in succession, reaching $(2,1)$. These are paths of nonzero matrix elements. They show how the mixed supply states couple to the incoming products.

## The weighted comparison

Use the [exterior kernel](../dressed-contact/README.md#exterior-dispersion-and-boundary-surplus) $t_w(d)=T_w(d)/D_w$. Its off-diagonal elements are nonpositive and $d_x^2+d_xd_y+d_y^2\le13$. At the specified momenta the cosines are positive. Use row weights $x_R$ on the product columns.

| $R$ | 3 | 4 | 5 | 6 | 7 and 8 | 9 and above |
|---|---:|---:|---:|---:|---:|---:|
| $x_R$ | 100000 | 85350 | 84850 | 84430 | 84440 | 84441 |

For each row let $a_d$ be the coefficient of $\cos(k\cdot d/2)$ in the weighted sum of entries minus $C(k)=\sum_d t_4(d)\cos(k\cdot d/2)$. Use $t_{\lfloor(R-1)/2\rfloor}$ when $d_x\ge0$, $t_{\lfloor R/2\rfloor}$ otherwise, and saturate the width at four. Multiply by $x_{R-d_x}/x_R$ and omit moves to $R<3$ before subtracting the bulk coefficient. The row comparison is the weighted inequality on each off-diagonal edge for absolute amplitudes.

For $q\le q_0$ write $\eta_d=d_x^2+d_xd_y+d_y^2$ and $\theta=k\cdot d/2$. Since $\theta^2\le q_0\eta_d/3$, the cosine estimates give
$$
 (1-q_0\eta_d/36)\theta^2/2\le 1-\cos\theta\le\theta^2/2.
$$
For any coefficients $t(d)$ let $p(t)$ be a nonnegative upper bound satisfying
$$
 p(t)\begin{pmatrix}1&-1/2\\-1/2&1\end{pmatrix}
 \succeq \tfrac18\sum_d\left(t(d)-\tfrac{q_0\eta_d}{36}\min(0,t(d))\right)dd^T .
$$
The checker takes a multiple of $10^{-12}$ and checks both diagonal inequalities and the determinant. Then $\sum_d t(d)(1-\cos\theta)\le q_0p(t)$. The surplus above $C(k)$ is at least $\sum_d a_d-q_0p(a)$, while $C(k)\le c=\sum_d t_4(d)+q_0p(-t_4)$. In particular $c<0.297$ for $q_0=0.45$ and $c<0.267$ for $q_0=0.15$.

The [rational checks](verify.py) subtract $G_R(c)$ from this surplus at each odd span. The remainder is positive through $R=9$ and identically zero thereafter. The [log](replay.log) gives directed bounds in units of $10^{-12}$. The small increase of weights from $R=8$ to 9 pays for the nonzero interaction even where the complete packets first fit. At arbitrary momentum, replacing absolute hopping magnitudes by their zero-momentum upper bounds gives the estimate with $C(0)$.

The squared-norm estimates apply in every fiber. One can first use finite relative support and truncate common translations with the momentum phases to growing boxes. Boundary contributions divided by area vanish, and boundedness gives the result by density. At each $q\le0.45$ the separated value is attained as an infimum using normalized expanding boxes of relative positions receding to large $R$. Disjoint boxes with increasing separations also give the essential threshold. The extra states at finite $R$ do not change these trials.

## Replay

From the repository root run

```sh
bash research/overlap/run.sh quick
bash research/overlap/run.sh
```

The quick command uses the saved integers and Python 3.10 or newer with assertions enabled. The full run also regenerates the stream and checks the occupied bridge contraction byte for byte. It requires Bash, GNU C++17 with signed 128-bit integers, xz and standard Unix tools. An absolute `WAVE` path to the expanded dressed stream skips generation after its digest is checked. The shared [edge data](../dressed-contact/edge.dat) and the three-mark core estimates have their [own replay](../dressed-contact/README.md#reproduction). This calculation is outside Lean.
