# Five marks at contact with occupied crossings

In the charge-two Heisenberg problem we obtain a bound on **all** five-mark configurations, then open two versions of the contact region for the [dressed pair with both outer columns free to disappear](../open-crossings/README.md). All numerical thresholds below are rational. These are computer-assisted results outside Lean.

## Results

* **Exactly five marks, arbitrary positions.** With $H_{55}$ the diagonal block in mark count and $L$ the number of reference leaves, $H_{55}\succeq 0.409 I+0.052 L$. Internal off-diagonal matrix elements are included. With at most five marks and the four-to-five block scaled by at most $0.129$ in magnitude, the cost is at least $0.2522$.
* **Full physical matrix elements on a smaller space.** Keep the entire previous calculation and allow five-mark vectors annihilated by two specified return maps. Then the spectral bottom and essential threshold in this compression equal the separated energy $C(k)$ throughout $q=k_x^2+k_y^2-k_xk_y\le 0.195$. At every momentum the lower bound $C(0)=2U_{\rm d}$ holds. The space includes connected five-center configurations and has nonzero transitions to each of the other three spaces.
* **All five-mark vectors in three columns.** The same comparison holds if we scale two couplings as in the table. Every other coupling, in particular the transition between five marks and the occupied crossings, has full physical strength. The small region includes the [off-axis test](../matched-cutoffs/four/README.md).

| Region | Four to five, absolute factor | Product to five, absolute factor |
|---|---:|---:|
| $q\le0.00015$ | $\le0.0135$ | $\le0.14$ |
| $q\le0.195$ | $\le0.00075$ | $\le0.08$ |

The second row also gives the global $C(0)$ lower bound. Each factor multiplies a block and its adjoint. These statements use the original seven packet weights and the same allowed crossing charges as before. Full-strength five-mark contact on all vectors, unrestricted donor charges, and binding in the entire spin problem remain open.

## Spaces and two return maps

Use $P,E,F$ exactly as in [the four-mark result](../open-crossings/README.md#trial-spaces-and-charge-rules), with **one** of its donor rules. These are the full core through four marks at horizontal span $R\le2$, the split product states at $R\ge3$, and the occupied crossings at $R=3,5,7,9$. The exterior still has all 2,475,348 terms per packet at large separation. Write $D$ for all charge-two words with exactly five marks and $R\le2$, with no vertical cutoff. Define

$$
 T=DHP,\qquad B=DHE ,
$$

using the same letters for spaces and projections. Partition their matrix elements as follows.

1. $T$ adds a reference leaf, a ring in the alternating mode incident to a single occupied bridge. For $T_g$ keep the selected high-occupation emissions in [the direction rule](#the-direction-rule). Set $T_b=T-T_g$.
2. $B$ erases one outside column of a span-three product. Partition it by the number $m=1,2,3,4$ of marks in the remaining column of the departing packet, always adding left and right amplitudes. Set $B_b=B_1+B_2$, $B_g=B_3+B_4$.

The physical comparison uses the space
$$
 P\oplus E\oplus F\oplus\{d\in D:T_b^*d=0,\ B_b^*d=0\}.
$$
Each condition applies to the **summed** map. Amplitudes from different parents or opposite sides may cancel. In particular $B_b^*d=0$ imposes at most one scalar equation per exterior product coordinate at span three.

For physical strength without these conditions, we also obtain a test for any vector in $P\oplus E\oplus F\oplus D$ of energy below $C(k)$ at $q\le0.00015$. Its component $d$ must satisfy

$$
 \boxed{\qquad
 \|T_b^*d\|>0.018\|d\|\quad\text{or}\quad
 \|B_b^*d\|>0.009\|d\| .
 \qquad} \tag{1}
$$

## The diagonal block and its gains per leaf

A nonzero triangle action preserves its marked actor and can toggle only the opposite mark. Thus within $H_{55}$ the **whole marked set** is fixed. A reference leaf counts once in $L$ and points toward the other endpoint of its occupied bridge. In a star at $i$ let

* $f$ be the directions to marked neighbors,
* $b\subseteq f$ the occupied incident directions,
* $\ell\subseteq b$ the directions to reference leaves pointing to $i$,
* $n$ the number of ring particles plus $|b|$.

Freeze the spectator by removing the actor's ring and incident bridges. A marked neighbor which would be unmarked after this removal must keep its incident bridge. These are exactly the forced directions $\ell$, fixed in the resulting local block. Include all $\ell\subseteq b\subseteq f$. For $b=\varnothing$ omit the alternating line on a singly occupied actor, since the actor must stay marked. In the word basis put
$$
 q_i=n-1-|b|/2,\qquad
 u_i=\mathbf1_{\{i\text{ is a reference leaf}\}}-|\ell|.
$$
Then $\sum q_i=2$ and $\sum u_i=0$. The second identity gives an adjustable term that prices a leaf at one end and credits it at the other.

For an extreme actor at span two let $O_i$ sum $J_h^*J_h$ on the two outward directions, where $J_h$ is the sum of removals on the two facing sites of the ring. Else $O_i=0$. At the left these directions are $2,3$, and at the right use inversion. Prove the local forms
$$
 H_i\succeq \alpha q_i-0.4u_i+\chi O_i+p_i I+g_i I
$$
where $p_i$ depends only on $f$ and the outward orientation when relevant. Here $g_i$ is a scalar within each frozen block.

| Test | $\alpha$ | $\chi$ | $g_i$ | Lower bound on $2\alpha+\sum p_i$ |
|---|---:|---:|---:|---:|
| All supports | 0.20 | 0 | $0.052\lvert\ell\rvert$ | 0.409 |
| Three columns | 0.14 | 0.289 | $0.057\lvert\ell\rvert$ with upgrades below | 0.297 |

For the second test with $|\ell|=1$, replace the gain by $s(n,|f|)$ from this table when the indicated $n$ occurs.

| $n$ | $\lvert f\rvert=1$ | $\lvert f\rvert=2$ | $\lvert f\rvert=3$ | $\lvert f\rvert=4$ |
|---|---:|---:|---:|---:|
| 4 | 1.87 | 0.96 | 0.53 | 0.38 |
| 5 | 4.30 | 2.90 | 1.90 | 1.30 |
| 6 | 7.50 | 5.70 | 4.20 | 3.50 |

[The local verifier](layer.py) uses the doubled physical bit-mask matrix in [form](../matched-cutoffs/four/direct.py), changing to orthogonal integer modes and taking the indicated principal restrictions. The bound $n\le7$ follows by counting all seven particles on marked rings and occupied bridges. The norm matrix is diagonal. The checker proposes $p_i$ in millionths, then proves every inequality by [integer Gram residuals](../matched-cutoffs/continuum.py). Before the Gram check, all integer products fit in signed 64 bits. The raw matrix has order at most 252, entries at most 54, each mode has at most six entries of magnitude at most two and squared norm at most 12, and the scalar coefficients before multiplying the norm matrix have magnitude below $10^8$.

For arbitrary supports generate connected components by adding neighbors, up to lattice symmetries, and place distinct components far apart. For the second test restore every orientation and horizontal position in three columns. Separating disconnected components by a vertical offset of eleven loses no neighborhood information since each connected component has vertical diameter at most four. Apply a half turn on the right and allow only reflection preserving the outward directions at an extreme. There are 28 and 120 multisets of neighborhoods, respectively. The checks give 409356 and 297975 millionths before rounding down.

This proves the first diagonal bound. To also include lower grades on the whole plane, the [four-mark opening inequality](../four-contact/fifth.md#matrix-bound-at-four-marks) gives $K_4\succeq0.2658 I+0.079992\,C_{45}^*C_{45}$ for the unrestricted four-to-five map $C_{45}$. Its image has at least one reference leaf. Completing the square at energy $0.2522$ suffices because
$$
 0.129^2<0.079992(0.409+0.052-0.2522).
$$

## Coupling the crossing space

Write $p,e,z,d$ for the four components in $P,E,F,D$ and $e_3$ for the span-three part of $e$. The [two-return estimate](../open-crossings/README.md#paying-for-the-two-returns-in-the-crossing-space) on $F$ at span three is
$$
 H_F\succeq 0.68I+N+0.868(P_L+P_R).
$$
The image of a left opening lies in $P_L$ and has at most five marks from $P$, exactly six from $D$. The two images are orthogonal at this fixed side. The same holds on the right. A word can still lie in both $P_L$ and $P_R$. Each of those terms is used once.

Complete the two squares on $F$ as before. The new outward edge determines the actor and direction. The transition is $J_h/2$ followed by adding that bridge and imposing the output restrictions. Dropping these restrictions only increases its squared norm. Consequently $0.289\sum O_i$ on $D$ pays the entire additional cost, since $4(0.289)(0.868)>1$.

Let $\pi$ be the diagonal sum of the [four-mark prices](../open-crossings/prices.txt) in physical units. The proof for $P,E,F$ pays for $P$ to $E$ from the positive star remainders after the crossing charges, leaving **all of $\pi$**, with $\pi\ge0.2714$. At span three the charge on $E$ from this step is less than $0.294801$. The $E$ to $F$ step uses the remaining $0.68 I+N$ at span three, and the previous estimates elsewhere. At a comparison energy $C(k)\le c$ the new lower bound, before the $T,B$ interactions, is
$$
 \langle p,(\pi-c)p\rangle+\sigma\|e_3\|^2+
 (0.297-c)\|d\|^2+\sum_i\langle d,g_i d\rangle . \tag{2}
$$

| Region | $c$ | $\sigma$ |
|---|---:|---:|
| $q\le0.00015$ | 0.2522 | 0.0282 |
| $q\le0.195$ | 0.27134 | 0.0159 |

[Exact comparisons](compare.py) subtract $0.294801$ and the crossing cost at $c+0.32$ from the span-three [weighted surplus](../overlap/README.md#the-weighted-comparison). All other span remainders are nonnegative. The actual shift on the product is $C(k)$ throughout. Only the local costs use its upper bound $c$. For arbitrary momentum use the absolute-value product comparison at $C(0)$.

## The direction rule

For a word in $P$ with four marks the actor must satisfy all of the following to use $T_g$.

* $n\ge4$ including occupied incident bridges, with a nonempty ring outside the alternating line.
* All three other marks persist after deleting the actor's incident bridges. Thus no reference leaf yet points to this actor.

There is at most one such actor. The local counts of two distinct actors overlap in at most one particle, and the parent has only six particles on its marked rings and occupied bridges. Let $j$ count marked neighbors. Take the first
$$
 a=\min\{6-j,\ \lfloor 2s(n,j+1)(\pi-0.2714)\rfloor\}
$$
directions in the increasing list of directions to unmarked neighbors and keep the span restriction. The selection uses the price labels of the parent, constant on the nonreference modes of its ring at fixed count, fixed spectator and fixed occupied bridge mask.

For the child, $n$ is unchanged, $|f|=j+1$ and $|\ell|=1$ at this actor. For fixed actor the unique forced leaf identifies the old support and emission direction, even when other bridges to persistent neighbors are occupied. Keep the entire parent ring vector together. The transition $J_h/2$ has squared norm at most $1/2$ by the two-site matrix. Completing a square with the child's $g_i=s(n,j+1)$ costs at most $1/(2s(n,j+1))$ per direction on the parent. If multiple actors contribute to a child, each uses its own term $g_i$. The direction rule covers all selected transfers out of $\pi-0.2714$.

Among the 12,359 price rows, 3,700 have a positive allowance under this rule before the span test. For actors without incident bridges, all directions qualify for $n=5,6$ and at least $6,3,1,0$ directions for $n=4$ at $j=0,1,2,3$ respectively. The verifier checks these counts and costs.

For the alternative that scales **all** of $T$ by $a_0$, allocate $0.057$ per reference leaf instead. Each leaf identifies its edge and parent support. The cost on $P$ is at most $6a_0^2/0.057$. Indeed on each actor, $\sum_h J_h^*J_h/4$ is bounded by its ring count by the two-term squared-norm inequality, each site appearing twice. Sum over the four parent rings. This cost fits within $0.2714-c$ for the stated factors.

## Product returns and the two remaining tests

Use the [departing-column calculation](../dressed-contact/README.md#what-can-cross-into-the-core) with $m$ up to four. An erased column has just one marked center with alternating ring and one bridge leading inward. For loss on the left, group each surviving column word $s$ up to vertical translation and sum its signed coefficient $c_{s,y}$ at each displacement $y$. Use the same mass $h_s$ and weighted width-at-most-one squared norm $D_1$ as in that calculation. The physical column entry is $c_{s,y}\sqrt{h_s}/(24\sqrt{D_1})$.

Let $p_r$ denote the probability of $r$ marks in the untouched normalized width-at-most-one packet. For the left map at $m$, its squared norm is at most
$$
 p_{5-m} G_m,\qquad
 G_m=\frac{1}{24^2D_1}\sum_j\left|\sum_{s,y} h_s c_{s,y}c_{s,y+j}\right|
$$
where $s$ has $m$ marks. This is the absolute row sum of the departure Gram matrix times the spectator probability. The opposite anchor is recovered from the unaffected outside column. At fixed side the four values of $m$ have orthogonal outputs because the new extreme column records $m$. Left and right can interfere. Applying the two-term squared-norm inequality gives
$$
 \|B\|^2\le4\sum_{m=1}^4 p_{5-m}G_m<0.063618,\qquad
 \|B_g\|^2\le4\sum_{m=3}^4 p_{5-m}G_m<0.000340.
$$
[Expansion](expand.cpp) and [aggregation](correlate.py) yield 5,925 output groups and [24 integer correlations](corr.dat). The absolute values are taken **after** the signed sums.

For the scaled case with product factor $b_0$, complete the square against $\sigma\|e_3\|^2$. The cost fits because $b_0^2(0.063618)\le \sigma(0.297-c)$. For $B_g$ alone the same holds at physical strength with $0.000340$ in place of $0.063618$. This proves the bound with only $T_g,B_g$ retained. All form estimates pass to fibers by finite relative profiles with common translations phased over growing boxes as in the four-mark proof. Now compress to the two kernels in each fiber, where the deleted terms vanish exactly. No invariance under the diagonal estimates is needed. The comparison is sharp throughout the indicated region by disjoint expanding boxes of product separations escaping to infinity. Those also give the essential threshold there.

Finally, retain $T_g$ at full strength and allow $T_b,B_b$ as well. After its selected transfers, (2) leaves at least $(0.2714-c)\|p\|^2$ on $P$. The remaining cross terms can only lower the bound past the threshold if
$$
 \frac{\|T_b^*d\|^2}{0.2714-c}+
 \frac{(\|B_b^*d\|+\sqrt{0.000340}\|d\|)^2}{\sigma}>
 (0.297-c)\|d\|^2.
$$
The first row of the comparison table and $\sqrt{0.000340}<0.01844$ give (1). This tests precisely the remaining transfers in this model.

## Examples in the physical compression

* **Product.** Use [the packet labels](../expanded-packet/scatter.cpp). A surviving left column of three rings at heights $0,1,2$ with modes $1,3,9$ and no bridges has mass 216 and summed coefficient $-29026774038528$ at displacement $-2$. On the right use the inversion of the packet row `-53904 0 0 1 1 0 7` with the vacant ring at the right extreme, both rings at height zero. This gives a connected support. No reference leaf is present and the rightmost column has charge $-1$, so a right departure cannot produce it. The left column has three marks. Both unwanted returns vanish.
* **Core.** On a vertical line take four consecutive marks, five particles on the top ring and a single nonreference particle among the other three rings, the other two vacant. Occupy both facing sites on the top ring and emit upwards. The resulting fifth mark is the only reference leaf. It returns only by a selected direction and span zero precludes a product departure.
* **Crossing.** In columns $0,1,2$ take marks at heights $\{0\},\{0,1,2\},\{0\}$ respectively. Occupy the bridge from $(0,0)$ to $(1,0)$ and no other bridges. Give the left ring two particles including exactly one facing direction 3, and each other ring a nonreference single particle. There is no leaf. The existing bridge excludes left product departure, and the right column has charge zero, excluding right departure. Emitting from $(0,0)$ in direction 3 creates a span-three crossing with $h=1,l=0$, admitted under the first donor rule. The new outside leaf identifies the opening.

## Replay

From the repository root use Bash, GNU C++17, Python 3.10 or later, NumPy and SciPy with assertions enabled.

```sh
bash research/five-contact/run.sh quick
bash research/five-contact/run.sh
```

The quick test also replays the four-mark and crossing estimates. The full test rebuilds the packet and checks the correlations and product example. A precomputed packet can be supplied by absolute path in `WAVE`. Its digest is always checked. The prior [packet construction](../dressed-packets/README.md) and [exterior verification](../overlap/README.md) document the other stored inputs.
