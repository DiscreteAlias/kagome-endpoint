# Squaring the first two rows while keeping path interference

For the [one-excess estimates](README.md), let $L=K_2-\lambda I$. This calculation proves

$$
 L^2-g^2 I\succeq t C_{23}^* C_{23}
$$

using two sets of parameters. The last column $c$ specifies a test below.

| $\lambda$ | $g$ | $t$ | $c$ |
|---:|---:|---:|---:|
| .1261 | 0 | .1605 | .12 |
| .092 | .092 | .1745 | .16 |

## A common difference map for all paths

Let $z$ be the pair component. The [opening Gram estimate](../lower-response/opening.md#counting-returns-from-a-third-mark) gives a direct sum $G$ on pairs that upper bounds $C_{23}^*C_{23}$. Each new occupied edge adds a leaf whose ring is the alternating reference. In a word with two possible parents, the estimate uses $2(|a|^2+|b|^2)$ in place of $|a+b|^2$, where $a,b$ are the complete amplitudes from the two parent supports.

In particular, consider a path of two occupied bridges with both leaves in the reference. The center must have an empty ring, since there are four particles in all. At center $i$, index the two directions by $j<k$. Let $(Mz)_{i,jk}$ be the amplitude emitted along $k$ from the pair already occupying bridge $j$, minus the amplitude emitted along $j$ from the pair already occupying $k$. All other rings outside this triple are in the reference. The identity

$$
 |a+b|^2=2(|a|^2+|b|^2)-|a-b|^2
$$

gives $C_{23}^*C_{23}\preceq G-M^*M$. This correction is exact on **every** two-parent path. The one-bridge double-parent case still uses the original upper bound. Complex amplitudes and all common translation phases are allowed.

Let $x$ denote the singleton amplitudes, fifteen per center, and $w=(x,z)$. For a fixed real $15\times15$ matrix $R$, repeated at all centers, use

$$
\begin{aligned}
 \|P_1 Lw\|^2 &\ge 2c\operatorname{Re}\langle x,P_1Lw\rangle-c^2\|x\|^2,\\
 t\|Mz\|^2 &\ge 2t\operatorname{Re}\langle Rx,Mz\rangle-t\|Rx\|^2 .
\end{aligned}
$$

This second step tests the common differences against the singleton. It retains part of the interference benefit in an inequality that can be summed over bonds. We keep $\|P_2 Lw\|^2$ exactly.

## Local forms and units

Use the ring matrices in [rings.py](../matched-cutoffs/rings.py) and the Gram rules in [opening.py](../lower-response/opening.py). For a bond directed along $h\in\{0,1,2\}$ take $B,D$ from `pair(3,h)`, with $D$ considered as a diagonal matrix, and concatenate both endpoint couplings into $C$. These are doubled energy entries. Write $S=B/2-\lambda D$. The singleton masks have mass $I$. Use pair columns scaled by $\sqrt6$ relative to the raw ring product, giving mass $6D$, local shifted form $6S$ and physical coupling $C/2$ to the two singleton columns. This removes the $1/\sqrt6$ from the new reference.

Let $G_0$ be the opening upper form before the $\sqrt6$ rescaling. The function `gram24` computes $24G_0$ in this orientation by counting all directions except the shared edge. In the two-bridge case the old spectator's reference line is counted twice. In the one-bridge case add the projection of the lowered actor onto the reference.

Each bond contributes to $M$ at its two ends. The block $M_h$ stacks both endpoints' fifteen rows. For a given end, only words with the bridge occupied and both rings singly occupied contribute. On the opposite ring take only the reference column. On the central ring apply the two-site lowering along the new direction with the appropriate difference sign. The coefficient is $\sqrt6\sqrt6/2=3$ from the column scaling, old spectator norm and hopping. These columns begin at zero-based index $205=190+15$ and are ordered with the right label varying fastest. Ring modes are in the actual site orientation throughout.

The remaining bond form, in pair and endpoint order, is

$$
 \begin{pmatrix}T&V\\V^*&J\end{pmatrix},\qquad
 \begin{aligned}
 T&=6(S D^{-1} S-g^2D-tG_0),\\
 V&=S D^{-1}C/2+cC/2+t M_h^*\operatorname{diag}(R,R),\\
 J&=C^*D^{-1} C/24.
 \end{aligned}
$$

Indeed the pair row contributes the squared norm of $6Sz+C x_{\rm ends}/2$ with inverse mass $(6D)^{-1}$. The singleton contribution at each site is

$$
 X=2c(A/2-\lambda I)-(c^2+g^2)I-tR^*R ,
$$

where $A$ is the doubled two-particle ring form. For nonadjacent pairs the coupling and difference terms vanish. Check $T/6$ for those with all six emission directions.

## Verification

[The checker](square.py) constructs $R$ by six numerical updates and rounds its entries to multiples of $10^{-5}$. For each orientation it proposes two endpoint prices from the singular value decomposition of the off-diagonal block of $V^*T^{-1}V-J$. It adds those two prices to the respective diagonal blocks in $J$ and verifies positivity of the entire order-286 bond form. Each singleton appears in each endpoint role for all three orientations. Subtract the six prices from $X$ and check positivity. Summing proves the two inequalities.

Before adding the prices, the bond forms are scaled by $N=432\cdot10^8$. All diagonal entries of $D$ divide $144$, and $Nt$ is divisible by both $24$ and $10^5$. The large square product is checked by the maximum absolute entry times an absolute row sum before multiplication. The additional $g^2$ shift is below $10^{12}$ in magnitude. The mixed product uses $10^4 S$ times $144D^{-1}$ with absolute row sums below $10^{10}$, entries of $C$ below $20$ in magnitude and multiplier $15000$. The order-256 product in $J$ is bounded entrywise by $256\cdot144\cdot20^2 N/(24\cdot144)<2^{48}$. The path coefficients have magnitude at most twelve. Rounded endpoint prices have magnitude below $2^{47}$ in scaled units. These bounds suffice for the signed 64-bit operations. The final order-15 check clears the remaining $10^{10}$ denominator using Python integers. The other tests use the [one-sided elimination](../matched-cutoffs/four/contact_star.md#replay-and-arithmetic) with checked signed 128-bit products. Floating-point proposals play no role in acceptance.
