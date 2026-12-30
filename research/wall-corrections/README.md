# Endpoint corrections at full wall hopping

Use the [seven-column strip at physical hopping](../full-walls/README.md) at exchange one. As there, $A=H-H_B-K_I$ subtracts the reset bulk and the exchange $K_I$ on the bulk side of the deeper cut, and $r=R-R_B$ is the excess left on the wall. Arbitrary charge and entanglement are allowed. We prove both rows of the following bounds.

| Shift $\mu$ | Periodic, $T\ge3$, lower bound for $A-\mu r$ | [Triangular droplet](../coupled-walls/README.md#triangular-droplet), $n\ge8$, lower bound |
|---|---|---|
| 0.021 | $T/1500$ | $0.002n-1.531$ |
| 0.023 | $T/4000$ | $0.00075n-1.661$ |

The first row doubles the earlier shift of $0.0105$ and increases its guaranteed cost per period by one third. The second row reaches a larger shift. Keep the earlier row also, since no sign is imposed on $r$. These are computer-assisted results outside Lean.

For comparison at $0.1265$, suppose $\langle H-H_B-0.1265r\rangle\le o(T)$ and $\langle K_I\rangle\ge-o(T)$. Then the first row requires
$$
 \langle r\rangle\ge \frac{4T}{633}-o(T).
$$
This improves the [earlier condition](../full-walls/README.md#consequences-and-limits) of $T/232-o(T)$. The lower bounds interpolate with $A\succeq0$ at zero shift. In particular a positive periodic margin persists at every shift between zero and 0.023, excluding zero itself. For the triangle the [guarded bulk comparison](../full-walls/README.md#consequences-and-limits) at width $W$ applies with either new row. The full-strength wall problem at $0.1265$ remains open. We have not established the sign of its unrestricted cost relative to the single-particle threshold.

The [two-parity obstruction](limits.md) shows why this family of corrections cannot reach $0.113$.

## A correction that cancels

The [local reduction](../full-walls/README.md#local-reduction) gives a 22-spin patch $B$ with the same 14 faces and three shared spins per interface. In the four faces touching the deeper cut use the coefficient $w$ below in front of $J^*J/2$, where $J$ is the sum of the two removals remaining on that face. The requirement is $2w(1-\mu)\le1-2\mu$. All other face terms and all hopping along the strip are kept at physical strength. Write $R_e$ for the reflection exchanging the two ends. Its action on the 22 labels reverses each ring about site zero, interchanges the two ends of each pair of original and parallel crossings, and exchanges 16 and 17.

Let $q$ be the patch occupation including the six endpoint spins in full. Use the following constants, all in units of $1/12000$. The last column gives the desired margin per period.

| $\mu$ | $w$ | $a_0$ | $a_1$ | $a_2$ | $a_3$ | $a_4$ | $a_{q\ge5}$ | $\delta$ |
|---|---|---|---|---|---|---|---|---|
| 252 | 5870 | 588 | 336 | 168 | 552 | 1140 | 672 | 8 |
| 276 | 5858 | 644 | 368 | 132 | 600 | 1152 | 696 | 3 |

The [verifier](verify.py) constructs real columns $F_q$ on $q=2,3,4$, zero elsewhere. In each sector set $G=F_q F_q^*$, $G'=R_e G R_e^*$. The local matrix test is
$$
 B\succeq a_q I-\tfrac12(G+G'),\qquad F_q^*F_q\preceq(a_q+0.015)I . \tag{1}
$$
In the three-particle sector $G$ can mix the two end parities. Define the self-adjoint patch correction $Q=(G'-G)/2$, odd under end reflection. Then
$$
 B^+=B+Q\succeq a_q I-G,\qquad
 B^-=B-Q\succeq a_q I-G'.
$$
These oriented patches are bounded below by $-0.015 I$. The correction acts on a full patch and depends on coherent amplitudes across its two ends. It changes the relative weights of the modes that can transmit across the shared spins.

In the [physical order](../coupled-walls/geometry.py), end zero of patch $t$ meets end one of patch $t+1$. Verify
$$
 B_t^+ + B_{t+1}^- \succeq 2\delta I . \tag{2}
$$
After reflection of the second patch both use end zero for the three shared spins and the same $G$. On summing (2) around a periodic strip every correction cancels. For $T$ open patches, sum with weight one half and add $(B_1^-+B_T^+)/2$, giving $(T-1)\delta-0.015$, also at $T=1$. Each triangular droplet side has $T=n-7$ patches. The [210 unselected faces](../coupled-walls/README.md#corner-count-and-geometry) cost at least $-\mu/3$ each, giving $3[(n-8)\delta-0.015]-70\mu$.

## Local comparison and higher counts

At $q=0$ the bound in (1) is exact. At $q=1$ use positivity before the chemical terms, with $a_1=a_0-\mu$. At counts two through four use the [four signed orbit matrices](../coupled-walls/proof.py) for side and end reflections. They have orthogonal columns spanning the sector. For one such matrix $U$ write $d=\operatorname{diag}(U^*U)$ as a diagonal matrix. The integer-rounded columns have the form $F_q=\sum_U UY_U$. Distinct **side** parities use disjoint column indices, as checked in the code. In $\tfrac12(G+G')$ the cross terms between opposite **end** parities vanish. Consequently the exact tests on the four sectors are
$$
 U^*(B-a_q I)U+dY_U Y_U^*d\succeq0.
$$
To propose $Y_U$ start from low modes in those sectors. For $q=3$ mix opposite end parities on the side-odd sector by a small Cholesky factor before rounding. The signs of overlaps on the unoccupied shared triple guide the mixing. The proof uses only the resulting integer matrices. In the four-particle sector disjointness of the columns for opposite end parities is also checked, so that $G'=G$ there.

Count five would require a direct matrix of order 26,334. Instead, use the count-four columns to form the much smaller Gram matrix of the vectors $b_j^* F_{4,i}$, over 22 sites $j$ and 12 columns $i$. The [test](verify.py) gives
$$
 \sum_j b_j^* F_4 F_4^* b_j\preceq0.18 I
$$
on count five, by bounding the Gram matrix of order 264. Here $b_j$ denotes hard-core removal. Write $B-a_0I=U_1+U_2$ as one-body terms and nonnegative density interactions. The [removal identity](../full-walls/README.md#occupation-bounds) on $q$ particles gives
$$
 \sum_j b_j^*(B-a_0I)b_j=(q-1)U_1+(q-2)U_2\preceq(q-1)(B-a_0I).
$$
Thus at $q=5$ we have $4B\succeq (5a_4-a_0-0.18)I\succeq4a_5 I$. For $q>5$ induction with $a_5\ge a_0$ proves the constant floor in the table.

## Comparison across shared spins

Use the [two-patch Gram argument](../full-walls/README.md#compatibility-across-all-three-shared-spins) on the oriented lower bounds, with $q=2,3,4$ now contributing columns. In the joint word basis put $M=a_{q_L}+a_{q_R}-2\delta>0$. Extend each $F_q$ by the identity on the opposite private spins and collect these columns in $F_L,F_R$ respectively. It suffices to show $[F_L\ F_R]^*M^{-1}[F_L\ F_R]\preceq I$.

For a shared pattern $s$ write $F_{qs}$ for the respective rows of $F_q$ in private word order. On private count $l$ opposite a column of count $q$, the diagonal block is
$$
 D_{ql}\otimes I_l,\qquad
 D_{ql}=\sum_s\frac{F_{qs}^*F_{qs}}{a_q+a_{l+|s|}-2\delta}.
$$
The code checks $I-D_{ql}\succ0$ for $l=0,\ldots,5$, with the last test covering all higher $l$. For total count $n$ the off-diagonal block is symmetric after identifying private spaces. Its entries are
$$
 C_{iy,jx}=\sum_{s:\ |s|=q+p-n}
 \frac{F_{qs}(x,i)F_{ps}(y,j)}{a_q+a_p-2\delta}
$$
for column indices $i,j$ in counts $q,p$, and private words $y,x$ of counts $n-q,n-p$.

At each private count $l$ concatenate $F_{qs}$ with $q-|s|=l$ into $V_l$. Use the same columns or compact columns $X_l$ with $X_l^*X_l\succeq V_l^*V_l$, so a contraction maps $X_l$ to $V_l$. Test both $I-D'\pm C'\succ0$ with these compact columns and matching private identities at $2\le n\le8$. The off-diagonal block vanishes at every other total count. Applying the contractions by congruence gives the full $C$, while the image of $I-D'$ is dominated by $I-D$ by the diagonal checks. This proves (2) by symmetric and antisymmetric splitting.

## Replay

From the repository root with Bash, GNU C++17, Python 3.10 or later, NumPy and SciPy on 64-bit Linux and assertions enabled, run

```sh
bash research/wall-corrections/run.sh
```

[Recorded output](replay.log). The checks use the [integer Gram residual](../coupled-walls/verify.cpp) and the [earlier conservative rounding rules](../full-walls/README.md#replay). The raw orbit matrices after the floor subtraction are checked below 600000 in magnitude at denominator 12000. The rounded factors at denominator $10^6$ have at most 32 columns with entries bounded by 600000 in magnitude and orbit sizes at most four. This bounds the local products within signed 64 bits at denominator $3\cdot10^{12}$. Before computing the removal and private Grams, squared column sums below $10^{12}$ are checked with Python integers. Each column after hard-core creation is a restriction and reindexing of an original column. Private compression and pair rounding use Python integers, with diagonal debits for eight summands in the diagonal blocks and three in the mixed blocks. Both signs of the mixed block are checked by integer residuals.
