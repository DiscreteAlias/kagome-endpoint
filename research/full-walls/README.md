# A positive cost along a fully hopping strip

At unit exchange consider the [seven-column interface](../coupled-walls/README.md#two-inequalities) in the kagome Heisenberg model. Keep **all hopping along the strip at physical strength**, including both rows of parallel bridges, both ends of every central link, the original crossings and all transfers on the active side of the deeper cut. Allow arbitrary entanglement and charge. Set

$$
 \mu=0.0105,\qquad \delta=1/2000,\qquad
 A=H-H_B-K_I,\qquad r=R-R_B.
$$

Here $H_B,R_B$ use the deeper bulk with crossing spins reset to vacuum. $K_I$ contains only exchanges on the bulk side of this deeper cut involving a crossing spin. $R$ is the excess over the $7/9$ crystal. The following operator bounds hold.

| Geometry | Bound |
|---|---|
| Periodic wall, any length $T\ge3$ | $A\succeq\mu r+\delta T I$ |
| [Triangular droplet](../coupled-walls/README.md#triangular-droplet), $n\ge8$ | $A\succeq\mu r+(0.0015 n-0.762)I$ |

The proof gives simultaneous compatibility of two neighboring patches sharing three spins. It uses a 49-spin operator before reducing the deeper spins and a 41-spin operator after that reduction. The signs are decided by integer matrix tests. These computer-assisted research results are outside Lean.

## Consequences and limits

The [earlier wall estimate](../parallel-walls/README.md) retained $60\%$ of parallel hopping at the larger chemical shift $0.1265$. Our full-strength bound gives a necessary wall charge for competition at that larger shift. If a periodic wall satisfies
$$
 \langle H-H_B-0.1265\,r\rangle\le o(T),\qquad
 \langle K_I\rangle\ge -o(T),
$$
then $\langle r\rangle\ge T/232-o(T)$. Both the old occupation and coherence tests and this charge test must hold. A bulk transfer with negative expectation proportional to $T$ can change the comparison.

For any $0<\nu\le\mu$, use $A\succeq0$ by resetting the deeper crossings on the bulk side. Interpolating the two bounds gives a positive periodic margin $(\nu/\mu)\delta T$ after subtracting $\nu r$. For a guarded triangular droplet, each reset bulk part obeys $H_B\ge W R_B$ in the [bulk-width argument](../interfaces/README.md#what-is-excluded). If $W\le\mu$ then the same interpolation at $\nu=W$ would exclude approaching the width with positive excess of order at most the perimeter and negligible gain from $K_I$. If $W>\mu$, a necessary condition to have energy within $o(n)$ of $W$ times the excess, with $\langle K_I\rangle\ge-o(n)$, is
$$
 (W-\mu)\langle r\rangle\ge 0.0015 n-o(n).
$$
The value $W$ is unknown. The wall problem near the single-excess upper bound remains open.

## Local reduction

Use the [physical coordinates and face labels](../coupled-walls/README.md#local-blocks-and-overlap). At the bulk side of the deeper cut each crossing $a$ contributes at least $(1-\mu)n_a/2$ after removing the reset bulk and $K_I$. At the active face incident to $a$, the spin therefore has an extra $(1/2-\mu)n_a$ after subtracting its active chemical term. Write $b_i$ for hard-core removal, $n_i=b_i^*b_i$, and $J=b_i+b_j$ on the other two spins of this face. Completion of the square gives
$$
 \tfrac12(J+b_a)^*(J+b_a)+(1/2-\mu)n_a
 \ \succeq\ \frac{1-2\mu}{1-\mu}\frac{J^*J}{4}
 \ \succeq\ 0.494\,\frac{J^*J}{2}.
$$
Retain the full interaction $n_i n_j$, drop the two nonnegative interactions involving $a$ and remove $a$. Keep the original charge terms on $i,j$ and the constant $\mu/6$. In particular the reduction changes only faces touching the deeper cut.

A patch $B_t$ now has 22 spins. Labels 0 through 17 retain the original meaning. Here $18+2d+b$ is the parallel bridge on side $d$ and end $b$. Set $v_j=6d+((1-2b)j\bmod 6)$. With $d,b\in\{0,1\}$, the complete list is

| Multiplicity | Spins | Coefficient $w$ |
|---|---|---:|
| 4 | $v_0,v_1,12+2d+b$ | 1 |
| 4 | $v_1,v_2,18+2d+b$ | 1 |
| 4 | $v_2,v_3$ | 0.494 |
| 2 | $12+b,14+b,16+b$ | 1 |

Each listed face $f$ contributes
$$
 \frac{w}{2}Q_f^* Q_f+\sum_{\{i,j\}\subset f}n_i n_j
 -\frac{\mu}{2}\sum_{i\in f}n_i+\frac{\mu}{6},\qquad Q_f=\sum_{i\in f} b_i .
$$
The two independent reflections exchange sides and ends. After reflecting one patch, adjacent patches share precisely the spins labeled $(16,18,20)$ in both. All other spins are private to one of the two. The [geometry test](../coupled-walls/geometry.py) verifies the same triples with the original 26-site labels $(16,22,24)$.

## Occupation bounds

For a single patch let $q$ be its occupation, counting all six endpoint spins in full. Use
$$
 a_q=\frac1{12000}
 \begin{cases}
 294 & q=0,\\
 144 & q=1,\\
 360 & q=2,\\
 504 & q=3,\\
 336 & q\ge4 .
 \end{cases}
$$
The [verifier](full.py) constructs matrices with
$$
 B|_q\succeq a_q I-F_q F_q^*,\qquad
 F_q^* F_q\preceq (a_q+0.005)I.
 \tag{1}
$$
Only $F_2,F_3$ have columns, 18 and 16 respectively. The second bound uses strict diagonal dominance. In (1) the vacuum is exact and for $q=1$ the face costs before chemical terms are nonnegative, giving at least $a_0-\mu$. For $q=2,3,4$ use the [signed sums under both reflections](../coupled-walls/proof.py). If $U$ is a signed orbit matrix with squared column norms $d$, columns contributed to $F_q$ are $UY$. The tested raw form is
$$
 U^*(B-a_q I)U+\operatorname{diag}(d)YY^*\operatorname{diag}(d).
$$

For $q>4$ write $B-a_0 I=U_1+U_2$ as a one-particle operator plus nonnegative density interactions. On $q$ particles
$$
 \sum_i b_i^*(U_1+U_2)b_i=(q-1)U_1+(q-2)U_2\preceq(q-1)(U_1+U_2).
$$
Indeed removal counts the spectators of each term. The $q=4$ check then gives by induction $B\ge a_0+(q/4)(a_4-a_0)\ge a_4$. The fact $a_4>a_0$ makes high counts inexpensive to treat at this shift.

## Compatibility across all three shared spins

Write $F_{qs}$ for the rows of $F_q$ on a fixed three-bit occupation pattern $s$ of the shared spins. Its private occupation is $q-|s|$, with $|s|$ the number of ones. Use zero blocks for impossible indices. For a pair of patches let
$$
 M=a_{q_L}+a_{q_R}-2\delta.
$$
It is strictly positive on every word. With $F_L,F_R$ denoting the combined columns on each side extended by identity on the opposite private space, (1) gives $B_L+B_R\ge 2\delta I$ provided
$$
 [F_L\ F_R]^*M^{-1}[F_L\ F_R]\preceq I.
 \tag{2}
$$

The diagonal blocks of (2) are identical. With local column count $q$ and opposite private count $l$ they are $D_{ql}\otimes I_l$ where
$$
 D_{ql}=\sum_s\frac{F_{qs}^*F_{qs}}{a_q+a_{l+|s|}-2\delta}.
$$
Check $D_{ql}\prec I$ for $q=2,3$ and $0\le l\le4$. Larger $l$ give the same block as four. At total count $n$ the off-diagonal block $C$ is symmetric after identifying the two private spaces. For a column $i$ of $F_q$ and opposite private word $y$ of count $n-q$, and column $j$ of $F_p$ and opposite private word $x$ of count $n-p$,
$$
 C_{iy,jx}=\sum_{s:\ |s|=q+p-n}
 \frac{F_{qs}(x,i)F_{ps}(y,j)}{a_q+a_p-2\delta}.
$$
This follows by summing the common shared pattern in the physical scalar product. It retains interference between **all patterns** at that occupation.

For each private count $l$ concatenate the columns of $F_{qs}$ with $q-|s|=l$, giving $V_l$. Use $X_l=V_l$ if there are no more rows than columns. Otherwise find a square $X_l$ with $X_l^*X_l\succeq V_l^*V_l$. The four resulting row dimensions are 1, 19, 66 and 16, for $l=0,1,2,3$. There is a contraction mapping each column of $X_l$ to the corresponding column of $V_l$. Insert the compact columns in the formula for $C$ to get $C'$ and use identities of the compact dimensions for the diagonal blocks $D'$. Test both $I-D'\pm C'\succ0$ at $2\le n\le6$. There are no off-diagonal terms in the other counts. Applying the contractions on the private spaces gives $I-D\pm C\succeq0$ on the full spaces, because the congruence image of each $(I-D_{ql})\otimes I$ is dominated by the original form, as proved by the diagonal checks. Symmetric and antisymmetric splitting now gives (2).

For a periodic wall, sum adjacent-pair estimates with weight one half. For an open segment of $T$ patches, (1) at the two ends gives $(T-1)\delta-0.005$, including $T=1$. In the [triangular geometry](../coupled-walls/README.md#corner-count-and-geometry) each side has $T=n-7$ and the 210 unselected active faces each cost at least $-\mu/3$ after their chemical term by the single-face spectrum. Other deeper allowances are nonnegative. This gives $3[(n-8)\delta-0.005]-210\mu/3=0.0015 n-0.762$.

## An obstruction for a longer open strip at 0.1265

Restore all 26 spins per patch and take the original $\lambda=0.1265$. Write $A_1,A_2,A_3$ for three consecutive **unreduced** patches with all physical exchanges on their active faces and the four deeper allowances $(1-\lambda)n_a/2$ on each patch. This open strip has $3\cdot26-2\cdot3=72$ spins.

The [trial](three.py) puts three particles in each full outer patch. The two endpoint patches are disjoint. Of the 20 remaining private spins of the middle patch, put one alternating particle on each ring and leave the other spins vacant. Thus the full trial is a tensor product over three disjoint spaces, with eight particles in all. The six shared spins fluctuate in the outer factors.

Let $H$ be the outer patch operator, in units of $1/12000$ here. Write $d$ for the diagonal
$$
 d=\tfrac{1-\lambda}2(n_{16}+n_{22}+n_{24})+\tfrac13(n_{22}+n_{24})
$$
in physical units on the inward end of one outer patch, with labels reflected if necessary. The middle patch has expectation $\lambda/3+2\langle d\rangle$ for identical outer states. Its isolated rings have zero kinetic-plus-density cost and their two particles give the shift $\lambda/3$. Exchange with the middle private spins has zero expectation by particle count. Each shared parallel spin faces two sites of a middle alternating ring of total mean count $1/3$, whereas the shared central spin faces two empty private sites. This accounts for all middle terms.

Using the lowest numerical vector of $H/12000+1.10d$ as a proposal, round to integer coordinates and evaluate the trial exactly. It satisfies
$$
 \langle A_1+A_2+A_3\rangle<-0.00975,\qquad
 \langle A_1+1.185 A_2+A_3\rangle<0 .
$$
Both outer expectations are equal and negative while the middle expectation is positive. This excludes any nonnegative weighted open triple with middle weight at most 1.185 times the mean of the two outer weights and with nonzero total weight. It strengthens the [open-pair obstruction](../parallel-walls/README.md#why-a-direct-two-patch-extension-fails-at-full-hopping). It does not supply a state on the extended wall at that energy. Its outer spins are free and compatibility with further neighbors remains to be imposed.

## Replay

Use Bash, a GNU C++17 compiler, Python 3.10 or later, NumPy and SciPy on 64-bit Linux, with assertions enabled.

```sh
bash research/full-walls/run.sh
```

[Reference output](replay.log). The numerical eigensolvers and Cholesky factors only propose candidates.

* The local check uses the [existing integer Gram residual](../coupled-walls/verify.cpp) with the [previous size bounds](../parallel-walls/README.md#replay). At denominator 12000 all individual row sums in absolute value are below $2\cdot10^6$ by the fourteen face terms, reference charge and at most four deeper allowances. Each signed orbit has size at most four. Before rescaling to denominator $3\cdot10^{12}$ the shifted raw orbit numerator is checked below 600000. The correction uses at most 16 rounded columns per reflection sector, each coordinate at scale $10^6$ checked below or equal to 600000 in magnitude. These bounds fit signed 64 bits. Before signed Gram multiplications of compact or private data, the full column square sums are checked below $10^{12}$ using Python integers. The open-triple trial has integer amplitudes bounded by $10^6$ and final dot products in Python integers.
* Square factors $X_l$ are rounded at $10^9$ and their Gram excess is checked by integer diagonal dominance. The diagonal blocks of $I-D$ are computed by flooring at most eight signed summands per entry at denominator $3\cdot10^{12}$. Subtract eight times the block order on each diagonal, bounding all rounding errors by absolute row sums. For $C'$ there are at most three summands per entry. Subtract three times the joint order on each diagonal for either sign. These floor calculations use Python integers. The [positivity routine](../parallel-walls/parallel.py) makes a further conservative diagonal subtraction and verifies the result by integer residuals.
