# Coherent hopping along a charged interface

For the [wall with coherent boundary rings](../coupled-walls/README.md), we can turn on **60% of the physical hopping on every parallel bridge at once** and retain a strictly positive margin relative to the reset bulk, after accounting for transfer into the deeper crystal. At full hopping we prove a necessary relation between the bridge occupation, kinetic gain and agreement of the two incident removal amplitudes. We also exhibit a negative trial that obstructs direct extension of a two-patch proof. The full wall energy at physical strength remains open.

This is a computer-assisted argument outside Lean. All decimal constants in the inequalities are exact. Development used AI assistance.

## Bounds

Use the [same geometry and charges](../coupled-walls/README.md#two-inequalities) at exchange one. There are fourteen active triangle faces per period. We keep the two rows of boundary rings, their original crossings and the bridges leading one row deeper. $P$ consists of both rows of bridges parallel to the wall, with $N_P$ their occupation and $K_P$ all hopping terms involving them. At the deeper cut $I$ let $K_I$ be the hopping on bulk faces involving those cut spins. Write $H_B,R_B$ for the reset bulk energy and excess charge. Set

$$
 \lambda=0.1265,\quad
 L=H-\lambda R-(H_B-\lambda R_B)-K_I .
$$

For each parallel bridge $a$, let $J_{a,+},J_{a,-}$ be the sums of the two hard-core removal operators on the other sites of its two incident faces. Define
$$
 D_P=\sum_{a\in P}n_a \sum_{i\sim a}n_i,\qquad
 V_P=\sum_{a\in P}(J_{a,+}-J_{a,-})^*(J_{a,+}-J_{a,-}).
$$
All four neighbors of $a$ contribute to the inner sum. For **every real** $y$ and either row of the table,

$$
 \boxed{
 L\succeq \tau I+(1-y)K_P+
 \left(1-\lambda-\frac{y^2}{f}\right)N_P+D_P+\frac f4 V_P .
 }
 \tag{1}
$$

| $f$ | $\delta$ | Periodic wall of length $T\ge3$ | Triangular droplet with $n\ge 8$ |
|---|---|---|---|
| 0.42 | 0.001 | $\tau=0.001T$ | $\tau=0.003n-8.939$ |
| 0.30 | 0.0055 | $\tau=0.0055T$ | $\tau=0.0165n-9.047$ |

For a periodic wall, $y=0.6$ in the first row gives $L-0.4K_P\succeq 0.001T I$. This comparison keeps every density interaction at full strength. For the physical Hamiltonian, set $p=\langle N_P\rangle$ and $k=\langle K_P\rangle$. If $p>0$, maximizing the right side gives
$$
 \langle L\rangle \ge
 \tau+k+0.8735p+\frac{f k^2}{4p}+
 \langle D_P+\tfrac f4V_P\rangle . \tag{2}
$$
If $p=0$ the hopping expectation vanishes and (1) applies directly. In fact one can choose a separate $y$ on each bridge in (1), since the completion below is local.

For example, if $\langle L\rangle\le o(T)$, the second row with $y=1$ forces
$$
 (1/0.30-0.8735)p\ge0.0055T+\langle D_P+0.075 V_P\rangle-o(T).
$$
In particular $p\ge0.002235T-o(T)$. The previous [occupation test](../coupled-walls/README.md#two-inequalities) required only about $0.000303T$. Equation (2) further requires a gain $-k$ proportional to length. The shifted bulk itself can have negative energy at $\lambda$. These are conditions for canceling the wall cost relative to that bulk with the specified cut term accounted for.

For a guarded droplet and $0\le\nu\le\lambda$, interpolate (1) at $y$ with the zero chemical potential bound $H-H_B-K_I\succeq K_P+N_P+D_P$. The latter follows by resetting $P$ on the active faces. In (2) replace the left side by the corresponding expectation at $\nu$, replace $0.8735$ by $1-\nu$ and multiply $\tau$ and both terms involving $f$ by $\nu/\lambda$. Thus the [bulk-width argument](../coupled-walls/README.md#consequences) can also use the stronger necessary conditions at $\nu=W$.

## Leaving the disagreement of the two faces in the bound

Consider a face touching $a\in P$. Reserve its charge contribution from the other two spins and its reference constant. Write $J$ for their removal sum, $b_a$ for removal from the bridge and $h^0$ for the face Hamiltonian with the bridge empty. Keep $h^0-fJ^*J/2$ in the active patch. The difference in energy consists of the hopping, $fJ^*J/2$, the density interaction with the bridge and $(1-\lambda)n_a/2$ after charging for the bridge.

Separate $(1-y)$ times the hopping. Complete the square with the rest using $f(J+yb_a/f)^*(J+yb_a/f)/2$. On summing the two faces this costs $y^2n_a/f$. Half the sum of the two squared norms bounds one quarter the squared norm of their difference. This proves the parallel terms of (1), including the remaining density and difference operators. No assumption about particle number on either ring enters.

At the deeper cut use exactly the same reduction as in [the two-patch estimate](../coupled-walls/README.md#from-the-physical-couplings-to-a-patch). After subtracting $K_I$, each crossing supplies at least $(1-\lambda)n_i/2$ on the bulk side. This leaves the 22-spin patch $A$ of that estimate with one change. Each of the four faces that touched a parallel bridge now contributes $h^0-f J^*J/2$ before its remaining chemical terms. The two-body density part keeps its full coefficient. Consecutive patches share only the central spin once the parallel terms have been accounted for.

We will prove
$$
 A_t+A_{t+1}\succeq 2\delta I,\qquad A_t\succeq -0.02 I. \tag{3}
$$
Sum the pair inequalities with weight one half for a periodic wall. For $T$ consecutive patches with open ends they give $(T-1)\delta-0.02$ using the endpoint bound, also for $T=1$. Use the [same triangle construction and count](../coupled-walls/README.md#corner-count-and-geometry), including the two end bridges in each parallel row. No face contains two of these bridges. Their endpoints have $s=-1,1$ or $s=3,5$ with $r,u\ge8$ in the coordinates of that side. Bridges from different sides or different rows cannot meet at a vertex. Within one row each such bridge joins the same two colors, and a triangle has only one edge of that color pair. Each of the $210$ unselected faces costs at least $-\lambda/3$ after its chemical term. This follows for a face meeting $P$ because $h^0-fJ^*J/2\succeq(1-f)h^0$ by density positivity, and by checking each of its remaining counts zero through two. All other faces use the ordinary face spectrum. The three sides have $T=n-7$ patches each, giving $\tau=3[(n-8)\delta-0.02]-210\lambda/3$.

## Occupation-dependent lower bounds

Let $q$ count the occupied spins of a 22-site patch, including both central endpoints. Use
$$
 a_q=\begin{cases}
 0.25& q=2,3,4,\\
 0.08& \text{otherwise}.
 \end{cases}
$$
The local checks construct matrices $F_q$ with
$$
 A|_q\succeq a_q I-F_q F_q^*,\qquad
 F_q^*F_q\preceq (a_q+0.02) I. \tag{4}
$$
The second inequality gives the endpoint in (3). Only counts two through four need columns. The use of a different floor on these counts makes the shared-spin comparison effective without needing large matrix tests at high occupation.

For $q\le4$ the vacuum is immediate and the other cases use the [signed orbit sums](../coupled-walls/README.md#local-blocks-and-overlap) of the two independent reflections exchanging sides and ends. The reduced costs are invariant under both reflections, since all four parallel faces have the same discount. Each integer orbit matrix $U$ has orthogonal columns with diagonal squared norms $d$. If $Y$ is a matrix of proposed coefficients in its coordinates, insert the columns $U Y$ in $F_q$. Check positivity of
$$
 U^*(A-a_q I)U+\operatorname{diag}(d)YY^*\operatorname{diag}(d).
$$
The second bound of (4) is checked by exact diagonal dominance. The proposals can be obtained from low eigenvectors, but need no spectral accuracy assumption.

### Higher counts

For $q\ge5$ first take $f=0.42$, since decreasing $f$ improves the operator. The allowance at each deeper crossing spin after its active chemical term is $0.5-\lambda=0.3735$. Use $0.3$ to complete a square and retain $0.0735 n_i$. Specifically, on the two remaining sites of that face, the coefficient on $J^*J/2$ becomes $0.375$ and the density remains unchanged. This follows by minimizing $\|J\psi+b_i\psi\|^2/2+0.3\|b_i\psi\|^2$ over $b_i\psi$. The resulting operator $B$ on 18 spins includes the original constant $c=14\lambda/6$.

Let $j$ count the occupied spins of $B$. The integer checks give the floors $-0.0225,0.035,0.18$ at $j=3,4,5$ respectively. For $j\le2$ use $c-2\lambda$. For $j<5$ add at least $(5-j)0.0735$ from the deeper spins. For $5\le j\le8$ use
$$
 B\succeq c+(j/5)(0.18-c)>0.08 .
$$
Indeed $B-c$ is a sum of a one-particle operator $U_1$ and a nonnegative density interaction $U_2$. On $j$ particles the sum $\sum_i b_i^*(U_1+U_2)b_i$ equals $(j-1)U_1+(j-2)U_2$ by counting removable spectators, proving the induction. For $j\ge9$ only two central spins occur on one face each and every other spin occurs on two faces. Each reduced face cost dominates $0.375$ times its ordinary reset cost. By the ordinary face lower bound $3(j_{\rm face}-1)/2$,
$$
 B\succeq 0.375\cdot\tfrac32(2j-16)-\lambda j+c>0.08 .
$$
This completes (4).

## Joint check on 43 spins

Reflect one patch so that both use site 16 for the shared spin. Besides this spin each has 21 private spins. Write $F$ for the direct sum of its columns, and $F_{qs}$ for the rows of $F_q$ with shared bit $s$. Their private count is $q-s$. Set
$$
 M=a_{q_L}+a_{q_R}-2\delta .
$$
Here $M$ is a positive diagonal operator on configurations of the pair. With $F_L,F_R$ each extended by the identity of the other private space, (4) reduces the desired pair bound to
$$
 [F_L\ F_R]^* M^{-1}[F_L\ F_R]\preceq I . \tag{5}
$$

The two diagonal blocks are identical. In a coordinate with local column count $q$ and opposite private count $l$, this block is $D_{ql}\otimes I_l$ with
$$
 D_{ql}=\sum_{s=0}^1\frac{F_{qs}^*F_{qs}}{a_q+a_{l+s}-2\delta}.
$$
The subscript on $I_l$ denotes the private space at count $l$. The check $D_{ql}\prec I$ needs only $l=0,\ldots,5$ because all larger counts have the same floors as five. The off-diagonal block $C$ is symmetric. For total count $n$, row $(i,y)$ with column $i$ of $F_q$ and opposite private word $y$ of count $l=n-q$, and column $(j,x)$ with column $j$ of $F_p$ and opposite private word $x$ of count $n-p$, the entry is zero unless $s=q+p-n$ is zero or one. Otherwise the entry is
$$
 C_{iy,jx}=\frac{F_{qs}(x,i) F_{ps}(y,j)}{a_q+a_p-2\delta}.
$$
These formulas follow by summing over the shared bit. They include the dependence of the other floor on that bit.

For each private count $l$ concatenate the columns of all $F_{qs}$ with $q-s=l$, giving $V_l$. Construct a square matrix $X_l$ with $X_l^*X_l\succeq V_l^*V_l$. This is a small Gram comparison verified by strict diagonal dominance. There is a contraction sending the columns of $X_l$ to the corresponding columns of $V_l$, since that assignment decreases all norms. Replace only the factors of $C$ by the corresponding columns of $X_l$, obtaining $C'$ in compact private spaces. The diagonal block $D$ keeps the original $D_{ql}$, tensored with identities of these smaller dimensions.

Test $I-D\pm C'\succ0$ in the compact spaces. Applying the contraction on each private space gives $I-D\pm C\succeq0$ in the original spaces. Indeed the image by congruence of $(I-D_{ql})\otimes I$ is dominated by the original $(I-D_{ql})\otimes I$, using the separate diagonal test. Private counts outside one through four have no off-diagonal factors. This proves (5) by symmetric and antisymmetric splitting. The two largest compact tests have orders 1,060 and 1,020 on the first row of (1).

## Why a direct two-patch extension fails at full hopping

There is an obstruction before any spectral clipping if one simply restores the physical parallel faces on an isolated pair. Take the original 26 spins per patch, with all fourteen faces at full diagonal strength, the four deeper allowances and all reference constants as above. Multiply just the parallel exchanges by $y$. The two patches share the three spins labeled 16, 22 and 24 after reflection. Keep these three empty. A trial on the other 23 spins at count three is checked by [exact Rayleigh quotients](ends.py). Its hopping expectation is negative and at $y=0.93$ the total energy is already negative. Thus two mirrored copies have negative energy throughout $0.93\le y\le 1$. A second trial gives a two-patch energy below $-0.035$ at $y=1$.

This rules out a positive lower bound on that isolated pair and even a positive linear combination of the two unadjusted patch operators, since the same trial is negative on each. The outward ends of this test are free. In an extended wall they must satisfy overlap constraints with the neighboring patches too. This is why the test does not establish negative wall energy.

## Replay

With 64-bit Linux, Bash, GNU C++17, Python 3.10 or newer, NumPy and SciPy, run from the repository root with assertions enabled.

```sh
bash research/parallel-walls/run.sh
```

The [replay](replay.log) includes the [geometry test](../coupled-walls/geometry.py), the negative trials and the [positive tests](parallel.py). The geometry test uses the original labels, which stay fixed as the coefficients vary.

* The one-patch integer construction uses units of $1/12000$ and signed orbit sums of at most four terms. Fourteen faces of counts at most three, four deeper allowances and the reference constant give absolute row sums below $2\cdot10^6$ before orbit compression. The same bound applies to the negative trials, with signed integer amplitudes of magnitude at most $10^6$ and final dot products in Python integers.
* For the local corrections, coefficients in $Y$ are rounded to millionths and checked below $600000$ in numerator magnitude. Products use at most 16 columns and orbit sizes at most four. The shifted raw orbit numerator is checked below $600000$ before rescaling to denominator $3\cdot10^{12}$. These operations fit signed 64 bits. Exact column square sums below $10^{12}$ are checked before the signed Gram products for $F$.
* For the compact overlap checks, round the proposed $X_l$ at scale $10^9$ and verify its Gram excess using Python integers. In units of $1/(3\cdot10^{12})$ take entrywise floors of $I-D$ and $C'$ separately, then subtract twice the matrix order on the diagonal. The absolute row sum of the rounding error is at most that amount. These operations use arbitrary precision before conversion to signed 64 bits.
* The [integer residual check](../coupled-walls/verify.cpp) and its [size guards](../coupled-walls/README.md#replay-and-integer-checks) apply to all the scaled local and compact matrices. Floating point proposes the columns and factors. Exact inequalities decide acceptance.
