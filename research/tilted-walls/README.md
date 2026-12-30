# Both side parities in the coherent wall correction

At unit exchange use the [seven-column wall](../coupled-walls/README.md#two-inequalities), keeping physical hopping throughout the active strip. Write $A=H-H_B-K_I$ and $r=R-R_B$. The bulk terms use the deeper cut reset to vacuum, and $K_I$ is the exchange on its bulk side. The following are operator inequalities on arbitrary states, including entanglement with the bulk. Decimal constants are exact.

| Shift $\mu$ | Periodic $T\ge3$, lower bound on $A-\mu r$ | [Triangular droplet](../coupled-walls/README.md#triangular-droplet) $n\ge8$, lower bound on $A-\mu r$ |
|---:|---:|---:|
| 0.030 | $T/1000$ | $0.003n-2.178$ |
| 0.035 | $3T/4000$ | $0.00225n-2.531$ |

This increases the [previous maximum shift](../wall-corrections/README.md) from 0.023 to 0.035. A positive periodic margin holds for every $0<\mu\le0.035$ by interpolation with $A\succeq0$. At shift $0.1265$, if $\langle H-H_B-0.1265r\rangle\le o(T)$ and $\langle K_I\rangle\ge-o(T)$, the first row requires
$$
 \langle r\rangle\ge 2T/193-o(T).
$$
In fact if the same upper comparison holds at any $0<\nu\le0.1261$, competition requires $\nu>0.035$ and $\langle r\rangle\ge10T/961-o(T)$. For a guarded triangular droplet with perimeter-order excess approaching width $W$, the [reset bulk comparison](../coupled-walls/README.md#consequences) and the analogous assumption on $K_I$ require $W>0.035$ and $\langle r\rangle\ge30n/961-o(n)$. Indeed if $W\le0.035$ interpolate with $A\succeq0$ at zero shift. For larger $W$, use the first row and $W\le e_1<0.1261$. The unrestricted wall energy near the single-excess upper bound remains open. These are computer-assisted research results outside Lean.

At higher shifts, [count five already has negative directions](obstruction.md) in all four parity combinations on both the physical and reduced patches throughout $0.126\le\mu\le0.1265$. This obstructs a nonnegative local floor that omits these modes.

## Local matrices

Use the [22-spin reduction](../full-walls/README.md#local-reduction) $B$ with $w$ on the four deeper faces, and the [reflected correction](../wall-corrections/README.md#a-correction-that-cancels). Label the count by $q$, including all six end spins in full, and denote end reversal by $R_e$. The following integers use units of $1/12000$. The symbol $a_*$ denotes the common floor for $q\ge5$.

| $\mu$ | $w$ | $a_0$ | $a_1$ | $a_2$ | $a_3$ | $a_4$ | $a_*$ | $c$ | $\delta$ | $b$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 360 | 5814 | 840 | 480 | 288 | 612 | 1140 | 480 | 2160 | 12 | 216 |
| 420 | 5782 | 980 | 560 | 348 | 696 | 1320 | 372 | 2892 | 9 | 252 |

For $q=2,3,4$ form columns $F_q$. Each column has definite parity under the reflection exchanging the two sides of the wall. For $q=2,3$, the operator $G=F_qF_q^*$ mixes the two **end** parities within each of the two **side** parities. The checks verify nonzero cross terms separately in both. This addresses the [obstruction to using just one side parity](../wall-corrections/limits.md). For $q=4$ the columns have definite end parity. Set $G=0$ otherwise and write $G'=R_e G R_e^*$. Check
$$
 B\succeq a_q I-(G+G')/2,\qquad F_q^*F_q\preceq(a_q+b)I.
$$
The first comparison at counts zero and one follows by dropping the nonnegative physical terms. At counts two through four it splits into four independent orbit tests, since the reflected average cancels the mixed end terms. For each [signed orbit matrix](../coupled-walls/proof.py) $U$, put $d=U^*U$ and let $Y_U$ be the coefficient matrix in $F_q=\sum_U UY_U$. The check is $U^*(B-a_q I)U+dY_UY_U^*d\succeq0$.

The [30](modes-30.txt) and [35](modes-35.txt) files contain the integer proposals at counts two and three in that order. For each count the first row gives the two side widths. The four successive blocks, in the orbit order of `symmetry`, contain the corresponding side's columns of $10^6 Y_U$ with the other side omitted. The count-four proposals use the low eigenmodes in the four sectors directly. The proof checks the rounded matrices independently of the proposal method.

### Using higher modes

A low-mode truncation can overestimate compatibility across the three shared spins. We allowed each proposed column to include higher local eigenmodes. In each normalized orbit basis decompose $B-(a_q+0.0001)I$ into a negative block $-D_-$ and a positive block $D_+$. With a rectangular real parameter $T$ use columns
$$
 Y=\begin{pmatrix}
 D_-^{1/2}(I+T^*T)^{1/2}\\
 D_+^{1/2}T
 \end{pmatrix}.
$$
Adding $YY^*$ gives a positive semidefinite matrix, as follows by factoring the result with block column $\begin{pmatrix}D_-^{1/2}T^*\\ D_+^{1/2}(I+TT^*)^{1/2}\end{pmatrix}$. The equality uses $(I+T^*T)^{1/2}T^*=T^*(I+TT^*)^{1/2}$. Within a side parity one may then right-multiply the combined columns of the two end parities by the positive square root of a block matrix with identity diagonal blocks and adjustable off-diagonal block. The reflected average stays unchanged. We varied these parameters using the largest pair Gram eigenvalues at total counts five and six. Only the integer inequalities enter the result.

### Counts above four

Test the Gram matrix of the 22 hard-core creation maps on the count-four columns. Its order is 286 or 396. This gives $\sum_j b_j^* G b_j\preceq cI$ on count five, where $b_j$ is hard-core removal and $G$ here acts on count four. Since the count-four correction vanishes, the [removal identity](../wall-corrections/README.md#local-comparison-and-higher-counts) gives
$$
 B_5\succeq tI,\qquad t=(5a_4-a_0-c)/4.
$$
Here $t<a_0$. Iteration still gives $B_q\succeq[a_0+(q/5)(t-a_0)]I\succeq a_*I$ through $q=10$. At $q\ge11$ the 14 faces have total occupation at least $2q-6$. The density interactions sum to at least $2q-6-14$ since $\binom{j}{2}\ge j-1$ on each face. Dropping the positive removal squares leaves $B_q\succeq (2q-20+a_0-\mu q)I\succeq a_*I$.

## Both signs at fixed side parity

Take $Q=(G'-G)/2$, so $B+Q\succeq a_q I-G$ and $B-Q\succeq a_q I-G'$. To check $(B+Q)_t+(B-Q)_{t+1}\succeq2\delta I$ reflect the second patch so both use end zero and the same $G$. The three shared spins are then $(16,18,20)$ in each patch. Use the [two-patch Gram comparison](../wall-corrections/README.md#comparison-across-shared-spins), including all mixed terms from the shared spins. The diagonal blocks are $D_{ql}\otimes I_l$ and the off-diagonal block is $C$. It suffices to show $I-D_{ql}\succ0$ at all private counts $l$ and $I-D\pm C\succ0$ on each joint count $n$. The diagonal tests stabilize at $l=5$, and only $2\le n\le8$ can give nonzero $C$.

The diagonal and mixed blocks commute with simultaneous side reflection. On column $i$ of count $q$, this reflection acts by the column parity $\tau_i$ times reflection on the opposite private space. Write $F_{qs}$ for the rows at shared mask $s$, with the central spin in the low bit. If $\bar s$ exchanges the other two bits, the private reflection maps $F_{qs}(:,i)$ to $\tau_i F_{q\bar s}(:,i)$. Hence at private parity $u=\pm1$ the projected columns are
$$
 V_{qs,u}(:,i)=(F_{qs}(:,i)+u\tau_i F_{q\bar s}(:,i))/2.
$$
At fixed private count $l=q-|s|$ and parity $u$, concatenate these columns keeping one mask per reflection pair and omitting the forced zeros. Use either the same columns or compact columns $X$ with $X^*X\succeq V^*V$. Restore the omitted columns by the same signs. A single contraction then sends all these compact columns to the projected columns at that private count and parity.

In the Gram test of total side parity $h$, column $i$ of count $q$ uses private count $n-q$ and parity $h\tau_i$. Use the corresponding identities in $I-D$ and form the compact mixed block with entries
$$
 C'_{iy,jx}=\sum_{s:\,|s|=q+p-n}
 \frac{X_{qs,h\tau_j}(x,i)\,X_{ps,h\tau_i}(y,j)}{a_q+a_p-2\delta},
$$
where $j$ has count $p$. The private parity in each factor comes from the **opposite** column index. The same contraction acts on every column in a diagonal block of a fixed count and column parity. Thus congruence maps $C'$ to the desired parity restriction of $C$, while the image of the positive diagonal complement is dominated by the true diagonal complement. This proves the comparison from the compact tests. The largest matrix has order 2466.

Sum the pair inequalities with weight one half. The corrections cancel in a periodic strip. On an open segment with $T$ patches include the missing oriented operator at each end with weight one half. Both orientations are bounded below by $-bI$, so the total is at least $(T-1)\delta-b$. On a triangle use $T=n-7$ for each side and [charge the 210 remaining faces](../coupled-walls/README.md#corner-count-and-geometry) at $-\mu/3$ each. This gives $3[(n-8)\delta-b]-70\mu$.

## Replay

Run from the project root on 64-bit Linux with Bash, GNU C++17, Python 3.10 or later, NumPy and SciPy. Enable assertions. Allow several minutes and 2 GiB of RAM.

```sh
bash research/tilted-walls/run.sh
```

[Reference output](replay.log). The [verifier](verify.py) uses the earlier [integer residual test](../coupled-walls/verify.cpp) and [rounding rules](../wall-corrections/README.md#replay). The local factors are in millionths, with at most 32 columns and entries of magnitude at most 600000 before applying orbit matrices. The same integer bounds as in the predecessor test apply. Each column has integer squared norm below $10^{12}$, checked before the removal and private Gram products. Twice a projected column has squared norm at most $4\cdot10^{12}$. Compact columns at scale $10^9$ are checked with integer diagonal dominance of the Gram surplus, using Python integers. The mixed block uses Python integers and the same rounding debits as before. In the diagonal block there are at most eight signed summands per entry, and in the mixed block at most three. Both signs and both side parities are tested at every relevant count.
