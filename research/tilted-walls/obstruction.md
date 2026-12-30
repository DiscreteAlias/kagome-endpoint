# Why count five must enter the wall comparison

For the [physical 26-spin patch](../full-walls/README.md#an-obstruction-for-a-longer-open-strip-at-01265) and its [22-spin reduction](../full-walls/README.md#local-reduction), a nonnegative uniform floor above count four fails well before the one-excess upper bound. In the five-particle sector the physical patch has a negative direction already at $\mu=0.104$. The reduced patch has one at $\mu=0.100$ even using the maximum allowed coefficient $w=(1-2\mu)/(2(1-\mu))$. Both conclusions persist at higher shifts through $0.1265$.

On the entire interval $0.126\le\mu\le0.1265$ the following are **lower bounds** for the dimensions of negative subspaces. A sign pair denotes side and end parity in that order.

| Patch | Count | $(+,+)$ | $(+,-)$ | $(-,+)$ | $(-,-)$ |
|---|---:|---:|---:|---:|---:|
| Physical | 3 | 3 | 2 | 4 | 2 |
| Physical | 4 | 4 | 2 | 3 | 3 |
| Physical | 5 | 2 | 1 | 1 | 1 |
| Reduced | 5 | 2 | 1 | 1 | 1 |

For example, consider a local comparison of the [reflected form](../wall-corrections/README.md#a-correction-that-cancels) in a count block with patch matrix $A_q$,
$$
 A_q\succeq a_q I-(F_q F_q^*+R_e F_q F_q^* R_e^*)/2,\qquad a_q\ge0.
$$
On either end parity the subtracted matrix compresses to the Gram product of the projection of $F_q$ onto that parity. Every strictly negative subspace there must inject under $F_q^*$. Thus on the physical patch the columns must number at least 7, 7 and 3 at counts three, four and five respectively. If each column also has definite end parity, the respective bounds increase to 11, 12 and 5. The reduced count-five test alone requires at least three columns, including components of each side parity. These obstructions concern the local floor comparison. A joined pair or a periodic strip can still have a positive margin.

## Integer tests

Use all 14 faces with the [physical numbering](../wall-corrections/limits.md) and the four deeper allowances $(1-\mu)n_a/2$ on the physical patch. In the reduction, remove the deeper spins and lower the four corresponding kinetic coefficients to $w$. In both conventions the coefficient of $-\mu$ at count $q$ is
$$
 D=q-7/3-m/2 ,
$$
where $m$ counts the six end spins. In particular $D\ge1/6$ at $q=5$, and $w$ decreases with $\mu$. To bound the reduced operator from above it suffices to round $w$ **up**. The checks use $5334/12000$ at 0.100 and $5136/12000$ at 0.126. For the interval claim on the physical patch use $D\le q-7/3$, so that the upper test matrix in units of $1/12000$ is
$$
 12000 A_q(0.1265)+(6q-14)I .
$$

The two reflections commute with the test matrices. In each parity sector, round proposed low modes to integers in a signed orbit basis and lift to integer columns $X$. For the scaled test matrix $B$, check that $-X^*BX$ is strictly diagonally dominant with positive diagonal. This proves strict negativity and independence simultaneously. Across the four sectors the subspaces are orthogonal in norm and energy. Each scaled matrix has absolute row sums below two million. The orbit sum has four terms with coefficients bounded by one million each, so $BX$ fits signed 64 bits. Final products use Python integers. Only the verified inequalities enter the result.

Run `OPENBLAS_NUM_THREADS=1 python3 -B research/tilted-walls/obstruction.py` from the repository root with NumPy, SciPy and assertions enabled. [Reference output](obstruction.log). This research proof is outside Lean.
