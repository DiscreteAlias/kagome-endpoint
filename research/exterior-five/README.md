# Large-diameter competition at one excess

In the Heisenberg model at unit exchange let $B_{D,5}$ be the one-excess infimum on [orthogonal words](../matched-cutoffs/separation.md#model-and-operators) with coarse **maximum-norm diameter at least $D$** and **at most five marks in total**. Both restrictions are imposed on each word of a superposition. Let $B_D$ omit the mark cap. All of the following lower bounds hold on the plane and at every total momentum.

| $D$ | $B_{D,5}$ at least |
|---:|---:|
| 22 | 0.127060 |
| 24 | 0.138470 |
| 32 | 0.162750 |
| 64 | 0.183180 |
| 40961 | 0.189050 |

Thus no trial confined to this sector at diameter 22 or larger competes with the [one-excess trial](../pair-response/README.md) below $0.126093$. Moreover for every $D\ge64$,
$$
 B_D\le e_1+e_0^\circ<0.180321859157<0.183180\le B_{D,5}.
$$
Here the upper estimate on the plane uses the [nonempty neutral packet](../neutral-mode/README.md#a-large-diameter-trial) and a distant excess. Even an optimal five-mark exterior cannot match this particular unrestricted construction. The lower estimates do not apply directly to vectors with components above five marks. The [ground-state overlap](../isolated-groups/grid.md) and $W<e_1$ remain open. This is a computer-assisted proof outside Lean.

## A common budget on two copies

First use independent nonempty plane words of charges $q,1-q$, with one shared budget of five marks. The lower form on this direct sum is at least the diagonal price $b_m$ depending on **total** mark count $m$. In millionths,
$$
 (b_2,b_3,b_4,b_5)=(200296,189051,189067,189053)/10^6.
$$

If one charge is negative the other is between two and five. It has at most four marks. Use the [global bound 0.2768](../four-contact/README.md) at charge two, and the [0.548428 bound](../matched-cutoffs/five/exterior.md#other-channels) for charges three through five. Nonnegativity on the other copy suffices.

For the remaining split, write $i$ for the grade of the charged region and $j$ for the grade of the neutral region. The following rows bound the **whole** active Hamiltonian through the remaining budget by a diagonal form. The spectator is fixed only in grade, and the two copies can be entangled. Entries are rounded down in millionths.

| Active charge | Spectator grade | Active 1 | Active 2 | Active 3 | Active 4 |
|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 143430 | 64195 | 16007 | −310328 |
| 1 | 2 | 156016 | 142870 | 120265 | |
| 1 | 3 | 231000 | 275000 | | |
| 1 | 4 | 381966 | | | |
| 0 | 1 | 56866 | 58375 | −34743 | −181701 |
| 0 | 2 | 124856 | 46197 | −85947 | |
| 0 | 3 | 201069 | 68857 | | |
| 0 | 4 | 500000 | | | |

For each $(i,j)$ add the charged price in row $j$, column $i$ to the neutral price in row $i$, column $j$. These numbers give the displayed $b_m$ after minimizing at $m=i+j$. This use of spectator projections works because they commute with the active operator and with the joint cutoff.

* For the first row interpolate the two [four-grade tests](../matched-cutoffs/five/exterior.md#lower-bound-for-the-one-plus-one-channel) with weights 0.743 and 0.257 on the tests labelled $V,U$ respectively. Each test holds for the entire active operator and gives equal prices on the two singleton sectors.
* Use 0.687 of the [matrix inequality through three marks](../matrix-response/README.md#three-operator-inequalities), dropping the positive opening term, and 0.313 of the previous three-grade test at prices $(187000,145000,55000)$, taking the smaller singleton price.
* Reprice the [singleton and dimer comparison](../matched-cutoffs/four/two_price.md) at a common singleton price 0.231 and pair price 0.275. On an adjacent pair the verifier subtracts the pair price and completes squares with separate endpoint costs. It certifies the full 286-dimensional joint matrix in the integer basis, then sums the rotated costs on a singleton and checks its remaining 15-dimensional form. A nonadjacent pair contains a nonreference ring with one or three particles, itself costing over 0.275. For a lone charged mark use the earlier 0.381966 test.
* The three neutral price files use the [star enumeration](../matched-cutoffs/five/exterior.md#local-prices-through-four-marks) with charge zero. For each actor freeze nonincident variables, keep its particle count including incident bridges, and let $k$ count persistent spectators after erasing these bridges. With $f$ the mask of persistent neighbors and $b$ the incident occupation mask, retain $k+|b\setminus f|<t$ at active cap $t$. The actor stays marked, including the alternating mode only with a nonempty mask. All changed spectator marks are alternating leaves. The [verifier](check.py) regenerates the three lists of local forms, confirms $10^6 H_{\rm doubled}-2\operatorname{diag}(d x)\succ0$ for squared mode norms $d$ and prices $x$, then sums them on every admissible row. This includes disconnected supports since the frozen data require only adjacency. The single neutral mark is a one-particle ring orthogonal to the alternating mode, with first energy $1/2$.

## Splitting on empty coordinate gaps

For a support $S$ of size $m$ assign each ordered nonempty bipartition $A,B$ and axis $l=1,2$ the raw weight
$$
 g_S(l,A,B)=\left(\min_{x\in B} x_l-\max_{x\in A} x_l-1\right)_+.
$$
The positive entries on each axis are exactly the lengths of the empty gaps between consecutive occupied coordinates. On an axis of span at least $D$ their sum is at least $D-m+1$ in at most $m-1$ entries. Thus the Euclidean norm $N_S$ satisfies
$$
 N_S\ge (D-m+1)/\sqrt{m-1}.
$$
Split by $\chi_S=g_S/N_S$ as in the [ordered partition isometry](../matched-cutoffs/separation.md#bottom-of-the-essential-spectrum), using an extra orthogonal label for the axis. The two colors are never adjacent. The union recovers the original word and the two ordered supports recover the partition at each fixed axis. Local matrix elements on the same support are unchanged. For an opening adding $y=x+h$ from the retained actor $x$, a positive cut of the larger support necessarily puts $y$ in the actor's color. Removing $y$ cannot lose a whole color. Conversely every surviving transition in the two-copy matrix has this same physical action. This compares the entries before summation over translates, preserving phases at any momentum.

Match the lists of cuts on $S$ and $S'=S\cup\{y\}$ by that color rule and pad with zeros. An opening narrows at most one gap by one on each axis that changes. It cannot create a new positive gap, since each coordinate of $y$ differs from that of $x$ by at most one. Hence
$$
 \|\chi_{S'}-\chi_S\|^2=
 \frac{\|g_{S'}-g_S\|^2-(N_{S'}-N_S)^2}{N_SN_{S'}}
 \le\frac{h_1^2+h_2^2}{N_SN_{S'}} .
$$
The transition in the pulled back two-copy form has gained a factor $\langle\chi_S,\chi_{S'}\rangle$. Its deviation from one is half this squared difference. The two conjugate entries remove the half in the absolute energy error.

Write $u_j$ for the norm at grade $j$. The error from $j$ to $j+1$ is at most $a_j u_j u_{j+1}$ with
$$
 a_j^2=\frac{6j(j+1)j(j-1)}{(D-j+1)^2(D-j)^2},\qquad j=2,3,4 .
$$
Indeed an opening has norm at most $1/\sqrt2$. In Cauchy–Schwarz charge $h_1^2+h_2^2$ to the input, so its squared sum is at most $12j$ over actors and directions. At the output there are at most $j+1$ possible new endpoints, and at each such endpoint the [incoming projections](../strict-addition/grid.md#orthogonal-incoming-leaf-projections) are orthogonal. Insert both norm bounds for $N$ above. The same count works in a fiber using the lifted incidence list, or by translating finite tests into growing plane windows.

Thus the lower form is at least
$$
 \sum_{j=2}^5 b_j u_j^2-\sum_{j=2}^4 a_j u_j u_{j+1}.
$$
At each proposed lower bound $c$ check the positive pivots $v_2=b_2-c$, $v_{j+1}=b_{j+1}-c-a_j^2/(4v_j)$ in rationals. This proves the table.

## Reproduction

Run the following from the repository root with Python 3.10 or newer, NumPy and SciPy. The first command verifies the new tests. The others replay the input estimates from earlier work.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B research/exterior-five/check.py
bash research/matched-cutoffs/five/verify_exterior.sh
bash research/matrix-response/run.sh
bash research/four-contact/run.sh quick
```

The floating point steps only generate candidate factors. The dimer check uses the previous integer Schur rounding and fraction-free positivity routines. For the stars the raw matrix entries have magnitude at most 54, each local mode has at most six entries of magnitude at most two and squared norm at most 12, and prices have magnitude below $10^7$ in millionths. The initial products fit signed 64 bits. The final integer Gram residual test uses the same bounds as the previous star verification. Sample gap checks exercise the matching rule on small supports. The geometric proof above applies at arbitrary distances.
