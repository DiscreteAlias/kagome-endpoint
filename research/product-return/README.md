# Full product return at five marks

In the [five-mark calculation](../five-contact/README.md#spaces-and-two-return-maps) two maps constrained the contact vectors. **The condition on the product return can be removed entirely.** The proof keeps all four departing sizes, all relative displacements and the physical coupling to occupied crossings. Only the remaining four-to-five map needs a restriction in this model.

Use the Heisenberg point with exchange one, total excess two and the same packet weights, crossing spaces and span conventions as before. Write $P$ for all contact words through four marks, $D$ for those with exactly five marks, both in three columns, $E$ for the product exterior and $F$ for occupied crossings. Keep one [donor rule](../open-crossings/README.md#trial-spaces-and-charge-rules) at a time. The packets at large separation each retain 2,475,348 terms. Use $T=DHP=T_g+T_b$ with the previous [direction rule](../five-contact/README.md#the-direction-rule).

At $q=k_x^2+k_y^2-k_x k_y\le0.195$ the physical compression to
$$
 P\oplus E\oplus F\oplus\{d\in D:T_b^*d=0\}
$$
has spectral bottom and essential threshold equal to the separated energy $C(k)$. At every momentum its bottom is at least $C(0)=2U_{\rm d}$. The condition is on a sum of amplitudes and allows cancellations.

The following stronger estimate applies with **no condition** on $d$ in $P\oplus E\oplus F\oplus D$. For $\psi=(p,e,z,d)$ let $e_3$ be the span-three product part. Let $d_b$ project $d$ onto words with at least one reference leaf that can be removed by a nonzero matrix element of $T_b^*$. Then

$$
 \langle\psi,(H-C(k))\psi\rangle\ \ge\
 \sigma\|e_3\|^2+(0.2714-c)\|p\|^2+(0.297-c)\|d\|^2
 +0.057\|d_b\|^2+2\operatorname{Re}\langle p,T_b^*d\rangle. \tag{1}
$$

| Region | $c$ | $\sigma$ |
|---|---:|---:|
| $q\le0.00015$ | 0.2522 | 0.013314 |
| $q\le0.195$ | 0.27134 | 0.001844 |

The first row also works at arbitrary momentum with $C(0)$ replacing $C(k)$. Near the [off-axis test](../matched-cutoffs/four/README.md), use the first row and complete the square in $p$. A vector of energy below $C(k)$ must satisfy **both**
$$
 \|T_b^*d\|>0.0293\|d\|,\qquad
 \|T_b^*d\|>0.044\|d_b\|.
$$
The result leaves open whether such lowering actually occurs. It also leaves open binding in the unrestricted spin problem. This is a computer-assisted proof outside Lean.

## The crossing allowance depends on the outer column

Use the [two-return estimate at span three](../open-crossings/README.md#paying-for-the-two-returns-in-the-crossing-space). Its outer star test charged $0.16I$ for each side. For one outer column define its charge by counting the particles on its rings relative to one per ring and adding **every occupied bridge touching the column once**, including bridges leading inward. Let $A$ indicate that this charge is one and at most one ring there differs from the alternating reference. Denote the two indicators by $A_L,A_R$.

Every local block charged by the outer star test lies in $A=1$. All other rings in that column are in the reference, all occupied bridges touching it meet the actor, and the actor with its bridges has two particles. The diagonal weights on these blocks sum to at most one, as before. The span-three bound is therefore
$$
 H_F\succeq I+N-0.16(A_L+A_R)+0.868(P_L+P_R).
$$
No invariance of $A$ under the full crossing Hamiltonian is used. The two projections $P_L,P_R$ pay the physical openings from $P$ and $D$ exactly as before, since at each fixed side the two images have disjoint mark counts.

The outer indicators commute with $N$, the supplying-side occupation on the inner column, and are unchanged by a product emitting across the seam. Refine the [width-one packet sums](../overlap/README.md) by outer indicator $a$ and grade $m$. Write $D_{a,m}$ for the weighted mass at width at most one and $S_{a,m},B_{a,m}$ for the supplying contraction and double-occupation part at width one. Set $D_1=\sum_{a,m}D_{a,m}$. With $u_{a,t}=c+0.16(a+t)$ the debit on $e_3$ is bounded by

$$
 \frac1{2D_1^2}\sum_{a,m,t,n}
 \left(S_{a,m}-\frac{B_{a,m}}{2-u_{a,t}}\right)
 \frac{D_{t,n}}{1-u_{a,t}}. \tag{2}
$$

Indeed a single opening has physical coefficient $1/2$ and $N$ on the output is zero or one. Both supplying sides contribute equally by inversion, and they differ in charge after subtracting the seam. Distinct seam edges and outer anchors give orthogonal outputs. Apply the inverse of the remaining diagonal bound separately at each pair of indicators. [The contraction](outer.cpp) uses actual marked extremes, including a bridge entering the outside column from the next one. The [refined sums](outer.dat) recover the older packet masses and contractions exactly after summing over indicators. Equation (2) is below 0.054464 and 0.056675 on the respective rows of (1).

## Inverting the local five-mark remainders

Retain all constants, diagonal prices and leaf gains of the [five-mark star inequalities](../five-contact/README.md#the-diagonal-block-and-its-gains-per-leaf). For a left extreme actor in $D$ the outward opening cost $0.289O_i$ is needed only when there is an occupied bridge between the actor column and the next one. Otherwise adding a left column produces no occupied seam. The bridge that creates the new outside mark identifies the actor and direction, so the output projection can be dropped **after** the seam restriction on the input. The two rightward directions are 0 and 5. Use inversion on the right.

Consider a transition from $E$ that loses the left outside column. It could only have span three. The actor in the surviving column receives the particle from the unique bridge to that outside mark. Erase the actor and its incident bridges. The fixed spectator of the resulting star has no occupied seam between the surviving column and the middle one, because the transition came from a product. Thus for this star we need to subtract $0.289O_i$ only on incident masks $b$ using direction 0 or 5. This restores a positive term on coordinates without those incident edges while retaining the response through **all** allowed masks. All other star remainders remain positive by the earlier bound.

The spectator consists of the opposite packet word with $r$ marks, and a vertical list $L$ giving $k$ persistent marks outside the actor. Let $h$ give the directions to the opposite word's neighbors in directions 0 and 5, and $f_0$ the directions to persistent neighbors from $L$ in directions 1 and 4. We have $|h|<r$ because the opposite extreme is two columns away. The five-mark block keeps the entire marked support. A lost spectator mark is restored by a forced incident bridge. For a product return the set $\ell$ of such forced directions must be vertical. Hence take
$$
 \ell\subseteq\{1,4\}\setminus f_0,\qquad
 |\ell|=4-r-k,\qquad f=f_0\cup\ell\cup h .
$$
Use every $\ell\subseteq b\subseteq f$ at the given local count $n$, excluding the alternating actor line if $b$ is empty. Different $\ell$ give separate blocks at fixed spectator and actor. Different $L$ and opposite words identify distinct spectators. Only an extreme actor on the departing side can receive the emission, so each star remainder is used at most once. In particular, left and right images in $D$ need not be orthogonal.

For this block let $Q$ be $2\cdot10^6$ times the raw star matrix in physical units after all the subtractions, including the **full** gain $g_i$ used in the earlier direction rule. Its integer construction in [the verifier](response.py) certifies $Q\succeq I$ by the Gram residual test on 87 blocks. We use the same [two incoming anchors and raw normalization](../four-contact/README.md#return-from-the-product-exterior) as in the four-mark calculation. Extend the [list construction](ports.cpp) to all four possible surviving sizes. There are [1,207 lists](ports.dat) before selecting the target rows. For a given $\ell$ the matrix $V_{L,\ell}$ keeps only target rows of that block. The two columns correspond to left anchors $(x-1,y+1)$ and $(x-1,y)$ for actor $(x,y)$. All paths into a common row and column are added before forming any square. The raw matrix element uses the doubled action. If $\eta_L=6^5\prod_{j\in L}(W_j/6)$ over changed rings of squared norms $W_j$, the input matrix is $\sqrt{\eta_L/(4D_1)}V_{L,\ell}$ times the normalized opposite amplitude.

Completing squares in these remainders and dividing out the squared opposite amplitude costs at most

$$
 \frac{10^6}{2D_1}\sum_{L,\ell}\eta_L
 V_{L,\ell}^*Q^{-1}V_{L,\ell}\preceq \rho_r I .
$$

The [integer residual calculation](../four-contact/verify.py) checks each possible $h$ separately. Floating point proposes a solve, and all upper bounds use integer products, the certified $Q\succeq I$, and two-by-two determinant checks.

| $r$ | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|
| $\rho_r$ | 0.000001 | 0.000068 | 0.012069 | 0.053267 |

Each input occurs at two actor heights and on two departing sides. With $p_r$ the opposite packet's grade probabilities, the entire debit on $e_3$ is below
$$
 4\sum_r p_r\rho_r<0.024704 .
$$

## Remaining four-to-five map

The [earlier four-mark product debit](../open-crossings/README.md#direct-product-return) of 0.294801 still uses only the four-mark star remainders. Subtract this, the five-mark debit and (2) from the [weighted product surplus](../overlap/README.md#the-weighted-comparison). This gives the two values of $\sigma$ in (1) rounded down. All other spans have nonnegative remainder. For the global lower bound use the zero-momentum comparison by absolute product amplitudes.

At this point the full diagonal sums of the four-mark prices, the five-mark floor and all the leaf gains remain. Pay $T_g$ by its [direction rule](../five-contact/README.md#the-direction-rule), leaving at least $0.2714 I$ on $P$. Each $T_b$ return still has an unused gain of at least 0.057 at the absorbing actor. Indeed if multiple forced leaves point to that actor, none is selected since a selected parent has three persistent spectators. For exactly one forced leaf its direction and actor identify the parent support and old incident mask. All possible nonzero parent ring modes have the same selection since the alternating mode cannot emit. Thus a nonselected return never spends the selected return's gain at the same actor. Different actors use different gains. This leaves at least $0.057\|d_b\|^2$ and proves (1).

The form estimates pass to each momentum on finite relative tests by phased translation over growing squares, followed by closure, as in the four-mark comparison. Restrict to the kernel of $T_b^*$ in that fiber only after establishing the inequality. Expanding product boxes escaping to infinity give the matching essential threshold. As before one may use any common finite crossing mark cap at least 15 and then take the form closure of the union.

## Replay

From the repository root use Bash, GNU C++17, Python 3.10 or later, NumPy and SciPy with assertions enabled.

```sh
bash research/product-return/run.sh quick
bash research/product-return/run.sh
```

The quick test replays the previous contact check and verifies both new bounds from the stored tables. The full version also rebuilds those tables from the packet. An absolute path in `WAVE` selects an existing packet with a checked SHA-256 digest. [Reference output](replay.log).
