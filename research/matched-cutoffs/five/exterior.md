# Separated spectrum through five total marks

At the Heisenberg point let $C_{5,r}(k)$ denote the joint five-mark threshold for two nonempty separated regions of excess $r$ and $2-r$ at common momentum $k$. Write $C_5(k)=\min_r C_{5,r}(k)$, the bottom of the essential spectrum by the [finite-cutoff separation argument](../separation.md). Use axial coordinates in radians and put $q=k_x^2+k_y^2-k_x k_y$.

The computer-assisted bounds are

$$
\begin{aligned}
 0.286752 &\le C_{5,1}(k)< 0.34133+0.03082q,\\
 0.460299 &\le C_{5,0}(k)= C_{5,2}(k),\\
 0.548428 &\le C_{5,r}(k) \qquad (r\notin\{0,1,2\}).
\end{aligned}
$$

In particular $C_5(k)=C_{5,1}(k)$ for $q\le3.85$. At $k=(2\arctan(1/1024),2\arctan(1/256))$, the bound $q<0.000051$ gives $C_5(k)<0.341332$. Even at $k=0$ the threshold is **below the four-mark lower bound of 0.428**. A contact energy below the old threshold alone cannot show binding at five marks. These estimates do not decide the unrestricted interaction.

## Lower bound for the one-plus-one channel

A row conditions on the spectator and bounds the **whole** active operator through the remaining number of marks, with a diagonal price for each indicated sector. At one mark use the subspace $V$ spanned by cyclic separation sums and its orthogonal complement $U$ as in [the dimer argument](../four/two_price.md). At grade $j>1$ use the full projection $P_j$. Prices below are in millionths.

| Spectator | Active $V$ | $U$ | $P_2$ | $P_3$ | $P_4$ |
|---|---:|---:|---:|---:|---:|
| $V$ | 143430 | 143430 | 51859 | 17808 | −95208 |
| $U$ | 143430 | 143430 | 99859 | 10801 | −932248 |
| $P_2$ | 235000 | 187000 | 145000 | 55000 | |
| $P_3$ | 269000 | 276000 | 232000 | | |
| $P_4$ | 381966 | 1219000 | | | |

For each active term, the orthogonal spectator sectors commute with that term and the joint cutoff. Reverse the roles for the other term. Adding the table and its transpose on all allowed entries gives a minimum of 286752 at $(U,P_4)$ and its transpose. This accounts for entanglement, including transitions between different allocations of the five marks. It never fixes an individual mark count for both terms at once.

The last three rows respectively use the [triple response](../four/contact_star.md) with shift 0.055 and pair price 0.145, the [two-endpoint test](../four/two_price.md) with pair price 0.232, and the singleton projections. For the first of these, the script first replays the direct triple bound $4/25$. For the second it reuses the integer primitives of `two_price.py`, with the new pair price above the earlier list. The isolated pair is covered by the same direct bound as before. The top two rows require the four-mark star bounds below.

## Other channels

Here each row conditions only on the spectator's number of marks. The excess of the active region appears in the left column. The rows above and below the dividing point are combined by transposition as before.

| Excess | Spectator marks | Active $P_1$ | $P_2$ | $P_3$ | $P_4$ |
|---|---:|---:|---:|---:|---:|
| 0 | 1 | 118701 | 123070 | −914967 | −157178 |
| 0 | 2 | 171034 | 23089 | −264474 | |
| 0 | 3 | 212777 | 44056 | | |
| 0 | 4 | 499800 | | | |
| 2 | 1 | 342202 | 289668 | 247723 | −39500 |
| 2 | 2 | 337632 | 437411 | 416244 | |
| 2 | 3 | 1375468 | 724773 | | |
| 2 | 4 | 617478 | | | |

The smallest admissible sum is 460299. In all remaining channels the larger excess belongs to $\{3,4,5,6\}$ since its partner has at most four marks and hence excess at least $-4$. The star bounds for the larger side alone are $(549800,549112,548428,549030)$, with the other side bounded below by zero.

## Local prices through four marks

[`frag5.py`](frag5.py) extends the [three-mark star construction](../four/fragment.md). A star acts on one ring and six incident bridges. It annihilates the unmarked actor, so a contributing word must keep that center marked. Freeze all degrees of freedom outside the star. Erase the incident bridges to count the $k$ persistent marked spectators and let $f$ be the directions to the persistent neighbors. Given the local particle count $n$, restoring bridge mask $b$ adds exactly $|b\setminus f|$ spectators. The possibilities for an active budget $t$ are

$$
 k+|b\setminus f|<t,\qquad 0\le n-|b|\le6 .
$$

All nonpersistent spectators have the alternating reference ring. Their absence or presence as marks changes no other quantum number. For empty $b$ omit the actor's unmarked reference. A slot is $(n,k,f,b,p)$ up to simultaneous dihedral symmetry of $f,b$, with $p=0$ on the reference line and $1$ elsewhere. For each $(n,k,f)$ the verifier constructs the full doubled star form $S$ in the orthogonal integer basis of [`rings.py`](../rings.py). For its column squared norms $d$ and proposed slot prices $x$, [the integer Gram residual check](../continuum.py) proves

$$
 10^6 S-2\operatorname{diag}(d x)\succ0.
$$

Each of the two four-mark one-excess rows needs 82 such tests and 2,242 distinct physical price sums. The integer proposals are in `oneV.txt` and `oneU.txt`. The other rows use `neutral0.txt` through `neutral7.txt` in table order and `rare0.txt` for the remaining charges. The prices were obtained by linear programming with numerical eigenvector cuts. Replaying only the integer certificates suffices.

To see completeness, grow every connected support recursively by adjoining one neighbor. A spanning tree allows such an ordering. Normalize by translation and dihedral symmetry. For disconnected supports take all partitions of the size and all choices of connected parts, placing parts far apart. Individual slot labels see only incident directions and the total count of persistent spectators. Thus neither the distance nor the relative orientation of disconnected parts affects their price sums. Enumerating all internal bridge subsets, ring particle counts and allowed reference flags produces every contributing diagonal sum. All estimates transfer to common-momentum fibers by the translation-window argument.

## An upper bound with centroid phases

[`sep5.py`](sep5.py) uses the [four-mark trial space](../four/sepupper.md) of 49,149 words in each region. It enlarges the allowed pairs of grades to $i+j\le5$, in particular adding $(2,3)$ and $(3,2)$. A trial can omit grade four. The numerical eigensolver only proposes coefficients for the integer checks.

For a support $S$ write $c(S)$ for its centroid in the chosen representative. Use momentum $(\pi,\pi)+k/2$ for each copy and multiply its coefficients by $\exp(i k\cdot c(S)/2)$. Their common momentum is $k$ modulo reciprocal periods. Take expanding windows of relative translations as in the four-mark trial. A coupling from a larger support $S$ to an actual subset $T+t$ with representative $T$ retains the sign $(-1)^{t_x+t_y}$. The remaining phase has argument $k\cdot v/12$, with

$$
 v=6\big(t+c(T)-c(S)\big)\in\mathbb Z^2,
$$

since the support sizes are one, two and three. The code constructs these integers from the actual subset before reanchoring. Choose the transpose for the reverse transition. Only the real part contributes to the quotient on the real trial coefficients with these phases extracted.

Let $d>0$ be the squared norm of the joint trial and $a_v$ the signed contributions to its **doubled** numerator, computed by the same integer contractions as in the four-mark trial. Set $N=\sum_v a_v$ and $B=\sum_v\max(0,-a_v)vv^T$. From $1-x^2/2\le\cos x\le1$ the quotient is at most

$$
 N/(2d)+k^T B k/(576d).
$$

A lattice rotation allows the trial to be applied in coordinates with $k_x k_y\le0$. Indeed the three choices $(x,y),(y,y-x),(y-x,-x)$ preserve $q$ and at least one has nonpositive coordinate product. They are related by the dual lattice rotations. Rotating both copies back returns a trial at the requested momentum, as the Hamiltonian and the mark cutoff respect the rotation. The integer checks are

$$
 100000N<68266d,\qquad
 100000\max(B_{xx},B_{yy},-2B_{xy})<3082\cdot576d.
$$

These give the stated upper bound. The same row-sum and column-norm checks as [before](../four/sepupper.md) protect the 64-bit products. Final contractions use Python integers.

## Replay

From this directory, with GNU C++17, Bash, 64-bit Python 3.10 or later, NumPy and SciPy, run

```sh
bash verify_exterior.sh
```

Keep assertions enabled. A sample [replay log](exterior.log) includes the triple response residuals. This is a computer-assisted argument outside Lean.
