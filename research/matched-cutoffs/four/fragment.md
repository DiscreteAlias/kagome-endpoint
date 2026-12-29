# Other charge splits at four total marks

For any two separated nonempty regions of total excess two with **at most four marks altogether**, all splits except $(1,1)$ have energy at least $0.500575$. This includes extra internal fragments and arbitrary superpositions in the two regions. The estimate holds for all momenta.

Run `python3 -B fragment.py` with `rings.py` and `continuum.py` on the Python import path. The three supplied text files are integer proposals. Their validity is checked by the program.

## Component inequalities

Let $H_q$ be the Hamiltonian of a single nonempty region of excess $q$, compressed to one through three marks, with no constraint on their separation. Write $P_j$ for its projection to exactly $j$ marks. The certified operator inequalities are

$$
 H_q\ \succeq\ 10^{-6}\sum_{j=1}^3 c_{qj} P_j .
$$

| $q$ | $c_{q1}$ | $c_{q2}$ | $c_{q3}$ |
|---|---:|---:|---:|
| 0 | 136807 | 46378 | −143069 |
| 2 | 643644 | 454197 | 363768 |
| 3, 4, 5 | 971650 | 966650 | 961649 |

Each separated region has at most three marks, since the other region is nonempty. The excess of the smaller-charge region is at least $-3$. Apart from $(1,1)$, the splits are therefore $(0,2)$ or $(2-q,q)$ with $q=3,4,5$, up to ordering. In the latter cases the other region has nonnegative energy by positivity of the local triangles. In the former, add the two inequalities on the tensor factors. The minimum sum $c_{0j}+c_{2k}$ with $j,k\ge 1$ and $j+k\le 4$ is 500575. This argument allows entangled states and does not require the two mark counts to be fixed individually.

## Local proof

Write $H$ as the sum over centers of the six triangles at each acting ring. A star acts only on that ring and the six facing bridges. The local term kills the subspace where that ring is alternating and all its incident bridges are empty. Its action therefore keeps the acting center marked on both sides of a nonzero matrix element.

Erase the incident bridges at the actor. Remove any other center that becomes unmarked by this erasure. Let $k$ be the number of persistent spectators and $f$ the directions to the persistent neighbors. The number $n$ of particles on the acting ring and incident bridges is conserved within each star. Restoring an incident mask $b$ adds one alternating marked center in each direction of $b$ outside $f$. The allowed masks are exactly

$$
 k+|b\setminus f|\le 2,\qquad 0\le n-|b|\le 6.
$$

The previously removed centers contribute zero excess in their alternating states. All other spectators and bridges outside the star remain unchanged. A padded unmarked alternating ring at empty incident mask can be omitted. Thus a local matrix depends only on $(n,k,f)$ up to the dihedral action. Each price also depends on $b$ and the flag $p$ distinguishing the alternating line ($p=0$) from every other ring state ($p=1$). These prices are scalar on the indicated orthogonal subspaces.

`star` builds the matrix of $2H$ for this single star using squared occupations and unit exchanges. It uses the same orthogonal integer basis as the three-mark continuum checker. For column squared norms $D$ and proposed prices $x$ in millionths, the program verifies strict positivity of $10^6 H_{\rm star}^{(2)}-2\operatorname{diag}(Dx)$ by the integer Gram residual check in `continuum.py`. The indices for $x$ are the lexicographically ordered tuples $(n,k,f,b,p)$ after canonicalization of $(f,b)$ by a common dihedral symmetry. The prices were proposed by linear programming with numerical eigenvector cuts. Their generation is unnecessary for validating them.

On summing these inequalities, each physical word receives the sum of its prices over the marked centers. `enumeration` checks these sums on all supports. One center gives one type. Two centers are adjacent or separated. Three are a triangle, a path with angle $120^\circ$ or $180^\circ$, one edge and an isolate, or three isolates. Orientations and separations preserving this list do not affect the labels, since only the incident directions and the number of persistent spectators enter. The program enumerates every subset of occupied geometric edges, the ring counts and every permitted reference flag. It verifies the floors from 80, 178 and 839 distinct sums respectively and checks 27, 41 and 61 star matrices. This proves the operator bounds before the common translation limit, hence also on the separated fibers.
