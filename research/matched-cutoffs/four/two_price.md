# Two one-excess regions at four total marks

This calculation reduces a lower bound on the separated $(1,1)$ channel to two inequalities on the **single** excess-one system through three marks. It verifies all required one- and two-mark estimates. The three-mark tests in [the Schur complement calculation](contact_star.md) complete the comparison at $E=.428$.

Use the orthonormal ring and bridge words of the expanded packet. Write $K_j$ for the excess-one Hamiltonian compressed to one through $j$ marked centers. On the one-mark part each word is a two-particle ring. Let $V$ project onto the span of the three vectors summing all masks of a fixed cyclic separation. Write $U$ for its complement inside that part. These projections act at each possible location. Let $P_m$ project onto exactly $m$ marked centers, so $V+U=P_1$.

## Verified prices

Uniformly over all momenta,

$$
 K_1\ \succeq\ a V+b U,\qquad (a,b)=(0.381966,1.219),
$$

$$
 K_2\ \succeq\ x V+y U+(E/2)P_2 .
$$

Each row supplies one joint bound. The last two columns are the resulting charges needed on two marks in the two larger tests.

| $E$ | $x$ | $y$ | $E-x$ | $E-y$ |
|---|---|---|---|---|
| 0.405 | 0.272796 | 0.314911 | 0.132204 | 0.090089 |
| 0.410 | 0.272551 | 0.312273 | 0.137449 | 0.097727 |
| 0.415 | 0.272305 | 0.309618 | 0.142695 | 0.105382 |
| 0.420 | 0.272058 | 0.306948 | 0.147942 | 0.113052 |
| 0.425 | 0.271809 | 0.304261 | 0.153191 | 0.120739 |
| 0.430 | 0.271559 | 0.301558 | 0.158441 | 0.128442 |

In the translation-invariant basis on all one-mark positions, the same lower bounds apply before Fourier transform. In particular, their validity does not require a symmetry restriction on the state.

## How to use the result

Fix one row. Suppose the following two form inequalities hold for one real number $\delta$, with $c=E/2$,

$$
\begin{aligned}
 K_3 &\succeq cV+(c-\delta)U+(E-x)P_2+(E-a)P_3,\\
 K_3 &\succeq (c+\delta)V+cU+(E-y)P_2+(E-b)P_3 .
\end{aligned}
$$

Take two distinguishable copies of the one-excess system and restrict their tensor product to total mark count at most four. To bound the first Hamiltonian, split the spectator copy into the four orthogonal parts $V,U,P_2,P_3$. This is exact since the spectator is unchanged by the first Hamiltonian, and its four projections commute with the total-mark restriction. When the spectator belongs to $V$ or $U$, use respectively the first or second $K_3$ inequality. For spectators at two or three marks use the verified $K_2$ or $K_1$ inequality. The resulting diagonal charge for the active region is the entry in the table with row given by the spectator.

| Spectator / active | $V$ | $U$ | $P_2$ | $P_3$ |
|---|---|---|---|---|
| $V$ | $c$ | $c-\delta$ | $E-x$ | $E-a$ |
| $U$ | $c+\delta$ | $c$ | $E-y$ | $E-b$ |
| $P_2$ | $x$ | $y$ | $c$ | excluded |
| $P_3$ | $a$ | $b$ | excluded | excluded |

Adding the transpose for the second Hamiltonian gives exactly $E$ on every allowed sector. This works for entangled two-region states. If the hypotheses hold uniformly in momentum, the lower bound applies also at each fixed total momentum by summing over the two momentum arguments with that sum. A symmetric restriction cannot reduce the lower bound. Other charge splittings must be checked separately.

## Verification of the small inequalities

Run `OPENBLAS_NUM_THREADS=1 python3 -B two_price.py DIRECTORY`, with `DIRECTORY` containing the three-mark threshold files `rings.py` and `continuum.py`. It can be omitted if those files are on the Python path. The code uses NumPy, SciPy and Python integers. Keep assertions enabled.

Use the doubled energy matrices $A_2,B_3$, diagonal dimer norm $d$ and opening matrices $E_0,E_1$ of the three-mark calculation. The singleton norm is the identity. A nonadjacent two-mark word has three particles split as $(0,3)$ or $(1,2)$ up to order. In both cases one ring has isolated energy greater than $1/4$ by the tests on occupations three and one. Each remaining ring has nonnegative energy. No transition leaves such a support inside this two-mark compression.

For one dimer and its two endpoint inputs, the code proposes charges $p_0,p_1$ in doubled-energy form units. It verifies

$$
 \begin{pmatrix}
 B_3-E d&E_0&E_1\\
 E_0^T&6p_0&0\\
 E_1^T&0&6p_1
 \end{pmatrix}\succ0.
$$

Scaling the endpoints by $1/\sqrt6$ gives the physical openings. Each singleton pays three rotated copies of each of the two charges, one for each edge orientation and endpoint role. The rotation maps the reference line to itself up to a sign, which is absorbed in the input as are the translation phases. Subtracting the six charges from $A_2$ leaves at least $2(xV+yU)$. The checker also verifies $A_2\succeq 2(aV+bU)$ directly.

For reproducibility, the charge denominators are $10^8$. The order-286 integer matrix obtained by clearing this denominator is multiplied by $2^{32}$. Each positive pivot eliminates a row and column by a Schur step. The quotient of the outer product by the pivot is rounded down entrywise using Python integers. The resulting error has magnitude less than one per entry. Subtracting the new order times the identity gives a lower bound by the absolute row-sum criterion. The final strictly positive entry implies positivity of the initial matrix by backward induction. The singleton tests use exact fraction-free elimination. The local matrices and rotated price sums before these operations use signed 64-bit arithmetic. The inputs are small integer ring columns, the price entries are checked below $10^{10}$ in magnitude, and the rotation arrays are permutation matrices times twelve. Thus the six terms and their sums fit the representation. Floating-point solvers merely supply candidate prices.
