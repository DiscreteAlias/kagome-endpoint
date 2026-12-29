# Two marks give a bound state at every total momentum

Fix excess two at the Heisenberg point. Use the orthogonal ring and bridge words of the expanded one-excess calculation. Impose **at most two marked centers in total**, including both ends of every occupied bridge, on both the interacting and the separated problems. A mark records a departure from the reference ring or an incident occupied bridge. The excess counts the number of particles relative to one per ring.

For every total momentum the bottom of the essential spectrum of this compression is

$$
 C_2=3-\sqrt5 \simeq 0.7639320225.
$$

Below that threshold there is exactly one energy $e$, of multiplicity three. It is independent of momentum and satisfies

$$
 0.73047185 < e < 0.73047186.
$$

A compact eigenvector can be placed on each individual neighboring pair of centers before taking translation fibers. The gap $C_2-e$ exceeds $0.03346016$. These results apply only to the two-mark compression. The cutoff blocks a distant excitation from opening an additional bridge, but permits a nearby pair to use its shared bridge. That asymmetry matters for interpreting the binding.

## The separated spectrum

Write $H_n$ for the cost of an isolated ring with $n$ particles, with all incident bridges compressed to the empty state. On a ring occupation set $r$, its diagonal is

$$
 n+\#\{\text{occupied nearest-neighbor pairs in }r\},
$$

and a hop along a ring edge has matrix element $1/2$. This follows by summing the six triangles. A triangle containing $j$ particles contributes $j^2$ on the diagonal of $2H$ and unit exchanges of unlike sites. Each local term vanishes on the alternating reference with its facing bridge empty. This holds by cancellation of the two amplitudes on the facing edge of the ring. Consequently an unmarked center cannot act, and an acting center cannot become unmarked by a nonzero matrix element. One exchange may change the status of the opposite endpoint of its bridge.

With two nonadjacent marks no bridge can be used. Neither mark can leave the support and the entire block is the sum of two isolated rings with four particles between them. The one-particle line of the alternating reference must be removed at an isolated mark. For each such support all the remaining states are allowed.

The lowest eigenvalue of $H_2$ is $\lambda=(3-\sqrt5)/2$. The vector with coefficients $1,-(3+\sqrt5)/2,1+\sqrt5$ at cyclic distances one, two and three solves the eigenvalue equation directly. Multiplication by $(-1)^{i+j}$ on sites $\{i,j\}$, followed by a global sign, makes this vector positive and every hop negative. The two-particle hopping graph is connected, so this is the simple ground energy. The $(2,2)$ partition gives $2\lambda$. The $(0,4)$ partition costs at least four by taking holes, which gives $H_4$ unitarily equivalent to $4I+H_2$. The $(1,3)$ partition costs more than $2\lambda$ by positivity of $H_1$ and the $H_3$ estimate below. One can also use $H_1\ge I/2$ off the reference by the six cycle modes and $H_3\ge3\lambda I/2$ by summing $H_2$ over the three choices of a pair of particles. In this last sum each one-body term occurs twice and each positive interaction term once. This argument uses symmetric three-particle functions extended by zero on collisions.

There are infinitely many nonadjacent displacements modulo translations and exchange of the two sites. Each gives a reducing finite block in every momentum fiber, with the same minimum. The remaining supports are one singleton and the three undirected neighboring edges modulo translation. They give a finite-dimensional block. This proves the claimed essential threshold, including all ways of splitting the excess. The normalizations used for the translation fibers amount to summing over common translations with the momentum character, with one representative per orbit. Every orbit is free because the marked set is finite and nonempty.

## A small explicit witness

One can see the strict lowering without a computer. Use coordinates in which each endpoint of an adjacent pair faces its partner on ring sites 0 and 1. Let $u$ be the two-particle vector with values $(2,-5,6)$ at cyclic distances $(1,2,3)$. Let $a_i$ be the hard-core annihilation at ring site $i$ and $n_i$ its occupation projection. Set $v=(a_0+a_1)u=(2,2,-3,1,1,-3)$. On the shared bridge use the unnormalized vector

$$
 4u\otimes u\otimes|0\rangle
 -(v\otimes u + u\otimes v)\otimes|1\rangle .
$$

Keep all other centers and bridges in their reference states. We have
$\|u\|^2=282$, $\|v\|^2=28$, $\langle u,H_2u\rangle=108$,
$\langle u,(n_0+n_1)u\rangle=188$ and
$\langle v,(H_1+n_0+n_1)v\rangle=23$.
Occupying the bridge adds one plus the two facing occupation sums. The bridge opening at either endpoint is $(a_0+a_1)/2$. The resulting quotient is

$$
 \frac{16\cdot60912+2\cdot22670-8\cdot28\cdot282}
      {16\cdot282^2+2\cdot28\cdot282}
 =\frac{239191}{322044}<0.743<C_2 .
$$

Distinct two-mark supports have zero direct matrix element, so the same test applies separately on each orientation at every momentum. The next argument resolves the complete lower spectrum even with all one-mark amplitudes free.

## The contact block and its return to one mark

A singleton carries a three-particle ring with space of dimension 20. A pair with empty bridge has four particles across the two rings, excluding the reference line at either endpoint. This gives 455 coordinates. With the bridge occupied there are three particles on the rings, with no exclusion, giving 220 further coordinates. Denote the direct pair compression on these 675 coordinates by $Q$. Define $P$ as the orthogonal projection onto the occupied-bridge words with a reference ring at one endpoint. The two endpoint subspaces in $P$ are orthogonal, since two reference rings and the occupied bridge would contain only three particles.

For a singleton opening in direction $d$ the map into the pair is the isometric inclusion of the opposite normalized reference and the occupied bridge, composed with

$$
 L_d=(a_d+a_{d+1})/2
$$

on the acting ring, with indices modulo six. This describes every off-diagonal coupling between different marked sets at this cutoff. No edge-to-edge transition changes the support directly. In a momentum fiber the endpoint inclusions can acquire phases, which do not change their norms. Apply
$2\operatorname{Re}\langle x,y\rangle\ge-(5/4)\|x\|^2-(4/5)\|y\|^2$
to each incidence with $x$ the included output and $y$ the projection onto that endpoint's return space. This gives a simultaneous lower bound by the direct sum of the singleton form $S$ and one copy of the pair form $A$ for each orientation,

$$
 S=H_3-\tfrac54\sum_{d=0}^{5} L_d^* L_d,\qquad
 A=Q-\tfrac45 P .
$$

Let $b$ denote the empty-bridge coordinate with both rings occupying sites $\{2,5\}$. The integer tests below prove

$$
 S>0.77 I,\qquad A|_{b^\perp}>0.77 I,\qquad
 0.73047185 I < A,\qquad \lambda_{\min}(A)<0.73047186 .
$$

Here restriction is compression. Thus $A$ has exactly one eigenvalue below $0.77$, and its eigenvector has nonzero overlap with $b$. Reflecting either ring by $j\mapsto1-j\bmod 6$ separately fixes the facing edge as a set and preserves $A$ and $b$. This uses only the shared bridge inside the compression, the uniform empty environment on the other sides and invariance of the alternating line. The eigenvector is even under both reflections by simplicity and its overlap with $b$. Each reference line is odd under its own reflection. Consequently $P$ annihilates this eigenvector. Its original pair energy is unchanged and its coupling to both singletons vanishes exactly.

The three copies are therefore eigenstates of the full compression, for any momentum. On their orthogonal complement inside the contact block the direct-sum lower bound is strictly above $0.77$. The nonadjacent supports start at $C_2<0.77$. This proves the exact multiplicity, localization and momentum independence.

## Reproducing the finite inequalities

Run from the directory containing `two.cpp` with GNU C++17 supporting signed 128-bit integers.

```sh
g++ -std=c++17 -O3 -D_GLIBCXX_ASSERTIONS -ftrapv -Wall -Wextra two.cpp -o two
./two
```

The checker constructs both local operators in an orthogonal integer basis, storing 80 times the energy forms and the diagonal squared norms. It sums the triangle matrices on the two rings and their shared bridge. For $S$ it subtracts $25$ times the sum of the squared unhalved lowering maps. For $A$ it subtracts $64$ times the norm on the indicated projection. Reference norms are kept explicitly. At shift $r/10^8$ the initial symmetric integer matrix is $10^{16}$ times the shifted form. No numerical eigenvectors or saved factors are needed.

At a strictly positive pivot, divide the products in the Schur step with integer truncation toward zero. The error per entry is strictly less than one. If $m$ coordinates remain, subtract $mI$ for a lower test or add $mI$ for an upper test. The resulting matrix respectively lies below or above the exact Schur complement by the absolute row-sum bound on the rounding error. Positive pivots to the end in the lower test certify strict positivity by backward induction. A negative last pivot after the upper steps gives a negative direction by the same lifting. Every stored entry is checked to have magnitude below $2^{62}$, so the products and divisions with positive pivots fit signed 128-bit arithmetic.
