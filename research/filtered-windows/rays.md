# A collar test that excludes every local zero mode

Use the [local window notation](README.md). We construct a number-preserving input filter at positive excess whose response on **all** zero modes of a surrounding finite patch is exactly zero. The filter loses little weight on the alternating reference collar. It does not estimate the smallest positive eigenvalue of that patch.

Fix positive integers $t,N$ and collar width $h=N(t+3)$ such that
$$
 (17/16)^N>12(b+2h).
$$
At each of the $N$ radii $j=3+n(t+3)$, $0\le n<N$, take the outermost cells of $B_j$, those in $B_j\setminus B_{j-1}$. For each such cell $y$ choose an outward coordinate normal $v$, preferring the first axis at a corner. Test the ray of cells
$$
 y,\ y+v,\ \dots,\ y+tv.
$$
Each step increases the radius by one. The rays are pairwise disjoint. For one radius, projection by coordinate clamping back to $B_j$ identifies the start, and distinct tested radii use disjoint depth intervals.

On one particle per collar ring, call its type the other endpoint color of the occupied edge. Require **both** types on each ray. Let $G$ denote this diagonal event in physical occupations. With $M$ the number of rays put
$$
 M=4N[b+5+(N-1)(t+3)],\qquad
 p_0=\|G\Omega\|^2=(1-2^{-t})^M,\qquad \phi=G\Omega/\sqrt{p_0}.
$$
Indeed there are $4(b+2j-1)$ starts at radius $j$, and the reference ring choices are independent with the two types equiprobable. The map $U$ of the [local comparison](README.md#local-comparison) obeys
$$
 \|U-F\|^2=2-2\sqrt{p_0}\le 2M\,2^{-t}.
$$
For $1\le b\le1000$, $t=48$ and $N=206$ give $h=10506$ and $1-p_0<4\cdot10^{-8}$. For growing $b$ one can take $N,t$ proportional to $\log(2+b)$ with sufficiently large coefficients. The collar width then grows as the square of that logarithm. It is still large in the displayed example.

## Why the measured event is impossible at zero energy

Take a finite triangulated fine lattice rectangle containing all cells of $B_h$ and their honeycomb neighborhoods out to distance eight, with all rim spins included. The cells are the six triangles incident to a color-zero center. Each fine triangle belongs to exactly one cell. Dual neighbors lie in the same cell or in adjacent coarse cells. In particular a dual step changes the coarse maximum norm by at most one. Write $H_{\rm patch}$ for the sum of the face costs in this rectangle.

We use the [exact disjoint cut argument](https://github.com/DiscreteAlias/kagome-plateau/blob/134660152fe7447650a9f17acf45048b853a271c/paper/kagome-bulk-guide.tex) on the rectangle. A physical occupation word with nonzero coefficient in a patch kernel vector admits vertex-disjoint honeycomb paths to the rim or simple cycles, one through each occupied edge. Each uses exactly one occupied edge. One way to see the input is to polarize the [disjoint cut expansion](../disk-gap/README.md#4-from-nearly-cancelling-spin-amplitudes-to-the-local-gap) at zero error. A nonzero term matches the occupied edges bijectively to cuts. Each cut visits zero or two sides per triangle. Distinct cuts thus use disjoint triangles. Keep only the component through the assigned edge. This argument also applies to a slice of a larger state at fixed exterior occupations and fixed patch count.

Suppose the core has at least $b^2+1$ particles, the collar has one per ring with all touching bridges empty, and every ray has both types. Use the routes of these core and collar particles. Assign six units per particle.

* On a six-cycle send one to each of its six faces. This cycle surrounds a single fine center.
* Otherwise send $3/4$ to each of eight successive faces, four on each side of the occupied edge. A simple honeycomb cycle has even length at least six and a six-cycle must be elementary by its turns. The rim margin gives enough room on paths.

No face receives more than one. A face receiving less is called a hole, of deficit at least $1/4$. A full face is covered by an elementary hexagon. Two adjacent full faces have covering centers of the same color. A center on their shared side would cover both, and otherwise the opposite corners have the same color.

Let $H_j$ denote the **sum of deficits** on the faces in $B_j$, a nonnegative increasing scalar unrelated to the Hamiltonian notation. Core particles send from two adjacent faces in $B_0$ and collar particles send from the two faces in their own cell. Every destination lies within three dual steps of one of these faces. For $j\ge3$ at least $6+H_j$ units sent from inside $B_j$ leave $B_j$. Indeed the inside sends at least $6(|B_j|+1)$ units, and the total received from every sender is $6|B_j|-H_j$. No core sender can leave. All departing collar senders have depth between $j-2$ and $j$ inclusive.

## Charging the outward flow

At a tested radius, charge every departing sender to deficits in $B_{j+t}\setminus B_{j-3}$.

* On a nonelementary route the two faces incident to the occupied edge remain in the sender's own cell. They each have deficit $1/4$ and together receive $1.5$ units. At most $4.5$ units leave, costing at most nine times the two deficits.
* On an elementary route around the sender's own zero center nothing leaves. Any other elementary route is centered at a neighbor of that zero center. All its faces belong to the three zero-color neighbors of this shifted center, which are pairwise adjacent. Thus an elementary departure requires depth exactly $j$. At least two faces remain in the sender's cell, so at most four units leave. At least one hole lies on its tested ray. Otherwise all faces in every cell of the ray are full, form a connected set and have the same covering color. The occupied edge of each of these cells lies on its assigned route by disjointness. Its two faces are therefore covered by the same nonzero color as at the start. This contradicts the two types on the ray. Charge at most sixteen times the deficit of one such hole.

At a fixed $j$ the elementary charges are disjoint by the disjoint rays. They also avoid all charged nonelementary cells. Indeed the only ray cell of depth at most $j$ is its elementary start, which has just one occupied ring edge. The nonelementary charges use distinct cells by the same single-occupation condition. Therefore
$$
 6+H_j\le16(H_{j+t}-H_{j-3}),
 \qquad
 6+H_{j+t}\ge(17/16)(6+H_{j-3}).
$$
Iterating yields $6+H_h\ge6(17/16)^N$. On the other hand only the outer three layers can send outside $B_h$. Hence
$$
 6+H_h\le6\big[(b+2h)^2-(b+2h-6)^2\big]<72(b+2h).
$$
This contradicts the chosen $N$.

Thus no such occupation word occurs in a patch kernel vector. Every nonzero input coefficient of $U$ has the forbidden occupations. It follows that $U$ kills the kernel of $H_{\rm patch}$. Equation (1) in [the local comparison](README.md#local-comparison) may use $H_{\rm patch}$ in place of $H_0$, so the corresponding $K(U)$ also annihilates this kernel. The obstruction at zero energy is removed directly. The behavior on small **positive** patch energies and the sign test on the assembled lattice still require estimates.

The geometric and rational checks use `python3 -B research/filtered-windows/check.py` from the project root.
