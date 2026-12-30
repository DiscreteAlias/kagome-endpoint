# Spatial retention from short paths

Work at the Heisenberg point with unit exchange. Let $E$ denote saturation cost, $r$ excess and $W$ the [bulk width](../critical-field/pressure.md). These estimates require **no disk spectral gap as input**. They still use planar cut algebra on a large square. The constants remain far from competitive. These are analytic arguments outside Lean.

Put $D=2^{2^{913000}}$. Then
$$
 W\ge 6/D,\qquad
 0\le A_{s-3}(1)-e_1\le5(D/s)^2\quad(s\ge120D).                 \tag{1}
$$
Here $A_b(1)$ is the fixed-square minimum at side $b$ with any number of marks. An intermediate inequality valid at any tested scale uses just one local event. It asks for a packing of six or eight faces at a time, without testing membership in a local ground space.

Use compatible square tori of side $m>100R$ divisible by three, with
$$
 \tau=32,\qquad B=2^{16},\qquad R=64B=2^{22}.
$$
Measure physical occupations. Label the triangular-lattice vertices by three colors, identifying physical spins with edges. Use the [anchor convention](https://github.com/DiscreteAlias/kagome-plateau/blob/134660152fe7447650a9f17acf45048b853a271c/paper/kagome-bulk-guide.tex) of the bulk proof. Each edge is anchored at its up face. Write $B_j(x)$ for a fine graph ball and $V(j)=1+3j(j+1)$ for its plane volume. The steps are $\pm(1,0),\pm(0,1),\pm(1,-1)$. A face and its anchor differ by at most two steps at each corner. Adjacent faces have anchors at most one step apart.

For each $x$ make the following request for **every** occupied edge anchored in $B_{R+64}(x)$. Choose either

* all six faces around one endpoint of the edge, or
* eight distinct consecutive faces on a simple dual path, with the two faces sharing the edge in positions four and five.

The requested sets must be pairwise disjoint. Let $J_x$ indicate that this is impossible, $J=\sum_x J_x$ and $j=\langle J\rangle$. Choices for different $x$ need not agree.

## Keeping the local event visible

A color passes at $y$ when every occupied edge of the up face there touches that color and, if $y$ has that color, exactly one occupied edge touches $y$. Let $b_\alpha(y)$ be distance to the nearest failure of color $\alpha$, infinite if none. Set $b(y)=\max_\alpha b_\alpha(y)$, choosing a maximizing color by fixed order.

* $F$ counts $b\le\tau$.
* $Z$ adds two counts. Count a switch at $y$ if $b(y)>\tau$ and a neighbor with $b>\tau$ has a different winner. Count an ambiguity if $b(y)\le3R$ and two colors pass throughout $B_\tau(y)$.

Write $f=\langle F\rangle$, $z=\langle Z\rangle$. We prove
$$
 z\le2^{-60}(f+z)+2^{17}E,\qquad
 6r+2^{-19} f\le 2^{15}z+512 j.                              \tag{2}
$$
The first inequality uses [localized triangle estimates](ambiguity.md). The second uses exponentially weighted transport below. Hence
$$
 \boxed{\quad 6r+2^{-20} f\ \le\ 2^{33} E+512 j .\quad}        \tag{3}
$$
For example a cap $f+z\le C$ along a sequence approaching $e_1$ gives [the line test](../line-cuts/README.md#a-test-using-the-actual-projected-lines) with $M_*=4110\cdot0.1261+4.02C$. Indeed the line argument needs a common winner along clean edges, agreement with the exterior on complete clean lines up to vanishing probability, and a passing radius at least two. These hold with exceptional set contained in the union counted by $F+Z$. A nonexterior clean line still forces a specified half of the possible edges on every untouched reference ring centered there. Substitute in the two-axis line estimate. This intermediate comparison requires no estimate of a local inverse.

## Transport in one measured configuration

Use the global assignment of the bulk proof. Give an occupied edge to the endpoint of the winning color at its anchor if possible, otherwise choose either endpoint by fixed rule. Send one unit to each of its six incident faces. Let $d(y)$ be two minus the total load of the up and down faces anchored at $y$. Then $\sum_y d(y)=-6r$ and $|d(y)|\le 2+6V(3)<256$, since at most three flips per up anchor contribute, from distance at most three. If $B_4(y)$ misses failures and switches then the winner is constant and passes there. Each face at $y$ has exactly one corner of that color, which receives exactly one flip. Thus $d(y)=0$.

For a fixed center $x$ put $w(y)=\exp(-\operatorname{dist}(x,y)/B)$ and $M_a=\sum_{y\in B_a(x)} w(y)$, $M=M_R$. Let $F_x^0$ be the weighted count of failures inside $B_{R-50}(x)$ and $Z_x$ the weighted count of switches and ambiguities in $B_{R+4}(x)$. Put $a_x=1$ if a failure occurs in $B_{R+4}(x)$, zero otherwise. We claim
$$
 \sum_{y\in B_R(x)} w(y)d(y)\ \ge\
 2^{-18} F_x^0-2^{14} Z_x-512M J_x-6V(R+8)e^{-63}a_x.          \tag{4}
$$
If $J_x=1$ use the absolute deficit bound. If $a_x=0$, only sites within four steps of a switch contribute. Each switch costs at most $256 V(4)e^{4/B}<2^{14}$.

Assume $J_x=0$, $a_x=1$. Fix a packing. Use unit loads on each six-face set and $3/4$ per face on each eight-face path. Loads are at most one. A face receiving less than one is a hole with deficit at least $1/4$. Let $H_x$ sum $w$ on hole anchors in $B_R(x)$ counting both orientations. The weighted deficit for the packing is at least $H_x/4$.

Adjacent full faces have covering centers of the same color. A center on the shared edge covers both, and the two opposite corners have equal color. If $y\in B_{R-50}(x)$ and $B_{\tau+10}(y)$ has no hole anchor, a single color passes throughout $B_\tau(y)$. Indeed connect neighboring up faces through a down face and include all faces incident to the tested vertices. The ten extra steps suffice for these connections and the occupied edges there. Each occupied edge uses its own two faces in the packing, so fullness forces an elementary set at its assigned endpoint. Each tested vertex of the common color has one such assignment and a second incident occupied edge would need a conflicting set. All required anchors are included in the request. Consequently
$$
 F_x^0\le e^{42/B}V(42)H_x .
$$

## The cost of changing the assignment

Compare deliveries sender by sender. Only occupied anchors within $R+8$ can matter. There is at most one occupied edge per up face in this range because it must use that face. Senders outside $B_{R-50}(x)$ cost at most $6V(R+8)e^{-63}$ in total, even with a sharp cutoff. Indeed both weighted totals per sender lie between zero and six times the largest possible weight, and all affected anchors are beyond $R-58$.

For senders inside $B_{R-50}(x)$ there is no truncation across any delivery. For a sender at $y$ use these bounds.

1. For an eight-face path all receiving anchors lie within eight steps. The absolute cost is at most $6(e^{8/B}-e^{-8/B})w(y)\le102w(y)/B$. Its own up face is a hole and is charged only once in this step.
2. For a six-face set with a changed assignment the sets of receiving faces are translates by one graph step. The cost is at most $6e^{3/B}(e^{1/B}-1)w(y)\le6.1 w(y)/B$. When there is a hole anchor within 42 steps, charge one such hole. At most $V(45)/3$ of these senders can charge one hole since their elementary sets each contain three disjoint up faces within 45 of the hole.
3. Otherwise, by the fullness argument, the packing uses a color passing throughout $B_\tau(y)$. So does the global winner. If the assignments differ these colors differ, and $b(y)\le\tau+2R+4<3R$ by $a_x=1$. Thus $y$ is counted in the ambiguity part of $Z_x$.

The total charge to holes is at most
$$
 \frac{102+6.1 e^{42/B}V(45)/3}{B} H_x
 <(1/4-1/32) H_x .
$$
The remaining $H_x/32$ covers $2^{-18}F_x^0$, proving (4).

Sum over $x$. Use $M\ge V(B)/e>B^2$, $M_{R-50}\ge0.99M$, $M_{R+4}\le2M$, $\sum_x a_x\le V(R+4)F$ and
$$
 6V(R+8)e^{-63}V(R+4)/M<2^{-20}.
$$
Divide by $M$ and take the expectation to obtain the second inequality of (2).

[The constructive estimate](residual.md) applies the triangle equations only to words failing the short packing. It gives (1) with an explicit conservative constant. Improving (3) needs control of these failures on low-energy states.

Run `python3 -B research/short-paths/check.py` from the repository root to check the common constants.
