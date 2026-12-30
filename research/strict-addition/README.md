# Strict increase of the cost of adding spin flips

Write $e_r$ for the plane infimum of the kagome saturation cost with $r$ extra particles relative to the alternating $7/9$ crystal. Include the crystal itself in $e_0=0$. At the Heisenberg point with unit exchange,

$$
 \boxed{\quad e_{r-1}<e_r\qquad(r=1,2,\ldots).\quad}
$$

In fact this holds at transverse exchange one for **every $\Delta>-1/4$**. The estimate concerns finite disturbances with no restriction on the number or positions of [marked centers](../matched-cutoffs/separation.md#model-and-operators). The bound below on the increment is explicit but very small and depends on $r$.

At the Heisenberg point this closes the [hole channel in the global breakup test](../critical-field/breakup.md#all-charge-splits-and-the-possible-hole-channel).

* At **every minimizing momentum**, the one-excess energy is an isolated eigenvalue of finite multiplicity in its momentum fiber. This holds whether or not the bulk width $W$ equals $e_1$.
* If $e_2<2e_1$, the two-excess minimum is likewise isolated at every minimizing momentum. A more highly charged excitation plus holes cannot realize that minimum.
* More generally a global minimum at positive charge $r$ is strictly below the global breakup threshold exactly when it beats every split into two strictly positive charges. In particular every strict record for the cost per excess gives an isolated level at that same charge.

We also obtain [exponential localization and a lower enclosure for the unrestricted one-excess energy](localization.md). These conclusions concern internal coordinates. Common translations remain free. Strict increase of $e_r$ leaves the behavior of $e_r/r$ open. In particular this does not prove the single-excess gap $e_1-W$ is positive.

This is an analytic research argument outside Lean. It uses the earlier [mark bound](../critical-field/square_root.md) and [breakup theorem](../critical-field/breakup.md).

## Why removal can give a strict gain

A hole arbitrarily far away costs zero. Conversely, summing over every possible single-particle removal from a finite sample saves energy, but the norm sum grows with the sample volume. We weight the removal at each cell by a function of the distance to the **nearest marked center of the input word**. The weight is one near every active term and zero far away. It has a logarithmic profile between those regions. Two-dimensional lattice capacity makes the total change of these weights across a transition arbitrarily small. A moment bound keeps the sum of the removal norms finite uniformly along a minimizing sequence.

## Setup and constants

On a physical site $a$ write $b_a$ for the hard-core annihilator and $n_a=b_a^*b_a$. For each triangle $f$ set $Q_f=\sum_{a\in f}b_a$. The Hamiltonian at saturation is
$$
 H_\Delta=\frac12\sum_f Q_f^*Q_f+\Delta V,\qquad
 V=\sum_f\sum_{\{a,b\}\subset f}n_a n_b .
$$
The inner sum uses unordered pairs of distinct sites. For $x>-1/2$ put
$$
 v_x=(1+2x)/3,\qquad m_x=\min(1,v_x),\qquad h_x=\max(1,v_x).
$$
As in the [triangle comparison](../critical-field/second_order.md), $m_x H_1\preceq H_x\preceq h_x H_1$ term by term. Use the orthonormal ring and bridge words. Write $S(w)$ for the support of a word $w$ and $M=|S|$ for the diagonal mark count.

In positive charge, [the plane bound](../critical-field/square_root.md) gives $\beta\sqrt M\preceq H_1\preceq27M$ for a known $\beta>0$. Choose
$$
 h=h_\Delta,\qquad T=H_\Delta/h,\qquad
 a=m_\Delta\beta/h,\qquad d=m_{2\Delta}\beta/h .
$$
Both $a,d$ are positive for the range claimed. In particular
$$
 a\sqrt M\preceq T\preceq27M,\qquad H_{2\Delta}/h\succeq d\sqrt M.
$$

Let $u$ be a normalized lowest vector of a finite principal matrix in charge $r$, with energy $\lambda$ for $T$. Take such matrices with $\lambda\to e_r/h$. We may assume $\lambda\le27r+1$ by trying $r$ distinct two-particle rings. With $Y=\langle u,Mu\rangle$ we have

$$
 Y\le B_r:=\left(\frac{27r+5}{a}\right)^2.
$$

Indeed any diagonal multiplier $f$ preserves the principal subspace, so
$$
 \langle fu,(T-\lambda)fu\rangle
 =-\frac12\sum_{w,w'}(f(w)-f(w'))^2\,
 \operatorname{Re}(\overline{u_w}T_{ww'}u_{w'}). \tag{1}
$$
Here $f$ is real. A triangle can change the mark count by at most one. By positivity the off-diagonal block from grade $l$ to $l+1$ has norm at most $27\sqrt{l(l+1)}$. Take $f=M^{1/4}$. The squared difference between successive weights is at most $1/(16l^{3/2})$ for $l\ge1$. Thus the right side is at most $(27/8)\sum_l\|u_l\|\|u_{l+1}\|\le27/8$ where $u_l$ is the grade $l$ component. The left side is at least $aY-\lambda\sqrt Y$. Now $Y\ge1$ gives the stated bound.

## The grouped commutator

Assign to a coarse cell $z$ its six ring sites and its three bridges in the positive lattice directions. These nine-site sets $I_z$ partition the physical spins. Write $N_z=\sum_{j\in I_z}n_j$, diagonal in the word basis. The six ring sites must be taken together here. Define
$$
 D_z=\sum_{j\in I_z} b_j^*[T,b_j].
$$
On finite word sums,
$$
 \sum_z D_z=-H_{2\Delta}/h. \tag{2}
$$
To check this, expand one triangle. A number term contributes its negative once. An ordered hopping term $b_i^*b_j$ with $i\ne j$ contributes its negative from removal at $i$ alone. A density product contributes its negative from each of its two sites. This accounts for the factor two on $\Delta$.

For the needed local version, each triangle piece of $D_z$ and its adjoint kills any word on which that triangle's acting center is unmarked. Indeed the grouped ring part is, up to the factor $-1/h$, the ring pair contribution to $Q_f^*Q_f/2$, the term $(b_i^*+b_j^*)b_c/2$ and diagonal density terms, where $c$ is the bridge and $i,j$ are the facing ring sites. The bridge part has $n_c/2$, the reverse hopping and diagonal density terms. Both $b_c$ and $b_i+b_j$ kill the reference with this bridge empty. The two ring sites belong to the same cell. Each acting center in $D_z$ is at distance at most one from $z$. This proves local finiteness of (2) and the cancellation on both sides used below.

## A two-dimensional cutoff for removal

Use the sup norm on coarse coordinates. For an integer $L\ge3$, put

$$
 F(x)=\left(1-\frac{\log\max(1,\|x\|_\infty)}{\log L}\right)_+,
 \qquad f_z(w)=\max_{i\in S(w)}F(z-i).
$$

If $i,j$ are neighbors, the distances to them differ by at most one. For minimum distance $s\ge1$ there are at most $16s$ choices of $z$ on the two square boundaries. The distance-zero case costs nothing. Therefore
$$
 \sum_z |F(z-i)-F(z-j)|^2
 \le\frac{16}{\log^2 L}\sum_{s=1}^{L-1}\frac1s
 \le\frac{32}{\log L}.
$$

A transition of $T$ adds or deletes at most one neighbor of a retained acting center $i$. Taking a maximum over the unchanged marks, including $i$, proves the same bound on the sum of $|f_z(w)-f_z(w')|^2$. On an entry where $f_z$ changes, $z$ is unmarked on both words. Indeed a common mark there forces both values to be one, and adding or losing a mark there also leaves the common actor within distance one. Thus **$N_z$ has value one on both words of every such entry**.

Use all the trial vectors $b_j f_z u$ with $j\in I_z$, of charge $r-1$. Only finitely many are nonzero. Their total shifted energy at fixed $z$ is
$$
 \sum_{j\in I_z}\langle b_j f_z u,(T-\lambda)b_j f_z u\rangle
 =\langle f_z u,D_z f_z u\rangle
  +\langle f_z u,N_z(T-\lambda) f_z u\rangle .
$$
The first term equals $\langle u,D_z u\rangle$ since $f_z=1$ on the active rows and columns. For the second, the principal eigenvalue equation against the diagonal multiplier $f_z^2 N_z$ leaves just $\langle f_z u,N_z[T,f_z]u\rangle$. On the commutator entries $N_z=1$, giving (1) with $f=f_z$. In particular no derivative of the particle number has been discarded.

The sum of absolute entries in row $w$ of $T$ is at most $306 M(w)$, since each of at most $6M(w)$ triangles has norm at most $9/2$ on at most 128 local coordinates. Use $2|xy|\le |x|^2+|y|^2$ in (1). On summing over $z$ the total shifted energy is at most
$$
 -\langle u,H_{2\Delta}u\rangle/h+\frac{4896Y}{\log L}
 \le -d+\frac{4896B_r}{\log L}.
$$
Choose any integer $L\ge\exp(10000B_r/d)$. The sum is at most $-d/2$, so the total squared norm is positive. It is at most $9(2L+1)^2B_r$, by a union bound on the squares around the marks and $N_z\le9$. Hence at least one removal has Rayleigh quotient for $T$ at most $\lambda-d/[18(2L+1)^2 B_r]$. All the vectors used are finite disturbances. Passing to the infimum gives

$$
 \boxed{\quad e_r-e_{r-1}\ \ge\ \delta_r:=\frac{h d}{18(2L+1)^2 B_r}>0.\quad} \tag{3}
$$

Here $B_r$ denotes only the moment bound, independently of the notation for breakup in the earlier note. For the Heisenberg model $a=d=\beta$.

## Consequences for breakup

Return to $\Delta=1$. A nonempty neutral region costs at least $\beta$ and a region with any negative charge has infimum zero. By (3), a split using a hole costs at least $e_{r+1}\ge e_r+\delta_{r+1}$. The [full essential spectrum formula](../critical-field/breakup.md#operators-and-the-escape-threshold) therefore gives in every common-translation fiber
$$
 \inf\sigma_{\rm ess}(H^{(r)}(k))
 \ \ge\ \min\left\{e_r+\beta,\ e_r+\delta_{r+1},\
             \min_{1\le i<r}(e_i+e_{r-i})\right\}.
$$
The last minimum is infinite when $r=1$. The global breakup infimum equals the analogous expression with $e_r+e_0^\circ$ and $e_{r+1}$ in the first two slots, where $e_0^\circ$ excludes the reference. This proves the claims above by attainment of a minimizing momentum and the variational characterization of the essential bottom. The conclusion concerns the minimum and an open region around it by continuity. A statement of isolation at every momentum would require a further estimate.

## Local checks

Run `python3 research/strict-addition/check.py` from the repository root. This checks the triangle commutator as a polynomial in the anisotropy, both cancellations, the arithmetic factors and sample square shells. The infinite-plane proof and localization estimates are analytic.
