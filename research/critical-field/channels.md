# Necessary local processes in a low-cost collective excitation

Consider any positive excess $m$ at the Heisenberg point. Here $H$ is the saturation cost and the trial may be an entangled mixed state with arbitrarily many changed rings. Take the comparison value

$$
u=0.126405>U_*
$$

from the [one-excess bound](../../README.md). We give restrictions on **every** trial with $\langle H\rangle\le u m$, including candidates for a strict improvement over the single-particle threshold. These restrictions do not decide whether such an improvement occurs.

The statements hold on compatible large tori, in finite boxes as defined in [the pressure argument](pressure.md), and for guarded finite disturbances of the plane crystal. Use any one of the three crystal colors on a torus. In the plane and in boxes use the reference color. The inequalities hold for each fixed color separately.

## Both ring transfer processes must contribute

At each center $i$ let $a_i$ count particles on the six ring sites and $b_i$ those on the six incident bridges. Count centers in each of three events by the diagonal operators

$$
P_j=\sum_i {\bf1}\{a_i=j,\ a_i+b_i\ge2\},\qquad j=0,1,2.
$$

Write $K_j$ for the part of $H$ exchanging a particle between the ring and a bridge, connecting $a_i=j$ and $a_i=j+1$ in either direction with $a_i+b_i\ge2$. Sum over all centers. Each exchange has matrix element $1/2$. In particular $K_0$ couples an empty ring with at least two occupied bridges to a singly occupied ring. The restriction on the star count omits emptying an isolated singly occupied ring.

Every trial under the comparison value satisfies

| Required occupation or coherent transfer | Lower bound per excess |
| --- | ---: |
| Empty ring with at least two occupied bridges, $\langle P_0\rangle/m$ | $>1/120$ |
| Singly occupied ring with at least one occupied bridge, $\langle P_1\rangle/m$ | $>3/20$ |
| Doubly occupied ring, $\langle P_2\rangle/m$ | $>1/16$ |
| Energy lowering through the empty-ring channel, $-\langle K_0\rangle/m$ | $\ge 0.058595$ |
| Energy lowering through the double-occupation channel, $-\langle K_1\rangle/m$ | $\ge 0.253595$ |

The two transfer bounds concern the signs and magnitudes of off-diagonal contributions to the cost. A trial forbidding the empty-ring event, allowing only nonintersecting occupied bridges, or removing coherence across the empty-ring channel costs at least $0.185$ per excess. A trial keeping at most one particle on each ring costs at least $0.38$ per excess. All these restrictions allow arbitrary correlations in the remaining degrees of freedom.

## Line and network trials with leakage

Fix a graph $G$ of preferred bridges, before examining any occupation configuration, and count occupied bridges outside it by $B_{\rm out}$. The following operator bounds have the form $H\ge\lambda R-\beta B_{\rm out}$ with $R$ the total excess.

| Allowed pattern of edges of $G$ at every vertex | $\lambda$ | $\beta$ | Required $\langle B_{\rm out}\rangle/m$ if $\langle H\rangle\le um$ |
| --- | ---: | ---: | ---: |
| Subset of two opposite directions | 0.160 | 2.15 | $>1/64$ |
| At most two, with arbitrary turns | 0.144 | 6 | $>1/350$ |
| At most two, or three alternating around the six directions | 0.136 | 12 | $>1/1300$ |

This rules out, for example, a collection of straight charged lines with sublinear expected occupation away from the lines as $m\to\infty$. It also rules out bridges confined to a fixed honeycomb subgraph, obtained by deleting one of the three sublattices of the triangular coarse lattice. Ring occupations remain entirely free. A wall between two different crystal colors can activate a two-dimensional region of bridges in either description and need not obey a low-leakage assumption. These tests do not exclude general domain walls or droplets.

## Proof and reproduction

Use the [six-triangle star](../matched-cutoffs/four/direct.md) at each coarse center. Write $H_i$ for its cost, $n=a_i+b_i$ for its conserved count and $d_i=a_i+b_i/2-1$. Then $\sum_i H_i=H$ and $\sum_i d_i=R$. Summing the local inequalities below proves the tables since $\langle R\rangle=m$. Plane trials may be embedded in large compatible tori with the crystal outside. For boxes one may tensor many copies across frozen bridges, and divide the resulting inequalities by the number of boxes.

Suppress the site index and use lower case $p_j,k_j$ for the individual terms of $P_j,K_j$. The first five star inequalities are

$$
\begin{aligned}
 H_i-k_0&\ge 0.185d_i, & H_i-k_1&\ge 0.380d_i,\\
 H_i+3.35p_0&\ge 0.155d_i, & H_i+0.85p_1&\ge 0.260d_i,\\
 H_i+2.45p_2&\ge 0.285d_i.
\end{aligned}
$$

For $n\ge2$, removing $k_j$ from the star leaves the two diagonal blocks for $a_i\le j$ and $a_i>j$. All changes of $a_i$ are single transfers. The network tests add $(\beta/2)$ per occupied disfavored bridge to $H_i$ and compare with $\lambda d_i$. This charges each edge twice at half price. Up to symmetry the two-direction masks have bit patterns $3,5,9$ and the alternating triple has mask $21$. Smaller preferred sets increase the penalty. To combine the two-direction and triple cases use $d_i\ge0$ for $n\ge2$, decrease the slope to $0.136$ and increase the price to $12$.

For $n\le1$ all claims follow from positivity and $d_i\le0$. For $n\ge7$ the sum $s=2a_i+b_i$ of the six triangle counts obeys $s\ge8$. The triangle minimum at $j$ particles is at least $3(j-1)/2$. Thus $H_i\ge3(s-6)/2\ge0.38d_i$ since $d_i=(s-2)/2$. Taking the two diagonal blocks preserves this inequality.

The [checker](channels.py) tests all remaining cases, 50 integer matrices of orders up to 924. Run with Python 3.10 or newer, NumPy and SciPy in this directory.

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B channels.py
```

The first six bits encode the ring, the next six its facing bridges. Each triangle contributes the squared particle count to the diagonal of $2H_i$ and one per exchange. The checker forms $B$, twice the claimed positive difference times 1000, using signed 64-bit integers. A floating Cholesky factor proposes an integer matrix $G$. The acceptance condition is that $64000000^2 B/1000-GG^T$ has positive diagonal strictly dominating the absolute off-diagonal row sum, checked in integer arithmetic. The squared row norm check uses Python integers and bounds all partial dot products by Cauchy–Schwarz. The residual entries have magnitude below $2^{50}$, making the final row sums safe as well. This is a computer-assisted check outside Lean.
