# From triangle equations to an explicit retention estimate

Use [the short packing](README.md). Its expected failure count satisfies $j\le C E$ with
$$
 L=2(R+100),\quad N=4(L+1)^2,\quad A=N^N,\quad
 b=\left\lceil(5(L+1)/2)^{2/3}\right\rceil,\quad
 C=2L^2 A^{100\cdot2^{12b+300}} .
$$
The cost comes from straightening the local triangle equations on a square of side 8,388,808. No eigenvalue is an input. The numerical conditioning problem remains.

Use this triangular square centered on $x$, including all rim spins. Condition on exterior occupations. On each fixed particle-count component the [constructive polynomial argument](../disk-gap/README.md#4-from-nearly-cancelling-spin-amplitudes-to-the-local-gap) gives a vector $\phi$ spanned by polarizations of disjoint cut products. Squared distance to $\phi$ is at most $A^{100\cdot2^{12b+300}}$ times the energy in the square, before any spectral minimization. This holds for unnormalized input.

Every nonzero coefficient of $\phi$ admits the short packing. A nonvanishing term pairs the occupied edges with different disjoint cuts. A cut uses zero or two sides of a triangle. Different cuts therefore visit disjoint sets of faces. Following one through the paired edge gives a simple dual path to the rim in both directions or a simple cycle. The requested edges are far enough from the rim for four faces on each side. Honeycomb cycles have even length at least six, with equality only for an elementary hexagon, by the turns of $\pm60^\circ$ summing to $\pm360^\circ$. Retain this hexagon or eight consecutive faces around the edge. Thus $J_x\phi=0$. The squared norm on failed words is bounded by the squared distance above. Sum over exterior words, counts and centers. Each face occurs at most $2L^2$ times, proving the claim.

For a sharper test one can check the inequality on $J_x$ itself, or on a collection of smaller obstruction events covering it. A sufficient certificate is $J_x\preceq\sum_f a_f H_f$ with nonnegative weights. Summing translates costs at most $\sum_f a_f$ per face. This only tests a particular measured failure and allows all other near-kernel directions.

Here $N<2^{49}$, $b=76050$, and $\log_2 C<2^{912970}$. Thus $2^{40}C<D=2^{2^{913000}}$. Equations (2) and (3) for positive excess give
$$
 6r\le (2^{33}+512C)E\le D E,\qquad f+z\le2^{32} C E .
$$
Embed finite plane tests in arbitrarily large tori. The [pressure formula](../critical-field/pressure.md) gives $W\ge6/D$. The two-axis soft count $m_{\rm lines}$ in the [moving-grid proof](../line-cuts/README.md#a-soft-count-of-occupied-lines) has expectation at most
$$
 4110 E+4.02(f+z)\le2.01D E
$$
using uniform upper bounds on the counts before the torus limit. For $s\ge120D$ apply that proof with width $w=s/D$ to finite principal minimizers approaching $e_1$. This proves the remaining inequality in (1). At fixed target precision the explicit sufficient side now involves $2^{2^{913000}}$ in place of the earlier [worst-case tower](../disk-gap/README.md#5-applying-the-periodic-comparison). This compares proved guarantees only.
