# Comparing contact and separation with one common budget

This note gives the variational meaning of the [two-, three- and four-mark tests](README.md). The separation argument applies at any fixed finite mark cutoff. The limit statement at the end concerns global infima over momentum. It gives a criterion for the untruncated problem and makes no assumption that a gap observed at a few cutoffs persists.

## Model and operators

Use the [orthogonal ring and bridge words](../expanded-packet/README.md#trial-and-normalization) at the Heisenberg point. Divide each basis word by its norm for this argument. The support consists of all changed rings and both endpoints of each occupied bridge. Its size is the **mark count**. Its charge is the number of particles on its marked rings and occupied bridges less the mark count. The empty word has charge zero. A ring with no particle contributes charge $-1$.

In a triangle with $j$ particles, $2H$ has diagonal $j^2$ and unit exchanges of unlike sites. The local term is positive and has norm at most $9/2$ in units of $H$. An alternating ring with an empty facing bridge is annihilated by the triangle, by cancellation on the facing edge. Thus the acting center is marked on both sides of a nonzero matrix element. A transition can add or delete only the opposite endpoint of a bridge, at distance one from a center common to the two supports. In particular it cannot turn a nonempty word into the empty word.

Write $H_t^{(q)}$ for the orthogonal compression to **nonempty** words of charge $q$ and at most $t$ marks. Even for $q=0$ we insist on a nonempty disturbance when discussing separation. Use common coarse translations and take the [momentum fibers](../expanded-packet/README.md#why-the-previous-threshold-fails-by-nine-marks) with characters $e^{ik\cdot x}$. The orbits are free. Matrix elements between representatives are obtained by summing over translated matches with these phases. The operator is bounded. In particular its absolute row and column sums are at most $306t$. There are at most $6t$ active triangles and each acts on a ring and one facing bridge, so a single row has Euclidean norm at most $9/2$ on at most 128 outputs per triangle. Summation into translation orbits cannot increase the absolute sum.

Set $E_t(k)=\inf\sigma(H_t^{(2)}(k))$. To model separation, give the two clusters **independent copies** of the plane, require both words nonempty, and impose $m_1+m_2\le t$ on their mark counts. Use the compression of the sum of the two Hamiltonians to this joint space, with charges $q$ and $2-q$. Denote its bottom in the common translation fiber by $C_{t,q}(k)$ and use $+\infty$ for an absent channel. Relative translations remain free. The minimization includes superpositions entangling the two mark counts. In particular $C_{t,1}(k)$ is the separated one-plus-one threshold. Giving each copy its own budget $t$ would describe a different operator.

## Bottom of the essential spectrum

For $t\ge2$ and every momentum,

$$
 \inf\sigma_{\rm ess}(H_t^{(2)}(k))=\min_q C_{t,q}(k).
$$

The minimum ranges over finitely many charges because the total support and the number of incident bridges are bounded. Negative charges, neutral disturbances and states split into more than two distant pieces are included. Each side of a bipartition may itself be disconnected.

**Upper bound.** Start with a finite linear combination of ordered pairs of words in one channel fiber. Translate the second word of every pair by the same sufficiently large horizontal displacement, then take the union. In this finite list the left and right pieces are recovered uniquely from the large gap in the first coordinate. Distinct pair orbits remain distinct, even for equal charges. Pick representatives consistently, or include the phase for any reanchoring. A single local term acts on only one cluster and cannot bridge the gap. Norms and the full quadratic form are therefore preserved, including all cross terms. Using a sequence of widely spaced displacements gives orthogonal copies with vanishing mutual matrix elements. The min–max principle and density of finite sums give the upper bound.

**Lower bound.** Use the nearest-neighbor lattice distance and an integer $R\ge2$. Discard supports of diameter at most $2R(t-1)$. There are finitely many corresponding word orbits. On each remaining support $S$, consider all ordered bipartitions into nonempty sets $A,B$. Give one such partition the weight

$$
 g_S(A,B)=\min\big(R,\max(0,\operatorname{dist}(A,B)-R)\big).
$$

Normalize this vector of weights in Euclidean norm to obtain $\chi_S$. The normalizing denominator is at least $R$. Indeed, the graph on $S$ joining sites at distance at most $2R$ is disconnected by the diameter condition. Taking a component and its complement gives a weight $R$.

Split each word into its two colored words for every partition of positive weight and multiply by $\chi_S(A,B)$. No occupied bridge crosses such a cut. Take the pair in the channel of its two charges, using the same translation representative as for the unsplit word. The resulting map $J$ to the direct sum of the channel fibers is an isometry. The two supports are disjoint and the union of an output recovers the input. Different ordered colorings give different pair orbits since the finite union has no nonzero translation fixing it.

Let $T$ denote that direct sum. Compare $J^*TJ$ to the exterior compression of $H_t^{(2)}(k)$ one local matrix element at a time, before summing over translations. The unchanged sites retain their colors. A newly marked neighbor must have the color of the actor, and deletion is the reverse operation. Opposite color at this neighbor would have weight zero. A color cannot be lost by a deletion of positive weight since the actor remains. For unchanged support use the same coloring. Conversely, any channel transition between positive-weight splittings gives exactly such a physical transition. The local matrices and translation phases agree because the other color is farther than one step away.

Identify the two lists of weights by this rule, padding by zeros. Each raw entry changes by at most one, since adding a same-color neighbor can reduce distance to the other color by at most one. There are at most $2^t$ entries. Consequently

$$
 1-\langle\chi_S,\chi_{S'}\rangle
 =\tfrac12\|\chi_S-\chi_{S'}\|^2\le 2^{t+1}/R^2.
$$

The scalar product is the factor by which the given matrix element is multiplied in $J^*TJ$. The absolute row and column estimate above also applies before summing the local terms. It bounds the norm of the difference of the two compressions by $306t\,2^{t+1}/R^2$. The exterior Rayleigh quotient is thus at least $\min_q C_{t,q}(k)$ minus this error. The removed subspace is finite dimensional for every $R$. Letting $R$ tend to infinity proves the lower bound.

## Removing the cutoff

Write $a_t^{(m)}$ for the infimum of $H_t^{(m)}$ on the plane, and put $c_t=\inf_k C_{t,1}(k)$. For these translation-invariant operators the plane infimum is the infimum of the fiber bottoms. Fourier decomposition gives one inequality. Conversely, the quotient of any finite fiber test can be approached in growing common-translation windows, giving the other at every momentum.

For $m=1,2$, $a_t^{(m)}\downarrow\varepsilon(m,1)$. Indeed the increasing union of the finite word spans gives all finite changes of the alternating crystal in the [plane variational definition](../../physics/Kagome/Endpoint/Physical.lean). For a word sum take the finite set of changed centers and bridge endpoints, include their complete rings, and use vacuum on unused sites of the patch. Conversely, extend a guarded patch by the reference crystal outside its covered centers. Expand its rings in the complete orthogonal ring basis and its bridges in the occupation basis. This produces a finite word sum with the same excess and energy. The reference has zero cost, and the covering condition puts both centers of each used bridge inside the patch. Complex coefficients give the same plane infimum as real coefficients by splitting real and imaginary parts.

The separated infimum obeys

$$
 2\varepsilon(1,1)\le c_t \le 2a_{\lfloor t/2\rfloor}^{(1)}.
$$

The lower bound holds on the full tensor product before imposing the joint cutoff. For the upper bound take the product of two near-minimizers with at most $\lfloor t/2\rfloor$ marks each. Hence

$$
 \lim_{t\to\infty} \big(c_t-a_t^{(2)}\big)
   =2\varepsilon(1,1)-\varepsilon(2,1).
$$

Both terms decrease, but their difference need not be monotone on that account. Proving a fixed positive lower bound for this **global** gap along an unbounded sequence of cutoffs would establish strict binding. Showing that it approaches zero along such a sequence would establish two-excess nonbinding. A fixed-momentum gap alone still needs comparison to the global threshold. None of the finite-cutoff results here settles the limit or the bulk-width equality.
