# An explicit lower bound with no mark cutoff

At unit exchange let $e_r$ be the cost of $r$ excess flips on the plane and $W$ the [bulk width](../critical-field/pressure.md). For the Heisenberg model we get the following very small numerical bound.

$$
 \boxed{ \quad e_1\ \ge\ W\ \ge\ 2^{-2^{2^{73}}}.\quad }
$$

This strengthens the [generic integer estimate](https://github.com/DiscreteAlias/kagome-plateau/blob/134660152fe7447650a9f17acf45048b853a271c/lean/Kagome/Projection/Explicit.lean) for the large square in the existing [positive plateau theorem](https://github.com/DiscreteAlias/kagome-plateau/blob/134660152fe7447650a9f17acf45048b853a271c/lean/Kagome/Quantum/Bulk.lean). The estimate applies to every positive charge, including states with a large domain of a second crystal. It is much too weak to compare with the [one-excess upper bound](../pair-response/README.md) or decide if $W<e_1$.

The main result here concerns the conditioning of the disk equations that enter the plateau theorem. Write $g_L$ for the smallest strictly positive eigenvalue of the sum of triangle costs on a triangulated $L$ by $L$ square, **including every rim spin**. The minimization defining $g_L$ is over all particle counts. For every integer $L\ge1$ set
$$
 N=4(L+1)^2,\qquad A=N^N,\qquad b=\left\lceil (\tfrac52(L+1))^{2/3}\right\rceil .
$$
Then
$$
 \boxed{ \quad g_L\ \ge\ A^{-100\cdot 2^{12b+300}}.\quad } \tag{1}
$$

In particular $\log\log(2+1/g_L)=O(L^{2/3})$. A generic integer determinant argument on the full spin matrix gives only $O(L^2)$ here. Neither estimate predicts the actual scaling of the gap. We prove (1) by controlling errors in the [disjoint cut construction](https://github.com/DiscreteAlias/kagome-plateau/blob/134660152fe7447650a9f17acf45048b853a271c/paper/kagome-bulk-guide.tex). The number of possible sequences of support sizes controls the error. No positive eigenvalue on a large finite patch is an input to (1).

This is an analytic research argument outside Lean. It uses the exact disk geometry and the bulk comparison in the linked project. The stability estimate is proved below.

## 1. A stability problem on terminal differences

Use the [triangular grid](https://github.com/DiscreteAlias/kagome-plateau/blob/134660152fe7447650a9f17acf45048b853a271c/lean/Kagome/Span/Grid.lean) with vertices $\{0,\ldots,L\}^2$ and directions $(1,0),(0,1),(1,-1)$. Let $G$ be any graph obtained from it by contracting edges. Parallel edges are allowed. Ignore loops. Let $D$ be a nonempty set of $m$ terminals of $G$, and take a homogeneous complex polynomial $P$ of degree $d\le N$ on

$$
 U_D=\{z\in\mathbb C^D:\ \sum z_u=0\}.
$$

In the chart anchored at $a\in D$, the variables are $z_u$ for $u\ne a$, so that increasing $z_v$ is motion along $e_v-e_a$. Use the sum of absolute coefficients in a chart, and its maximum over anchors for $\|P\|$. Define the error $\epsilon(P)$ as the maximum over ordered pairs $a,v$ of distinct terminals of the sum of absolute coefficients in chart $a$ for monomials with exponent on $z_v$ strictly greater than $\operatorname{dist}_G(a,v)$. Take an empty maximum as zero.

For a set of vertices $B$ of $G$, let $L_B=\sum_{u\in B\cap D}z_u$. Let $\mathcal V_d(G,D)$ be the span of products of $d$ such forms whose cuts are edge-disjoint within each product. Each product has zero error. The cut of $B$ consists of the graph edges with exactly one endpoint in $B$. Only cuts separating $a$ from $v$ contribute degree in $z_v$ in chart $a$, and each uses an edge of a shortest path. Restricting to $U_S$, $S\subset D$, means setting the other coordinates to zero. It does not increase the norm or the error, with the same graph.

**Stability lemma.** There is a $P_0\in\mathcal V_d(G,D)$ satisfying
$$
 \|P-P_0\| \le A^{40\cdot 2^{12b+300}}\epsilon(P). \tag{2}
$$

We first describe one step of recursion, tracking powers of $A$, then bound how many steps can accumulate. For the norm estimates, substituting linear forms of coefficient sum at most $N$ for each variable costs at most $A$ by expansion. This covers a change of anchor, merging coordinates by addition and switching to or from a basis of tree differences. Indeed in such a basis the vertex coordinates are signed sums of incident edge coefficients, and the inverse uses sums over one side of the tree cut. All terminal sets have size at most $N/4$.

### When the degree is large

Constant and linear polynomials already belong to the required span. A single terminal has zero-dimensional $U_D$. Otherwise the terminals admit a tree of total graph distance at most
$$
 \tfrac52(L+1)\sqrt m.
$$
Lift each terminal to a representative in the square. Graph distances after contraction are at most the Manhattan distances between representatives. For $m=2,3$ use a path of cost at most $2(m-1)L$. For $m\ge4$ divide the square into $a=\lfloor\sqrt m\rfloor$ vertical strips of equal width. Trace a continuous path alternating up and down their center lines, joining consecutive center lines horizontally at the top or bottom. Visit each representative by a horizontal detour from its strip's center line and back. A spanning path on the representatives in order of first visit has total Manhattan length at most the length of this walk,
$$
 aL+(a-1)L/a+mL/a\ \le\ (2\sqrt m+1)L\ \le\ \tfrac52\sqrt m\,L.
$$
The first inequality uses $(a-\sqrt m)^2\le1$.

If $d>\tfrac52(L+1)\sqrt m$, take $P_0=0$. Expand in the tree difference basis. For each tree edge $(u,v)$, the exponent on its variable can exceed the corresponding distance only from the offending monomials in chart $u$. Indeed that variable occurs only in $z_v$ among the free coordinates of the chart. Every monomial exceeds at least one distance. Summing over edges and returning to the original charts gives $\|P\|\le A^3\epsilon(P)$.

## 2. One correction at support size $s$

Assume $d\ge2$ and that the large-degree test did not apply. Process
$$
 s=2,\ldots,\min(m,d+1).
$$
At entry to a size let $R$ be the residual after all previous subtractions. We have subtracted only members of $\mathcal V_d$, so its error is still $\epsilon(P)$. Let $\delta$ bound this error and all norms of restrictions of $R$ to smaller nonempty supports. Start at $\delta=\epsilon(P)$ since restrictions to one terminal vanish.

For a fixed $S\subset D$ of size $s$ write $B=R|_{U_S}$. We will subtract an element of $\mathcal V_d(G,D)$ vanishing on every support missing at least one member of $S$. Consequently all the corrections for this **same size** can be done at once. Their error factors apply only once.

### Extracting the coordinate factors

There exists
$$
 B_0=\left(\prod_{i\in S}z_i\right)Q\qquad\text{with}\qquad
 \|B-B_0\|\le A^7\delta. \tag{3}
$$
The zero polynomial is allowed. For $s=2$ divisibility is automatic since $d\ge2$. For $s\ge3$ fix anchor $a$. Drop all monomials missing some free variable. They have total coefficient sum at most $s\delta$ in this chart by the restrictions that set one of those variables to zero. The remaining polynomial is
$$
 B'=\left(\prod_{i\ne a}z_i\right)D'.
$$
Its restriction to $z_a=0$ has norm at most $\delta+A^2\delta$. In a chart on this hyperplane anchored at $c\ne a$, the product factor becomes a monomial times $-\sum_{i\ne a,c}z_i$. Removing that linear factor costs at most $A^2$. In fact if $F=(t+U)D$ with $U$ independent of $t$ and of coefficient sum at most $N$, downward division from the leading coefficient in $t$ gives
$$
 D_j=\sum_{h\ge0}(-U)^h F_{j+1+h}
$$
for the coefficients of $t^j$, with terms outside the degree range omitted. Thus $\|D\|$ in this chart costs at most $(N+1)A$ times the coefficient sum of $F$.

Subtract from $D'$ the restriction to $z_a=0$ expressed in this chart and extended independently of $z_c$ in chart $a$. Its coefficient sum is at most $A^5\delta$. The new $D'$ is divisible by $z_a$, as it vanishes on that hyperplane. Multiplying back and allowing a chart change gives (3). If $s>d$ take $B_0=0$ and proceed without recursion.

### Reducing the distances

In chart $u$ for $u,v\in S$, put $t=z_v$ and $U=\sum_{i\in S\setminus\{u,v\}}z_i$. Up to sign the prefactor in (3) is $t(t+U)$ times a monomial independent of $t$. The offending part of $B_0$ has coefficient sum at most $A^8\delta$. The same downward division shows that the part of $Q$ above degree $\operatorname{dist}_G(u,v)-2$ in $t$ has coefficient sum at most $A^{10}\delta$. Only powers above the original cap are used in this calculation. If a pair is adjacent, this controls all of $Q$ in that chart. Returning to all charts and multiplying by the coordinate product costs at most $A^2$. We can then use zero for the correction.

Otherwise $S$ is independent. Contract the edges incident to $S$ to obtain $G'$ and denote the images of $S$ by $S'$. On $S$ the induced distances are the shortest-path closure of the weights $\operatorname{dist}_G(u,v)-2$ for distinct $u,v$ in $S$. An old geodesic saves at least its first and last edge. Conversely split a walk at successive visits to $S$, dropping returns to the same terminal. Inside each segment only its first and last edges are free.

The error bound for $Q$ transfers to these closed distances, including zero distances, with bound $A^{13}\delta$. Indeed take a shortest simple chain of terminals from $u$ to $v$ for the reduced weights. Substitute in $Q$ a general $z\in U_S$ plus the sum of the successive differences along this chain, each times a separate variable. For each segment, powers of its variable above the segment weight arise only from offending monomials for that segment in its own starting chart. Expressing the substituted coordinates in a single chart with the separate variables costs at most $A$, since each coordinate has coefficient sum at most $N$. The part above the total weight in total degree of those variables is covered by these exceptions summed over fewer than $N$ segments. Set all the segment variables equal and set the original $z_v=0$ in chart $u$. This gives the stated bound for $Q$ in the direction $e_v-e_u$.

Pick one representative in $S$ for each vertex of $S'$ and let $Q'$ be the restriction to these representatives. Its error on $G'$ is at most $A^{13}\delta$. Write $\pi$ for the map summing coordinates in each contracted class. Then
$$
 \|Q-Q'\circ\pi\|\le A^{17}\delta .
$$
To see this, transfer one nonrepresentative coordinate at a time into its representative. In the chart anchored at the representative the change discards precisely the positive powers of the other coordinate, bounded by the zero-distance estimate. A chart change costs at most $A$, and substitution of any previously merged coordinates at most another $A$ as they are disjoint sums. Telescope over at most $N$ transfers.

### Recursion and lifting

Apply the lemma recursively to $Q'$ in degree $d-s$, with at most $s$ terminals. If the factor in that call is $A^h$, the error before lifting is at most $A^{13+h}\delta$. Pull back the resulting cut products by preimages in $G$ and multiply by the singleton factors $z_i$, $i\in S$. This is a valid element of $\mathcal V_d(G,D)$ on all terminals. The new cuts avoid every contracted edge, and the singleton cuts are disjoint by independence. The correction vanishes on any support missing a member of $S$. On $S$ the pullback uses $\pi$ and costs at most $A$ in norm. The coordinate product costs at most another $A$. Combining with (3) and the merging error, the new bound on this restriction is at most $A^{22+h}\delta$.

After finishing size $s$ we may thus replace $\delta$ by $A^{22+h}\delta$ using the largest recursive exponent at this size, or $h=0$ if no recursion was needed. At the end each degree-$d$ monomial in a given chart is visible on a restriction to the anchor and at most $d$ other terminals. The full coefficient sum costs at most another factor $A$ because there are at most $N^d$ monomials.

## 3. Counting the error factors

The preceding bound has one additive charge of at most 22 in the exponent per size examined, plus the largest recursive exponent for that size. One extra unit suffices at the end, or three units for the large-degree case. To count all charges start with the empty history. For each size examined append that size, retaining one largest recursive subtree if the size recurses. Nonrecursive sizes are leaves. A history determines a node since different children are labeled by different sizes. At most 40 times the number of histories bounds the exponent of $A$ in total.

Every nonempty history is a nonincreasing sequence of positive integers $s_1,\ldots,s_j$. After an entry $s_i$, the sum of subsequent entries is bounded by
$$
 1+\tfrac52(L+1)\sqrt{s_i}.
$$
Indeed a further step requires passing the large-degree test at degree $d-\sum_{a\le i}s_a$ on at most $s_i$ terminals. Subsequent entries consume that degree except that the last entry may exceed the remaining degree by one.

Write $n_j$ for the multiplicity of size $j$ in the history. This determines the history since the sizes are nonincreasing. Let $\log$ denote the natural logarithm. The first entry no greater than $t$, if present, and the bound on the following entries give
$$
 F(t)=\sum_{j\le t} j n_j\le 1+t+b^{3/2}\sqrt t .
$$
The function $f(t)=\log(1+t/b)/t$ extends continuously to $f(0)=1/b$ and is decreasing. All sizes are at most $N$. Integrate by parts against $F$, or substitute the last inequality in $f(N)F(N)-\int_0^N f'(t)F(t)\,dt$. This gives
$$
 \sum_j n_j\log(1+j/b)
 \le \frac1b+\int_0^N f(t)\,dt+\frac{b^{3/2}}2\int_0^\infty\frac{f(t)}{\sqrt{t}}\,dt
 \le \frac1b+2+2\log^2 b+\pi b.
$$
For the middle integral substitute $u=t/b$ and use $N\le b^3$. For $0<u\le1$ use $\log(1+u)\le u$, and for $u>1$ use $\log(1+u)\le\log u+1/u$. For the last integral the same substitution and integration by parts give $\int_0^\infty \log(1+u)u^{-3/2}\,du=2\pi$.

Assign a history weight $\prod_j(1+j/b)^{-2n_j}$. The sum of weights over all multiplicity vectors of finite support is
$$
 \prod_{j\ge1}\frac{(b+j)^2}{j(2b+j)}
 = \binom{2b}{b}\le 4^b .
$$
Indeed the partial products through $J$ are this binomial coefficient times $\prod_{i=1}^b(J+i)/(J+b+i)$. Dividing by the lower bound on an individual weight, the logarithm of the number of histories is at most
$$
 (2\pi+\log4)b+4\log^2 b+4+2/b < (12b+300)\log2.
$$
For $3\le b\le1024$, the three terms after the linear one sum to less than $201$. For larger $b$ their sum divided by $b$ is decreasing and is less than $0.20$. This gives at most $2^{12b+300}$ histories including the empty one and proves (2).

## 4. From nearly cancelling spin amplitudes to the local gap

Use unit exchange and the Heisenberg point. Write $H_L$ for the sum over the $2L^2$ triangular faces of the grid. On face $f$ with three spins let $Q_f$ be the sum of the three hard-core removal operators, and $n_i$ their occupation projections. The [local form](https://github.com/DiscreteAlias/kagome-plateau/blob/134660152fe7447650a9f17acf45048b853a271c/lean/Kagome/Spin/Kernel.lean) is
$$
 H_f=\tfrac12 Q_f^*Q_f+\sum_{\{i,j\}\subset f}n_i n_j .
$$
Take a vector $\psi$ with $k$ particles and energy form $E=\langle\psi,H_L\psi\rangle$. The vacuum is already in the kernel. For $k\ge1$, put $\eta=\sqrt{2E}$. Define a symmetric $k$-linear form $T$ on edge symbols by assigning the amplitude of the corresponding configuration to each tuple of **distinct** edges, and zero whenever a symbol repeats. With any other slots fixed to edges, evaluation on an oriented triangular boundary in one slot has magnitude at most $\eta$. Orient horizontal edges rightward, vertical edges downward and the diagonals up and left, as in the grid construction. Then all three edges are oriented cyclically on each face, up to common reversal. This evaluation is a component of $Q_f\psi$ up to sign, or zero for repeated edges among the other slots.

Let $\partial$ take an edge from $u$ to $v$ to $e_v-e_u$, and lift zero-sum vertex vectors linearly by the unique flow $J$ on a fixed spanning tree with that boundary. A terminal difference lifts to a signed simple path. Replacing a single edge $e$ by $J\partial e$ in a slot costs at most $N\eta$ against fixed edges. Their difference is zero or a signed simple cycle, a sum of at most $2L^2$ oriented face boundaries by planarity. In particular,
$$
 |T(J\partial e_1,\ldots,J\partial e_k)-T(e_1,\ldots,e_k)|
 \le A^2\eta. \tag{4}
$$
This follows by telescoping, expanding the other lifted slots in paths of length at most $N$. Repetitions are allowed in (4).

On all vertices as terminals use $P(z)=T(Jz,\ldots,Jz)$. Its error is at most $A^5\eta$. Indeed a monomial in chart $u$ is evaluated using $k$ differences from $u$, with the multinomial multiplicity. If more than $\operatorname{dist}(u,v)$ of them go to $v$, express every difference by a shortest path in the original graph, using the same path for every copy to $v$. In each expanded tuple some edge repeats, so (4) bounds the lifted value by $A^2\eta$. The path expansions have at most $N^k$ terms. Summing multinomial multiplicities costs at most $N^k$ as well.

Apply (2). Polarize the exact polynomial $P_0$ and evaluate on edge differences to produce a kernel vector $\phi$. Indeed in each product of cut forms an edge difference pairs nontrivially with at most one factor. Polarization therefore vanishes on repeated edges. It vanishes also on two edges of one triangle since any cut visiting that triangle uses two of its three edges and distinct cuts in the product are disjoint. Evaluation on a face boundary in one slot vanishes since its vertex boundary is zero. Consequently $\phi$ has zero local cost on every face.

The error per tuple from replacing $P$ by $P_0$ costs at most $A\|P-P_0\|$. In an anchor chart each polarized monomial is an average of products of coordinates. On edge differences every such coordinate has magnitude at most one. Apply (4) and sum the squared errors over at most $2^N$ configurations to get
$$
 \|\psi-\phi\|^2\le A^{100\cdot2^{12b+300}} E .
$$
This holds in every count sector. Project orthogonally away from the kernel and add the sectors to obtain (1).

## 5. Applying the periodic comparison

The input from [the bulk theorem](https://github.com/DiscreteAlias/kagome-plateau/blob/134660152fe7447650a9f17acf45048b853a271c/lean/Kagome/Quantum/Bulk.lean) is that on all sufficiently large compatible square tori the saturation cost is at least $6r/(2^{41}\Gamma)$ at excess $r>0$. The [counting constant](https://github.com/DiscreteAlias/kagome-plateau/blob/134660152fe7447650a9f17acf45048b853a271c/lean/Kagome/Cover/Counting.lean) uses the [projection factor](https://github.com/DiscreteAlias/kagome-plateau/blob/134660152fe7447650a9f17acf45048b853a271c/lean/Kagome/Projection/Family.lean) with
$$
 L=6\cdot 2^{100},\qquad \Gamma=\max(1,2L^2/g_L).
$$
Any finite change of the crystal embeds into such a torus without changing its charge or energy. Taking infima gives the same lower bound for $e_r$. The [pressure formula](../critical-field/pressure.md) gives $W=\inf_{r>0}e_r/r$. Therefore
$$
 W\ge \frac{3}{2^{41}L^2} A^{-100\cdot 2^{12b+300}}.
$$
Here $N<2^{208}$ and $b^3<2^{208}$, using $b\le (\tfrac52(L+1))^{2/3}+1$ and $L=6\cdot 2^{100}$. Thus $12b<15.2\cdot 2^{69}$. The base-two logarithm of the reciprocal of the displayed bound is below
$$
 250 + 100\cdot 2^{12b+300}\cdot 208\cdot 2^{208}
 <2^{\,2^{73}} .
$$
This gives the claimed constant. It also permits an entirely explicit numerical choice in the [estimate on the square root of the mark count](../critical-field/square_root.md) by replacing $\Gamma$ there by $2L^2 A^{100\cdot2^{12b+300}}$. The resulting scale at which large mark counts become expensive remains enormous. A competitive lower bound would need much stronger control of the patch cost or a route avoiding the large patch altogether.
