# Contact trials at five and six total marks

Let $E_t(k)$ be the bottom of the interacting charge-two fiber, using at most $t$ marked centers in total. Set $q=k_x^2+k_y^2-k_xk_y$ in radians. The following strict upper bounds use one real trial per cutoff and an average over its twelve orientations.

| Momentum region | $E_5(k)$ | $E_6(k)$ |
|---|---:|---:|
| Zero momentum | 0.359841 | 0.341647 |
| $q\le 0.000051$ | 0.359843 | 0.341650 |
| $q\le 0.000084$ | 0.359845 | 0.341652 |
| $q\le 0.0075$ | 0.360247 | 0.342066 |
| $q\le 0.026$ | 0.361251 | 0.343097 |
| $q\le 0.25$ | 0.373402 | 0.355591 |

The off-axis point $k=(2\arctan(1/1024),2\arctan(1/256))$ satisfies $q<0.000051$. The box $|k_x|\le 0.002,\ |k_y|\le 0.008$ satisfies $q\le 0.000084$. For general $k$ the estimates give

$$
E_5(k)<0.359841+0.054248q,\qquad E_6(k)<0.341647+0.055777q.
$$

A strict binding result needs a **lower bound on separation at the same total cutoff**. In particular the six-mark trial cannot be compared against a five-mark separated lower bound to prove binding. The two trials do give unrestricted variational upper bounds, since both have finite support in the relative coordinates. Neither establishes a positive gap to the unrestricted one-plus-one threshold.

## Replay

Run `bash run-contact56.sh` in this directory on 64-bit Linux with Bash, Python 3.10 or newer, GNU C++17 supporting signed 128-bit integers and the signed overflow sanitizer. The [source](contact56.cpp) constructs the vectors from scratch. The script compares the resulting integers with the [recorded replay](contact56.log). Decimal diagnostics are excluded from the comparison. This is a computer-assisted calculation outside Lean.

## Trial spaces

Follow the [four-mark contact conventions](../four/contact4.md). A mark means a ring differing from the reference or an endpoint of an occupied bridge, with a center counted once when both conditions hold. A word on $m$ marks must have $m+2$ particles on those rings and bridges, counting each bridge once. The code checks this identity, both endpoint masks and the support of every retained word.

Start with the full four-mark trial space of the earlier calculation. In each enlargement, retain every lower layer. Rank individual words in the current top layer by $v_i^2\prod_{z\in S_i} W_{j_z}$, with $W_j$ the squared unscaled ring norm and $v_i$ the previous integer trial coefficient. Use index order to break ties. This ranks the norm contribution per individual orientation. Keep the specified leading words and close the retained set under every term in the action of the support stabilizer. Use zero for newly inserted coefficients.

For a smaller set of leading parents, apply the physical triangle rule to emit a bridge that marks a new center. Bring each output back to its canonical support and include all ring labels with nonzero overlap. Include one further Hamiltonian step on that same support and a second step for outputs of the highest-ranked parents.

| New cutoff | Parents kept before closure | Parents expanded | Parents given a second step |
|---|---:|---:|---:|
| 5 | 240,000 | 54,000 | 1,600 |
| 6 | 230,000 | 14,000 | 220 |

These rules only select coordinates. The variational calculation rebuilds **all** transitions among the retained words, including returns to a different parent. Omitted representative coefficients are zero. Each stage produces a separate upper bound, with no need for the selected spaces to be nested.

| Cutoff | Lower coefficients | Top coefficients | Stored matrix contributions |
|---|---:|---:|---:|
| 4 | 95,132 | 1,950,493 | 25,582,633 |
| 5 | 398,182 | 2,658,961 | 47,464,942 |
| 6 | 704,153 | 1,659,901 | 35,373,086 |

## Exact quadratic forms

For each shape $S$, store its representative modulo translations and the dihedral group $D_6$. Let $o_S$ be the number of its orientations modulo translations. If $g=R^a F^b$ in the notation of the four-mark proof, the action on a word with $m$ marks is $U_{g,m}=\chi(g)^{m+1} P_g^{\otimes m}$ where $\chi(g)=(-1)^{a+b}$ and $P_g$ permutes the ring sites. The compensating sign per marked ring makes the alternating reference invariant. The extra common sign cancels in the quadratic form. Lift each representative to each distinct orientation by one such map.

On all layers below the current top, apply the projector $P$ obtained by averaging over each shape's stabilizer. The code checks exact invariance after the last projection. The selected lower coordinate sets are closed under the stabilizer by construction and every required index is checked. At the top use the identity projector. No direct terms connect two different top supports.

Write $B_i=6^{t-m}\prod_{z\in S_i}W_{j_z}$. The triangle action for $2H$ has diagonal $n^2$ on $n$ particles and unit exchanges of unlike sites. Let $K_{ib}$ be the matrix element obtained by multiplying each local dot product by $B_i/W_{j_z}$ for the acting ring $z$. The actor stays marked because the reference with an empty facing bridge is annihilated. Only the opposite endpoint of that bridge can be added or removed.

* Set $D_i=32o_{S_i}B_i$ and use $32o_{S_i}K_{ij}$ for direct terms.
* For a smaller physical output $b$ with amplitude $\sum_j L_{bj}v_j$, add $o_{S_i}K_{ib}(32L_{bj})$ to $C_{ij}$ and its transpose. The map back to the lower representative uses ring matrices with half-integral entries, checked by `actions`. There are at most five lower marks. Thus $32L_{bj}$ is integral.

Each coupling is counted from its larger support only. Undoing the chosen symmetry on both sides recovers the representative calculation because all lower amplitudes are invariant under their stabilizers. The norm $D=\sum_i D_i v_i^2$ and doubled-cost form $N=v^\mathsf{T} C v$ have the common scale $32\cdot 6^t$.

## Proposal and checks

At $t=4$ use the same one-ring seed as the four-mark trial. At $t=5,6$ start from the retained preceding trial divided by $1536,6144$ respectively, truncated toward zero, then project and truncate. New coordinates start at zero. With $u_{-1}=u_0$ use the recurrence

$$
 y_i=2u_{s,i}-u_{s-1,i}+
 \operatorname{trunc}\frac{D_i u_{s,i}-(Cu_s)_i}{aD_i},
 \qquad u_{s+1}=\operatorname{trunc}(Py).
$$

| Cutoff | Steps | $a$ | Maximum absolute coefficient |
|---|---:|---:|---:|
| 4 | 95 | 9 | 268,435,456 |
| 5 | 68 | 13 | 100,000,000 |
| 6 | 62 | 16 | 16,777,216 |

After each step, repeatedly halve the latest two iterates with truncation until the new vector satisfies the cap. The final trial is $v=384Pu_{\rm last}$, exactly integral since $32$ times each stabilizer order divides $384$. This recurrence is only a way of proposing vectors. No convergence assumption enters the bound.

The verifier checks that each absolute matrix row sum plus $D_i$, multiplied by the cap, fits in signed 64 bits. It uses signed 128-bit arithmetic in the projector and final contractions with checked accumulation. The build enables signed overflow detection and standard-library assertions.

## Momentum and displacement orbits

Multiply each amplitude by $\exp(ik\cdot\bar S)$, where $\bar S$ is its support centroid. At fixed $k$ average the quotients over the twelve spatial symmetries applied **before** imposing this phase. Norm and direct terms are unchanged. For each nested pair $S'\subset S$ let $d=\bar S-\bar S'$ in the actual physical coordinates. Group the cross terms including transposes by the full $D_6$ orbit of $60d=(x,y)$. The multiplier $60$ clears all denominators through six marks. Distinct orbits can have the same squared length, so grouping by length alone would need an additional argument.

For example, start with $\{(0,0),(0,1),(0,2),(1,0)\}$. Adding either $(-1,0)$ or $(2,-1)$ gives a connected five-mark support. The respective scaled displacements are $(-15,-9)$ and $(21,-21)$. Both have squared length $441$, but their coordinate greatest common divisors are $3$ and $21$. The latter invariant is preserved by all unimodular lattice symmetries.

In one orbit $O$, write $h_O=x^2+xy+y^2$ and let $A_O$ be the signed sum of the corresponding cross contributions to $N$. The orbit-averaged cosine lies between $1-qh_O/10800$ and $1$, by the [symmetry average](../four/contact4.md#momentum-bound). At least one trial achieves at most the average quotient. Thus, with $B=\sum_O h_O\max(0,-A_O)$,

$$
 E_t(k)\le \frac{N+qB/10800}{2D}.
$$

For $q\le r/10^6$ the strict bound $E_t(k)<p/10^6$ follows from the integer check

$$
 10800000000N+rB<21600pD.
$$

The four-mark replay reproduces the earlier quotient and momentum slope. The normalization changes by the common factor $64$, and the squared displacement weights acquire a further factor $25$.
