# Compact contact trials with two and three marks

At excess two the following Rayleigh bounds use at most $t$ marked centers **in total**. Within each momentum fiber the index counts eigenvalues from below, with multiplicity, whenever the corresponding variational level lies below the essential spectrum.

| Cutoff | Trial | Upper bound | Momenta |
|---|---|---:|---|
| 2 | Horizontal pair | 0.73047185362 | All |
| 3 | Horizontal pair and neighbors | 0.54189129130 | All |
| 3 | First variational level using three orientations | 0.541753 | All |
| 3 | Third variational level using three orientations | 0.542169 | All |
| 3 | Joint connected trial | 0.5406191 | $\lvert k_x\rvert\le 0.002$, $\lvert k_y\rvert\le 0.008$ |
| 3 | Joint connected trial | 0.5406132 | Zero |

All comparisons are strict. In particular, a separated lower bound of $0.55214948$ at cutoff three puts at least three states per momentum below that continuum. No exact count at three or conclusion at unbounded cutoff is asserted.

## Reproduce

From this directory run the integer verifier on a 64-bit Linux system with GNU C++17 supporting signed 128-bit integers.

```sh
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
g++ -O3 -std=c++17 -ftrapv -D_GLIBCXX_ASSERTIONS contact.cpp -o "$tmp/kagome-contact"
"$tmp/kagome-contact"
```

The coefficients are generated inside the verifier. Decimal output serves only for readability. Tests use strict integer comparisons. The calculation is outside Lean.

## Matrix elements

Use the [expanded packet](../expanded-packet/README.md) conventions. In a word of $m$ marked centers, store the full ring mode at every marked center and duplicate each occupied bridge in the facing masks of both endpoints. Label zero denotes the alternating reference. An isolated reference is omitted. The total particle count on these rings and bridges, counting each bridge once, must be $m+2$. The three positive directions are $d_0=(1,0)$, $d_1=(0,1)$, $d_2=(-1,1)$.

For unscaled ring modes of squared norms $W_j$, normalize every ring by the same divisor $\sqrt 6$ and multiply both forms by $6^3$. The resulting squared word norm is

$$
 D_i=6^{3-m}\prod_{z\text{ marked}}W_{j_z}.
$$

The checker enumerates every subset of geometric edges on each prescribed support and fills the rings subject to the particle count and mark restrictions. It verifies ring orthogonality. On a triangle of occupation $n$ the matrix for twice the cost has diagonal $n^2$ and unit exchanges of unlike sites. `init` computes the local matrix in the ring basis. For a matrix element starting at word $i$, multiply the local dot product by $D_i/W_{j_z}$ at actor $z$. This includes the correct spectator norm even if the opposite endpoint changes mark status, since a reference ring has $W_0=6$.

The local matrix annihilates the reference with empty facing bridge. Therefore an unmarked center cannot act, and a nonzero transition leaves the actor marked. At most the opposite endpoint can change mark status. `apply` updates both ends of the bridge and adds or removes the reference entry at the opposite site if necessary. A fourth mark never belongs to a tested state, so such outputs can be skipped. All output words are sorted by their center positions.

## How the trial is generated

For direction $d_r$ the support is $\{0,d_r\}$, with the optional addition at cutoff three of one site neighboring either endpoint. This gives one pair and eight possible triples. These are absolute positions. The two different straight triples are retained separately. There are 675 words for the pair alone and 119,037 for the enlarged set.

The starting vector is 100 times the product of the pair-ring coefficients $(2,-5,6)$ by cyclic separation, with empty bridge and two particles on each ring. Let $K$ be the integer matrix of twice the cost on this finite set, including the norm scale. Starting with $v_{-1}=v_0$ equal to that seed, the recurrence is

$$
 v_{s+1,i}=2v_{s,i}-v_{s-1,i}+
 \operatorname{trunc}\left(
 \frac{aD_i v_{s,i}-2(Kv_s)_i}{16D_i}\right),
$$

where truncation is toward zero. Use $a=4$ and 64 steps for two marks, or $a=3$ and 75 steps for three. The recurrence only proposes a vector. No claim about its convergence or optimality enters the proof.

## Restoring common translations

Write $v_i$ now for a whole proposed packet in orientation $i$. For the three orientations define the norm and doubled-cost matrices as trigonometric polynomials, with coefficients

$$
 D_{ij}(d)=6^3\langle T_d v_j,v_i\rangle,\qquad
 N_{ij}(d)=6^3\langle T_d v_j,2H v_i\rangle .
$$

All coefficients are real. Use characters $e^{ik\cdot d}$ throughout. The opposite convention simply replaces $k$ by $-k$. These are the same matrices obtained by taking growing common-translation windows and dividing by their area. `cross` tests every possible displacement by locating each edge of orientation $j$ in the output word, translating the edge base to zero, and looking up the resulting word. This accounts for interference between straight triples and between orientations. The lower triangle follows by Hermitian symmetry.

For a single horizontal packet the only possible displacements are $0,\pm d_0$. The checker confirms this and equality of opposite coefficients. Its quotient is

$$
 \frac{N_0+2N_1\cos k_x}{2(D_0+2D_1\cos k_x)} .
$$

Here the subscripts abbreviate the displacements $0,d_0$ in the horizontal diagonal entry. Positivity of the denominator and the desired strict upper inequality after cross multiplication are affine in $\cos k_x$. It suffices to test both endpoints.

## Three independent trial directions at each momentum

For the requested bound $p/10^9$ form $F=10^9N-2pD$. Take $c>0$ to be the negative constant Fourier coefficient of the $(0,1)$ entry of $F$. Define vectors $w_b$ by $(w_b)_j=e^{-ik\cdot s_{bj}}$ using

$$
 s_0=((0,0),(0,0),(1,0)),\qquad
 s_1=((0,0),(1,-1),(1,-1)).
$$

Set $G=w_0w_0^*+w_1w_1^*$ and $R=F+cG$. Thus the contribution of each term in $G_{ij}$ is at displacement $s_{bj}-s_{bi}$. These shifts collect the large cross terms from the two orientations of a triangle.

For each row of $R$, keep the constant diagonal coefficient with its sign and add absolute values of all remaining coefficients in that row. The maximum of these three integers bounds $\lambda_{\max}(R(k))$ for every $k$ by the triangle inequality and Hermitian diagonal dominance. `certify` checks two inequalities.

- At $p=542169000$ all three row bounds are negative. Since $G$ is positive semidefinite, $F$ is strictly negative definite. In particular the three packet vectors are linearly independent, as a dependence would give a null direction of $F$. The full span lies strictly below $0.542169$ in Rayleigh quotient.
- At $p=541753000$ all three row bounds are below $3c$. The positive matrix $G$ has trace six and rank at most two, so its largest eigenvalue is at least three. On a corresponding unit eigenvector $F$ is strictly negative. This gives a first variational level below $0.541753$.

The integer row slacks are printed separately. These arguments hold at the same momenta as the separated comparison.

## Off-axis test

A second calculation uses one translation representative of each connected support through three marks, anchored at its lexicographically first site. Every connected triple is a center with two distinct neighbors. The resulting 15 supports give 161,324 words. Use the same three-mark recurrence with the seed on all three nearest-neighbor pair orientations. For its proposal, reanchor outputs and set all phases equal to one. For the proof, keep every displacement $d=(x,y)$ removed during reanchoring. This gives the doubled-cost coefficients $U_d=U_{-d}$ and the constant squared norm $D>0$.

At $|k_x|\le 1/500$ and $|k_y|\le 4/500$,

$$
 \frac{\sum_d U_d \cos(k\cdot d)}{2D}
 \le \frac{500000\sum_d U_d+\sum_{U_d<0}|U_d|(|x|+4|y|)^2}
 {1000000D}<0.5406191 .
$$

Here $\cos s\ge1-s^2/2$ controls negative coefficients. The zero-momentum value is below $0.5406132$. The off-axis phases of the expanded packet correspond to $k_x=2\arctan(1/1024)$ and $k_y=2\arctan(1/256)$, both inside the box.

The integer calculations use the bound $10^{11}$ on each generated coefficient and $D_i\le12^3$. Individual local dot products have absolute value at most 108. The sum of six same-mode terms has absolute value at most 648 before spectator multiplication. Products are promoted to signed 128-bit integers before involving large amplitudes. The main accumulations use checked addition and the build enables signed overflow trapping.
