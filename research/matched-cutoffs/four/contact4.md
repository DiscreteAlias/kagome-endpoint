# Four-mark contact trial at excess two

The cutoff is **four marked centers in total**. Let $E_4(k)$ be the bottom of the two-excess fiber at common translation momentum $k$ with this cutoff. The following strict upper bounds include all local transitions between trial words.

Set $q=k_x^2+k_y^2-k_xk_y$. The global bound is

$$
 E_4(k)<0.416608+0.051508 q.
$$

| Momentum region | Strict upper bound for $E_4(k)$ |
|---|---:|
| Zero | 0.416608 |
| $q\le0.000051$ | 0.416611 |
| $q\le0.000084$ | 0.416613 |
| $q\le0.0075$ | 0.417000 |
| $q\le0.026$ | 0.417948 |
| $q\le0.027$ | 0.418000 |
| $q\le0.25$ | 0.429485 |

The [expanded packet](../../expanded-packet/README.md) phases correspond to $k_x=2\arctan(1/1024)$, $k_y=2\arctan(1/256)$. Using $x-x^3/3\le\arctan x\le x$ for $x\ge0$ gives $0.00195<k_x<0.00196$ and $0.00781<k_y<0.00782$, hence $q<0.000051$. The larger ellipse $q\le0.000084$ contains the whole box $\lvert k_x\rvert\le0.002,\ \lvert k_y\rvert\le0.008$.

These bounds concern the interacting energy. A binding comparison requires a separated lower bound with the same total cutoff. No assertion about the gap at unlimited cutoff follows from this trial.

## Reproduce

Run from this directory using GNU C++17 on a 64-bit Linux system with signed 128-bit integer support. The executable constructs the entire vector internally and tests the final inequalities on integers. Its decimal output is for readability. This is a computational proof outside Lean.

```sh
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
g++ -O3 -std=c++17 -ftrapv -D_GLIBCXX_ASSERTIONS contact4.cpp -o "$tmp/contact4"
"$tmp/contact4"
```

## Physical words and supports

Use the [ring and bridge conventions](../contact.md#matrix-elements) of the smaller contact trials. Take all connected four-center supports and all their nonempty subsets, including the disconnected ones, up to translations. The verifier generates the connected shapes by adding neighboring sites and then closes under deletion. It groups them by rotations and reflections of the triangular lattice and stores one representative per group. For each representative $S$ of size $m$, enumerate every subset of its internal bridges and every choice of ring modes satisfying the following two conditions.

1. There are $m+2$ particles in the marked rings and occupied bridges, counting each bridge once.
2. Every marked center either has an occupied incident bridge or carries a nonreference ring.

| Marks | Support representatives | Word coefficients |
|---|---:|---:|
| 1 | 1 | 20 |
| 2 | 5 | 2,495 |
| 3 | 8 | 92,617 |
| 4 | 7 | 1,950,493 |

Each ring mode $A_j$ is divided by $\sqrt 6$. Write $W_j$ for the unscaled squared norm. For a word $i$ the squared norm multiplied by $6^4$ is $B_i=6^{4-m}\prod W_{j}$. The alternating reference has $W_0=6$. Store occupied bridge bits at both ends. The code uses axial directions $(1,0),(0,1),(-1,1)$ and their negatives in order.

For twice the cost, a triangle with $n$ particles has diagonal $n^2$ and unit exchanges of unlike sites. The routine `init` computes the local matrix in the orthogonal ring basis. For each actor $z$, multiply its unscaled dot product by $B_i/W_{j_z}$ to obtain the physical matrix element $K_{ib}$ scaled by $6^4$. This spectator weight also applies if a reference appears or disappears at a neighboring center. The local action annihilates a reference ring with empty facing bridge. The actor stays marked and only the opposite endpoint can change mark status. Hence there are only direct terms on a fixed support and couplings between nested supports differing by one mark.

## Lifting to all orientations

Use $g=R^a F^b$ with $R(x,y)=(-y,x+y)$ and $F(x,y)=(x+y,-y)$. The side index $d$ goes to $a+(-1)^b d$, and the ring-site index $j$ goes to $a+b+(-1)^b j$, modulo six. This sends the ring pair $(d,d+1)$ of a triangle to the ring pair of the transformed triangle, possibly exchanging its ends.

The bare permutation $P_g$ on a ring acts on the alternating reference by $\chi(g)=(-1)^{a+b}$. Multiplying by this sign on every ring makes the unmarked background invariant. We use the following action on words of size $m$, including the transformed positions and bridge masks.

$$
 U_{g,m}=\chi(g)^{m+1} P_g^{\otimes m}.
$$

The extra common factor $\chi(g)$ cancels between the two arguments of each matrix element. This choice preserves the physical action even across a change in the number of marks.

For each representative $S$, let $o_S$ be the number of distinct orientations modulo translations and let $G_S$ be its stabilizer modulo translations. Thus $o_S\,\lvert G_S\rvert=12$. On $m\le3$, project to the invariant subspace by averaging $U_{g,m}$ over $G_S$ and reanchoring each image at its first site. Denote the combined projector by $P$, using the identity at $m=4$. The final trial satisfies $Pv=v$ exactly. To lift a representative to a distinct orientation, choose one $g$ giving that orientation and use $U_{g,m}v_S$. On the lower layers the result is independent of the choice. The four-mark amplitudes need not be invariant under their stabilizers. Copies on distinct four-mark supports have no direct transitions between them.

## Integer forms and trial

For a physical output word $b$ on an oriented lower support, write its amplitude as $\sum_j L_{bj}v_j$ in terms of the lower representative. The ring change matrix has entries

$$
 T_g[r,j]=\frac{\langle A_r,P_g A_j\rangle}{W_r}.
$$

The code checks that $2T_g$ is integral. The routine `rotate_back` reverses positions and masks, then combines the ring entries and the sign in $U_{g,m}$. It returns $8L_{bj}$, integral for at most three lower marks.

Compute the norm $D=\sum_i D_i v_i^2$ and twice the energy numerator $N=v^{\mathsf{T}} C v$, both including the common scale $8\cdot6^4$. The entries at zero momentum are as follows.

- Each norm weight is $D_i=8o_S B_i$.
- Direct entries are $8o_S K_{ij}$.
- For a transition from $i$ to a smaller physical word $b$, add $o_S K_{ib}(8L_{bj})$ to $C_{ij}$ and its transpose. Here $S$ is the larger support.

In the last formula it suffices to act on the larger representative and multiply by $o_S$. In each of its other orientations, undo the transformation on both sides of the coupling. The larger vector returns to the representative and the lower vector agrees exactly by stabilizer invariance. Every transition between sizes is evaluated only from the larger side. The routine `build` stores direct upper triangles and the cross terms once, with their transpose included during multiplication.

For the proposal, take $u_{-1}=u_0$ with coefficient 32768 on each of the one-ring three-particle masks 21 and 42 and zero elsewhere. For 95 steps compute

$$
 y_i=2u_{s,i}-u_{s-1,i}+
 \operatorname{trunc}\left(\frac{D_i u_{s,i}-(Cu_s)_i}{9D_i}\right),
 \qquad u_{s+1}=\operatorname{trunc}(Py).
$$

Truncation is toward zero in each coefficient. Finally let $v=96Pu_{95}$, integral since $8\lvert G_S\rvert$ divides 96. The verifier checks the exact invariance of the lower layers. Only the final quotient matters, so there is no convergence hypothesis.

## Momentum bound

For a support $S$ at its actual lattice position multiply its amplitude by $\exp(ik\cdot\bar S)$, where $\bar S$ is its arithmetic mean. Under common translation by $d$, this adds the required phase $\exp(ik\cdot d)$. Norms and direct contributions are unchanged. Each real cross contribution, including its transpose, acquires a cosine with argument $k\cdot(\bar S-\bar S')$ for the actual nested supports $S'\subset S$.

At fixed $k$ take the twelve trials obtained by first applying each lattice symmetry to the zero-momentum vector and then imposing these same phases at $k$. All have equal norm. At least one quotient is no larger than their average. For a displacement $d=(x,y)$ in axial coordinates,

$$
 \frac{1}{12}\sum_g(k\cdot g d)^2=
 \frac{2}{3}(k_x^2+k_y^2-k_xk_y)(x^2+xy+y^2).
$$

Set $q=k_x^2+k_y^2-k_xk_y$ and $h=144(x^2+xy+y^2)$ for $d=\bar S-\bar S'$. The verifier works with the integral coordinates $12d$ and checks that every displacement with a given $h$ belongs to one symmetry orbit. Thus the averaged cosine is identical within each group. By $1-s^2/2\le\cos s\le1$, it lies between $1-qh/432$ and 1. This also explains why all copies of a larger representative can be counted together for the averaged bound.

Let $A_h$ be the signed sum of doubled-cost cross contributions at zero momentum in group $h$, including transposes. Defining $B=\sum_h h\max(0,-A_h)$ gives

$$
 E_4(k)\le\frac{N+qB/432}{2D}.
$$

The [replay output](replay.log) gives

```text
D =   40337521966488012980502528
N =   33609868654190517168242688
B = 1795112890524837609422192640
```

The global linear bound follows from $N/(2D)<0.416608$ and $B/(864D)<0.051508$. For each table entry $q\le r/10^6$ the verifier checks $D>0$ and

$$
 432000000N+rB < 864pD,
$$

which proves $E_4(k)<p/10^6$. The iteration checks $\lvert u_{s,i}\rvert\le 2\cdot10^9$, the absolute row sums of $C$ below $2\cdot10^9$, and $D_i<2\cdot10^7$. The corresponding integer matrix-vector product and update therefore fit in signed 64-bit arithmetic. Products in the final contractions use signed 128-bit arithmetic with checked accumulation. The build enables overflow traps and standard-library assertions.
