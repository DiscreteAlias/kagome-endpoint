# An attractive contact term and a lower bound for two dressed packets

At the Heisenberg point we can put the two [2,475,348-row packets](../dressed-packets/README.md) in the **same** plane, allow contact across a moving cut and optimize the amplitudes for *all* relative positions. In the compression defined below, the energy infimum is the separated value $\lambda$, where
$$
 0.25218456160913 < \lambda < 0.25218456160914.
$$
The contact correction to the diagonal can be attractive. Its most negative value in units of $H$ lies between $-0.032366939$ and $-0.032366938$. The restrictions on motion cost more than this attraction saves. More precisely the projected Hamiltonian satisfies
$$
 H_{\rm mid}\ \succeq\ \lambda I + \tfrac13 P_{d\le4} + 32 V_- . \tag{1}
$$
Here $d$ is twice the signed longitudinal separation of the two charge centers, $P$ selects the indicated packet columns, and $V_-$ is the positive magnitude of the negative part of the contact correction defined below. The lower bound holds in every total-momentum fiber. Equality of the bottom with $\lambda$ is asserted at zero total momentum and after minimizing over momentum. At nonzero momentum the separated bottom in that fiber can be higher.

The comparison includes a small improvement of the one-packet bound, since $e_1\le\lambda/2<0.12609228080457$ by optimizing four parity weights. Hence no superposition in this compression goes below $2e_1$. This is a restriction on a trial family. It leaves open binding when the packet clouds are allowed to interpenetrate, exchange excess across the cut, or deform in additional ways. In particular, (1) gives no lower bound on the whole charge-two sector.

## Reproduction

From the repository root run

```sh
bash research/pair-response/run.sh quick
bash research/pair-response/run.sh
```

The first command checks [the compressed contractions](data) and reruns the [inequalities](verify.py) with Python 3.10 or newer and assertions enabled. [Reference output](replay.log). The second regenerates the dressed rows and contracts them twice. It requires 64-bit Linux, Bash, xz, GNU coreutils, sed, cmp, and GNU C++17 with signed 128-bit integers, overflow traps and the signed overflow sanitizer. Allow 3 GiB RAM, 300 MiB of scratch space and several CPU minutes. A previously decoded and dressed stream can be supplied via `WAVE` using an absolute filename. Its SHA-256 digest is checked in either case. This computer-assisted calculation is outside Lean.

## The packet columns

Use the [orthogonal word basis](../expanded-packet/README.md#trial-and-normalization), the unmodified amplitudes of the dressed stream and its seven mark multipliers. A token is a changed ring or occupied bridge. Give a ring at $z$ the position $m=2z$ and charge $q=n_z-1$, a bridge from $z$ to $z+e$ the position $m=2z+e$ and charge $q=1$. The six directions $e$ are in the order
$$
 (1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1).
$$
The ring coordinates $z$ and lattice translations $a$ are ordinary coarse coordinates. Token positions and charge centers use doubled coordinates. A charge-one word has signed center $s=\sum q m$. Translation by $a$ adds $2a$ to $s$. Group the translates by the exact center $s$. Each group contains one translate of every row of parity $p=2(s_x\bmod 2)+(s_y\bmod 2)$. The unrestricted groups are orthogonal. A triangle either keeps the signed center fixed or shifts it by one of the six directions. This follows from conservation of particle number on the triangle.

For two centers $s,t$ put $d=t_x-s_x$, $y=t_y-s_y$, and $T=s_x+t_x$. Form the product of the two groups, keeping a summand exactly when
$$
 \text{all left tokens have } 2m_x<T,
 \qquad
 \text{all right tokens have } 2m_x>T . \tag{2}
$$
Join the tokens into a physical word. Both groups can mark the same ring center, since a neighboring bridge marks its endpoints. A ring token and the bridge token on its triangle are distinct slots. No slot can occur twice. The total first moment $\sum q m_x$ of the joined word recovers $T$, so (2) recovers the two words uniquely. This proves orthogonality of distinct columns and factorization of the norm. Signed centers can lie outside a word's support, and negative $d$ is included. Zero columns are omitted.

Take the closed span with arbitrary complex amplitudes on the two centers, including the four parities on each side. There are at most fourteen marks. The Hamiltonian on this compression is bounded by the [finite-mark estimate](../expanded-packet/README.md#why-the-previous-threshold-fails-by-nine-marks). The internal amplitudes within a parity column are fixed apart from (2). For all sufficiently large $d$, no rows are removed.

## Why the interaction is explicit

One triangle changes $T$ by at most one. Every spectator token present at both ends keeps its assignment in (2), since an integer $2m_x$ cannot lie strictly between two such values of $T$. For an exchange between a ring and a bridge, the changes of charge at the two slots are $+1,-1$. If a slot has a token at both ends its assignment is fixed, and if it has a token at only one end use that assignment. Conservation of the charge on each side forces both changes to be on the same side. Thus a surviving exchange of this type is already accounted for by the independent Hamiltonians subject to (2).

When bridge occupation is unchanged, write $n$ for the sum of occupancies of the two ring sites of the triangle and $b$ for bridge occupation. In $2H$ the diagonal is $(n+b)^2$ and the exchange on the ring is independent of $b$. A reference ring has mean $n=1/3$ and costs zero on that triangle at $b=0$. With a ring on one side and an occupied bridge on the other, subtracting the independent costs leaves exactly
$$
 2 b (n-1/3). \tag{3}
$$
This identity includes transitions to and from the reference ring of charge zero. The triangular exchange that would transfer charge between sides is excluded by (2). Those are all possibilities. In particular no corrections from motions of the cut are dropped. The untouched packet must pass (2) both before and after the move.

Term (3) preserves both signed centers, hence projects onto a diagonal $2V$ in the orthogonal column basis. If the ring is in the left group, its position and the bridge position must have first coordinates $(T-1)/2$ and $(T+1)/2$ respectively. The opposite case reverses these. Both require odd $d$. The most negative $V$ occurs at left parity 3, right parity 1, $d=1,y=0$. For this column alone, the independent diagonal is about $3.46632808$, and the physical diagonal including (3) is about $3.43396114$. Comparing to $\lambda$ requires keeping the hopping between columns. A positive correction exceeding $0.2$ also occurs.

## The contraction tables

The integer [data](data) use the one-packet scale $6^6$ for the norm and $2H$, with the dressed mark weights applied by [compress.py](compress.py). For a left word let $r=\max(m_x-s_x)$, and for a right word let $r=\max(s_x-m_x)$, using $s$ here for that word's own center. Write $i=0,1$ for left and right and $\sigma=2i-1$. Absent entries are zero.

* `D i p k z` sums squared norms for parity $p$ and $k=2r$. Sum over $k<d$ to get $D_i(p,d)$.
* `N i p e k z` sums the doubled energy for steps from parity $p$ by direction $e$, with index 6 for the zero step. For source and target extents $r,r'$ the key is $k=\max(2r,2r'-\sigma e_x)$. Sum over $k<d$ to get $N_i(p,e,d)$. This enforces (2) at both ends because $d'=d+\sigma e_x$.
* `C i p r e u z` with $e<6$ sums matrix elements of $3n-1$ for a ring on the extreme column at extent $r$, facing out in direction $e$. Use the larger extent of the two words. The index $u$ is the second coordinate of the facing bridge relative to the packet center. With direction $6+e$ the entries instead sum squared norms with an occupied extreme bridge facing a ring on the opposite side, where $e$ still points **from ring to bridge**. In both cases the operator acts in a single packet group.

For odd $d=2r+1$, multiply each ring entry on side $i$ by the matching bridge entry on side $1-i$, with respective second coordinates $u,v$. Require $y=(1-2i)(u-v)$. The first coordinates then match by construction. The sum multiplied by two is $6D_0D_1 V$ by (3). [midpoint.py](midpoint.py) computes these products for both orientations. It compares all transverse shifts, including the zero interaction at infinity.

[contract.cpp](contract.cpp) acts on each triangle and reanchors the candidate row. For the density it acts on one ring, doubling the contribution to a reference ring to include the reverse direction. [stars.cpp](stars.cpp) independently groups by the exterior of each ring and its six incident bridges, using the local Gram matrix from the [earlier grouped contraction](../expanded-packet/group.cpp). For the density an entirely unmarked star can also contribute on one end, so it additionally looks up the exterior alone. Each algorithm uses signed 128-bit accumulations by mark counts and checks overflow. Python applies the two mark weights and sums using arbitrary precision.

## Separated threshold and infinite comparison

At $d\ge22$ the two norm and energy tables have stabilized and the contact correction vanishes. Write $D(p)$ and $N(p,e)$ for the common limits on both sides. Let $p\oplus e$ denote addition of the step to the parity bits modulo two. Define
$$
 A_{pa}=\sum_{e:\,p\oplus e=a} N(p,e),\qquad B=\operatorname{diag}(D(p)).
$$
All six directional entries per parity are strictly negative. The lowest eigenvalue $\lambda$ of $A g=\lambda B g$ with $g>0$ is thus the infimum of the compressed one-packet **doubled** energy, including arbitrary phases. Indeed the row comparison below applies with weights $g$. Large zero-momentum translation windows approach equality. Two such packets far apart give physical energy $\lambda$. In the zero-total-momentum fiber one can equivalently use large windows in the relative coordinate, shifted to arbitrarily large positive $d$. The fraction of missed steps goes to zero. Translates of these windows with large gaps are mutually orthogonal with no couplings.

For the bracket on $\lambda$, the checker evaluates the two determinant signs of $A-zB$ and verifies positivity of the principal block on parities 1 through 3 at both endpoints. The block stays positive definite throughout. Its inverse is entrywise nonnegative because its off-diagonals are nonpositive. For example, subtract the block divided by its largest eigenvalue from the identity and sum the geometric series. Normalizing $g_0=1$, the remaining entries solve this block system with a fixed positive right side. They increase with $z$ by the inverse difference identity. Hence the endpoint solves enclose the positive eigenvector at the intervening root. Existence of a positive null vector and the signs of the off-diagonals already certify the lowest root.

For the interacting comparison scale every row by the common factor 3 and work in doubled energy. At parities $p,q$ and separation $d$, put $D_0=D_0(p,d)$ and $D_1=D_1(q,d)$. The scaled norm and independent diagonal are
$$
 n=3 D_0D_1,\qquad
 a=3(N_0(p,6,d)D_1+N_1(q,6,d)D_0).
$$
For a step by the left particle the absolute entry is
$$
 3|N_0(p,e,d)|D_1(q,\min(d,d-e_x)).
$$
The right step has the corresponding factor $D_0(p,\min(d,d+e_x))$. The minimum accounts for the unchanged spectator. The [row builder](midpoint.py) groups the absolute entries by target parities and longitudinal position, retaining multiplicities. Write them as $b_{ij}$, now using $i,j$ for row indices $(p,q,d)$. Using the sum of absolute values covers every transverse amplitude and phase.

For the contact term let $u_i=\min_y(2n_i V_i(y))\le0$. The [checker](verify.py) finds positive weights $x_i$ such that
$$
 \left(a_i+33u_i-n_i(2\lambda+\tfrac23\mathbf 1_{d\le4})\right)x_i
 \ \ge\ \sum_j b_{ij}x_j . \tag{4}
$$
For $d<22$ a floating point solve proposes rational weights. The 236 strict inequalities are then checked with exact arithmetic using the upper endpoints for $\lambda$ and the incoming tail weights. For $d\ge22$ take $x_i=g_p g_q$. In the translation-invariant bulk (4) holds with equality by the one-packet eigenproblem. At $d=22$, the weights at $d=21$ are bounded above by the corresponding $g_p g_q$ using their lower endpoints, so (4) still holds. The finite check starts at $d=-20$, with the first nonzero columns at $d=-8$. It covers all smaller separations because all extents satisfy $|r|\le10$ and the norm tests discard exactly the zero columns.

For each actual edge bound twice the product of absolute amplitudes by the sum of squared amplitudes weighted by $x_j/x_i$ and $x_i/x_j$, respectively. Then (4) bounds the quadratic form even after replacing $V$ by $-33V_-$. Restoring $V$ and passing from doubled energy to physical units gives (1), with the nonnegative part of $V$ discarded. The argument applies first to finite sums and extends by boundedness. The weights are invariant under common translations, so the same edge comparison works with momentum phases. This completes the comparison on an infinite set of relative positions.
