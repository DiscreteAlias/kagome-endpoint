# Corrected one-excess packets at the Heisenberg point

For the spin-$1/2$ nearest-neighbor kagome model with transverse exchange one and $\Delta=1$, the corrected mobile trial gives

$$
 E_L(1,1)\le U=\frac{554530308640414106860}{4354528122459928705173}
 \simeq 0.12734567168833734
 \qquad\text{for every } L=3(n+3),\quad n\ge 0 .
$$

Here $E_L(1,1)$ is the infimum of the saturation cost at exactly $V/9+1$ down spins on the square torus with $V=3L^2$ spins. Taking the limit by [`fixed_excess_rate`](../../physics/Kagome/Endpoint/TwoSided.lean) and using the width inequality in [`mobile_upper`](../../physics/MobileProof.lean) gives

$$
 W(1)\le\varepsilon(1,1)\le U
 <\frac{36264323207558}{284487583090485}<\frac{51}{400}.
$$

**Verification status.** The corrected trials and these new periodic calculations are computer-assisted research outside Lean. The [v0.2.0 results](../../PROOFS.md) supply the width comparison and convergence theorem. Their Lean certificates cover the original trials. The equality of the bulk width with the one-excess limit remains open.

## Reproduce

From the repository root run

```sh
bash research/corrected-packets/run.sh
```

Use Bash, GNU `sha256sum`, `gzip`, `cmp`, Python 3 with assertions enabled, and GNU `g++` supporting C++17 and `__int128`. The script verifies the hashes of the [triangle](../../data/triangle.txt.gz) and [mobile](../../data/mobile.txt.gz) inputs, generates the corrections in a temporary directory and compares two plane contractions with the saved tables. The checker compares the original displacements against the five columns in the released contraction records. It then checks the four periodic quotients, the signed norm contributions and both corrected fractions exactly. Decimal output is for display.

| Trial | Original rows | Nonzero corrections | Corrected rows | Original quotient | Corrected quotient |
|---|---:|---:|---:|---:|---:|
| [Triangle](triangle.table) | 10,026 | 27,418 | 28,110 | $444281162/2700549781$ | $18422775382753/117073330433277$ |
| [Mobile](mobile.table) | 600,000 | 583,474 | 1,025,445 | $36264323207558/284487583090485$ | $554530308640414106860/4354528122459928705173$ |

The correction counts include changes to existing coefficients. The corrected row counts are taken after adding coefficients on the same word and discarding zeros.

## Geometry and the trial state

Use the coordinates of [`RingGeometry.lean`](../../physics/Kagome/Endpoint/RingGeometry.lean) and the row conventions of [`Contraction.lean`](../../Kagome/Certificate/Contraction.lean). A coarse site $(x,y)$ has fine center
$$
 B(x,y)=(x-y,x+2y).
$$
The positive coarse bridge directions are $(1,0),(0,1),(-1,1)$. The other three are their negatives in the same order. A bridge has one positive base and direction. It faces side $s$ of that base and side $s+3$ at the other endpoint.

Modulo $L$ the image $G_L$ of $B$ is exactly the subgroup of fine points $(a,b)$ with $a-b=0\bmod 3$. For the reverse inclusion take integer representatives, set $y=(b-a)/3$ and $x=a+y$. Thus $g=|G_L|=L^2/3=V/9$. Translations in the trial run over this subgroup once.

The coordinate formulas also give a partition on the torus. Color an anchor $(a,b)$ by $a-b\bmod 3$. For each of the east, north and diagonal spin types, the two corresponding ring sites and the one positive bridge have three different anchor colors. Likewise the three faces of each triangle orientation at a center have three different anchor colors. Translating the offsets over $G_L$ therefore covers each spin and each triangle exactly once. The [side identity](../../physics/Kagome/Endpoint/RingGeometryCost.lean) uses two consecutive ring sites and their facing bridge. These offset identities persist after reduction modulo $L$.

An unspecified ring is in the unnormalized alternating one-particle state $(1,-1,1,-1,1,-1)$ of squared norm six. Unspecified bridges are empty. A word $w$ replaces ring factors with orthogonal modes and specifies occupied bridges. Its excess is the sum of the ring particle counts minus one per replaced ring, plus the number of occupied bridges. Every retained word has excess one. For corrected coefficients $a_w$, use the coherent state

$$
 \Psi_L=\sum_w a_w\sum_{t\in G_L} T_t|w\rangle .
$$

It is in the required sector whenever the words embed, and the positive norm calculation below shows it is nonzero.

## Constructing the correction

Let $m_w=6^{6-r}\prod_{i=1}^r W_i$ for a word with $r$ replaced rings of squared norms $W_i$. Write $c_w$ for the original integer coefficient, extended by zero. The plane contraction gives the original norm sum $D_0=\sum_w m_wc_w^2$ and the corresponding numerator $N_0$ for twice the cost, including all relative displacements. Let $v_w$ be the sum of the incoming matrix elements of twice the cost multiplied by the original coefficients, in the same normalization. [`packet.cpp`](packet.cpp) accumulates these while applying the local triangles and translating each output to its canonical first token. On words of at most four tokens it sets

$$
 d_w=\left\lfloor 64\left(\frac{N_0}{D_0}c_w-\frac{v_w}{m_w}\right)+\frac12\right\rfloor .
$$

Take $d_w=0$ on the other words and $a_w=k c_w+d_w$, with $k=294$ for triangle and $611$ for mobile. This prescription selects the trial. The upper bound requires only the final coefficients and their independently evaluated Rayleigh quotient.

## Contraction and normalization

At $\Delta=1$ the local matrix for twice the cost has diagonal $j^2$ at triangle occupation $j$ and unit exchanges of an occupied and an empty site. The six triangles at a center form its star. A star annihilates a reference ring with empty incident bridges by cancellation of the two adjacent amplitudes. Its active centers are therefore among the changed ring sites and the two endpoints of each occupied bridge. Use this whole set, without repetitions, and denote its size by $m$ for the given word.

[`packet.cpp`](packet.cpp) evaluates the plane numerator by scattering the local transitions and matching complete output words. [`regroup.cpp`](regroup.cpp) instead groups by the entire state outside the star. It uses $Q^*Q+j(j-1)I$ for the triangle matrix on the $j$-particle space, where $Q$ sums the three hard-core lowering operators. The displacement sums must agree separately. Their sum is $N$, and the plane quotient is $N/(2D)$ with $D=\sum_w m_w a_w^2$.

[`periodic.cpp`](periodic.cpp) recomputes both sums directly on the quotient. For a fixed acting center, every active center of each word supplies one translation placing it there. The external key consists of all remaining ring and bridge tokens at their relative fine positions modulo $L$. The local key contains the ring label and all six incident bridge bits. Only equal external keys can pair. Within a group sum **all ordered pairs** with their signed coefficients, including coincident translates. For the numerator multiply by the local star matrix entry and the external weight $6^{5-r'}\prod W_i$ over the $r'$ changed external rings.

For the norm also require equal local keys and use the local ring squared norm in place of the star matrix entry. A matching full configuration has the same active set on both sides and occurs at each of its $m$ active centers. Divide each contribution by $m$. The integer field `D720720` clears this division since $720720$ is a multiple of each integer from 1 to 16, and the code checks $1\le m\le16$. This argument allows translation stabilizers. The common factor removed from the physical squared norm and the expectation of twice the cost is $g\,6^{g-6}$. The finite quotient is therefore $N/(2D)$ when the two recorded integers are $N$ and $720720D$.

### Coincident translates on the smallest torus

Distinct plane words can give the same configuration on a torus. For example, translate two mobile words to place their label 17 at the origin. Their label 2 then sits at fine coordinates $(1,4)$ and $(1,-5)$ respectively. The positions agree modulo 9. Their coefficients are $2368$ and $-2240$, so their amplitudes must be added before taking the squared norm.

Each word has trivial translation stabilizer. Indeed a nonidentity translation of order $h$ would partition its changed rings and occupied bridges into orbits of length $h$ with constant integer excess on each orbit. That would make the total excess of one divisible by $h>1$.

The field `pairs` counts unordered pairs of distinct words that coincide up to translation. For each match, the code divides the count by $m$ as in the norm calculation. The fields `positive` and `negative` sum the two signs of the off-diagonal norm terms, counting both orders, in units of $D$. At $L=9$ the mobile trial has **146 pairs** contributing $+44{,}260{,}595{,}859{,}456$ and $-44{,}260{,}595{,}859{,}456$ in total. The two numbers cancel exactly. The checker verifies them separately and requires zero coincident pairs in the other seven cases.

## Why the four periodic checks suffice

The coordinate diameter of each corrected word, including **both** endpoints of each occupied bridge, is at most four for triangle and eight for mobile. Thus each individual word embeds for $L\ge9$. Comparing two words requires a second bound. Relative to the acting point, each token base and bridge endpoint has both fine coordinates in $[-8,8]$. Differences between corresponding coordinates in two records can reach 16. For $L>16$ equality modulo $L$ is equivalent to ordinary equality on this range. Consequently the local and external groupings and the count $m$ are independent of $L$ throughout that tail. Integer equality of the fine coordinates is equivalent to equality in the coarse lattice because $B$ is injective over the integers.

The [triangle](triangle.periodic) and [mobile](mobile.periodic) records cover the remaining compatible sides $9,12,15$ directly and use $18$ as a representative of the tail. [`check.py`](check.py) requires zero skipped words, the correct row count, the diameter bound and equality of both integer sums with the plane totals at each side. Rayleigh's principle gives the claimed upper bound for every compatible torus.
