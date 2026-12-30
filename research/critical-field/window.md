# A field interval with intermediate magnetization

Here the exchange is one and $M$ denotes magnetization as a fraction of saturation. The [packet checks](../expanded-packet/README.md) and the [local overlap inequality](overlap.md) imply the following strict bounds, including the endpoints of the stated field interval. They apply to **every** ground state on the compatible square tori $L=9,12,15,\ldots$ and hence to all their limiting magnetizations.

$$
2.867\le h\le 2.873 \quad\Longrightarrow\quad
\frac59+\frac{1}{4000}< M <\frac79-\frac{1}{150000000}.
$$

The second margin is conservative. In the thermodynamic limit it can be increased to $1/40000000$. The bounds leave room for additional plateaus, changing magnetization or both.

## Separation from five ninths

Set $\mu=3-h$, $x=\langle R\rangle/V$ and $M=7/9-2x$. The overlap inequality uses $h_0=0.98$, $u=0.126405$, $\tau=2.849386$ and gives

$$
(1+\tau u)\langle R\rangle\le h_0V/9+\tau\langle H\rangle.
$$

To check the size condition, every fine-lattice endpoint of a spin in a neighboring pair of stars lies within one coordinate step of one of their two fine centers. The combined spans in each fine coordinate are at most three. Thus projection modulo $L\ge9$ identifies no vertices of that patch and the same local inequality applies. Comparison with the crystal yields $\langle H\rangle\le\mu\langle R\rangle$. Consequently $x\le h_0/[9(1+\tau(u-\mu))]$ throughout the stated interval. Taking $\mu=0.133$ on the right gives the first margin. More generally the constraint excludes $M\le5/9$ whenever $\mu<u+(1-h_0)/\tau=38017663733/284938600000$.

## Separation from seven ninths

Let $\phi$ be the expanded one-excess packet at anchor zero. Form a compact plane trial

$$
\Psi=\sum_{j,k=1}^{119} w_jw_k T_{(j,k)}\phi,\qquad w_j=j(120-j).
$$

All marked centers lie within 12 in each coordinate of their anchor by the [packet geometry check](../expanded-packet/group.cpp), hence inside a $b\times b$ box with $b=143$. Include all ring sites and internal bridges, with the crystal on unused centers. For $g(d)=\sum_j w_j w_{j+d}$, extending weights by zero, its cost is

$$
E=\frac{\sum_{a,c,d}N_{ac}(d)g(d_1)g(d_2)}{2g(0)^2\sum_a D_a}<0.126675,
$$

using the translated contractions and orthogonality of distinct anchors. The packet lives in the box's sector $r=1$. Therefore the [pressure formula](pressure.md) gives $p(\mu)\ge(\mu-E)/(9b^2)$. Since $H\ge0$, every ground state has $x\ge p_L(\mu)/\mu$. In the limit, using $\mu\ge0.127$, this gives $x>1/80000000$.

For finite tori with $L\ge3b$, the box embeds at every coarse translate. Its fine coordinate spans are at most $2(b-1)$ and $3(b-1)$, and even a neighboring coarse step changes each fine coordinate by at most two. Thus periodic identification gives no extra internal edge. Greedily select disjoint boxes. Each chosen box excludes at most $(2b-1)^2$ possible origins including itself by the difference set of two coarse squares. From $V/9$ origins we obtain at least $V/[9(2b-1)^2]$ disjoint copies. Tensor the trials with the crystal on remaining centers, leaving every bridge between boxes empty. Each copy contributes exactly $E-\mu$ to the relative energy. This gives $x\ge(\mu-E)/[9\mu(2b-1)^2]>1/300000000$.

For $9\le L<3b$ use the periodic packet bound $E_L(1,1)<u$ and $V<27b^2$. Then $x>(\mu-u)/(27\mu b^2)>1/300000000$. All arguments apply to mixed states and degenerate ground spaces. Run `python3 -B window.py` in this directory for the exact fractions. The [arithmetic check](window.py) uses the saved packet table, whose regeneration is described in the packet instructions above.
