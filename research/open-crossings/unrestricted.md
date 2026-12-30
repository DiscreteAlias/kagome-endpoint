# Why the seam estimate alone cannot remove the charge rule

With [either outer column free to disappear](README.md), can one drop the remaining charge rule using just the triangles on the seam? Even the natural enlargement $0\le l\le h$ has
$$
 \inf H_{\rm seam}=0
$$
on the union over mark caps at span three. This is an obstruction to that proof. The other triangles are essential for the physical energy.

Take $n=2m$ horizontal seam edges far apart vertically, between columns 1 and 2. At each take one particle with amplitudes

* $1$ on the bridge,
* $(-1,-2,1)/3$ on sites $(0,1,5)$ of its left ring,
* $(-1,-2,1)/3$ on sites $(3,4,2)$ of its right ring.

Each ring part is orthogonal to the alternating reference. The two facing sums are both $-1$. Each other direction touching the seam at the same ring has facing sum zero. Hence on the unprojected product the bridge and ring removals cancel on both ends. All unused centers keep their alternating reference rings, except for adding $m+1$ particles above reference on **each** outside column, using as many rings as needed. Replacing $2n$ reference particles by $n$ particles on the selected triples and adding $2m+2$ gives charge two. The untouched alternating modes give zero on the other seam triangles. There is no double occupation of a triangle on this seam.

Each of the $n$ choices contributes probabilities $3/7,2/7,2/7$ for bridge, left ring, right ring. If $a,b$ particles lie on the selected left and right rings, then $h=n-a-b$ and $l=m-a$. Project to $a,b\le m$ and $a+b<n$. This retains $h\ge1$ and $0\le l\le h$. The mark count is finite for each $m$. The projection retains complete ring parts, so their orthogonality to the reference and cancellation on the other facing direction are unchanged.

Scale the squared norm by $7^n$ for the normalized input. The projected norm is
$$
 7^n-2\sum_{j=m+1}^n\binom nj 2^j5^{n-j}-\binom nm 2^n .
$$
For a fixed left triangle on a selected edge, the two removal paths cancel except where the counts on the **other** $n-1$ choices have either $a=m$ or $(a,b)=(m-1,m)$. Only bridge removal survives on these boundaries. The right triangles give the same total, canceling the factor $1/2$ in the energy. The scaled numerator is therefore
$$
 3n\binom{n-1}{m}\left(2^m5^{m-1}+2^{n-1}\right).
$$
The quotient tends to zero. For example bound each binomial coefficient by $2^n$, and in the excluded tail use $2^j5^{n-j}\le10^{n/2}$. Then $2\sqrt{10}<7$ controls both errors even with the polynomial prefactors.

For $n=6$ the quotient is $4640/11369$ and for $n=14$ it is $16081601536/71805442057<0.224$. The latter is already below the two-packet comparison at zero momentum for the seam terms alone. These patterns also work in any common translation fiber by keeping the same fixed outer occupation pattern. None of the seam terms can move it. [Arithmetic checks](unrestricted.py) reproduce the examples.
