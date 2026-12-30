# A smaller starting radius for the quantum estimate

Use [the definitions](README.md#keeping-the-local-event-visible). This adapts the weighted triangle proof in the [bulk guide](https://github.com/DiscreteAlias/kagome-plateau/blob/134660152fe7447650a9f17acf45048b853a271c/paper/kagome-bulk-guide.tex), retaining quadratic growth on the large square tori.

At dyadic scales $t=32\cdot2^k$ let $G(y,t,u)$ require $b(y)\le u$ and two specified colors passing throughout $B_{t-2}(y)$. Use $u=2t$. Each switch is covered by such an event for some pair. Indeed $t<b(y)\le2t$ for some scale and the neighboring winner passes to distance at least $b(y)-3$ from $y$ by the triangle inequality. A globally passing color would make the winner constant. Add the single extra test $t=32,u=3R$ for ambiguities. If $F_u$ counts $b\le u$ then $F_u\le V(u)(F+Z)$. Follow a shortest path to a failure of the starting winner. A vertex counted by $F$ or a switch is necessary to change that winner or reach its failure.

## Within one event

Monitor the disjoint up faces in $B_a(y)$ where $a=\min(7t/8,\lfloor m/4\rfloor)$ and $m$ is torus side. Each occupied such face in the event has just one flip, on its specified two-color edge. At least $V(a-3)/3$ are occupied. Each up face of $B_{a-3}$ contains one corner of the first color. Each such corner belongs to at most three up faces and needs a separate flip in the monitored region. The ball embeds. Reserve the first occupied up face and let $n$ count the others. Then $n\ge t^2/2$ if $a=7t/8$, and always $n\ge t^2/32$ for nonempty events. Indeed $t\le m$ since diameter is at most $m$ and both colors fail somewhere. The second case only occurs at $t\ge256$.

Group by exterior and the set of occupied monitored faces. There is at most one specified word per group. Keep its reserved face fixed and vary all other occupied faces over the three one-flip choices. The resulting groups are disjoint and lie in $b(y)\le u$. Failures of the two colors beyond radius $t-2$ survive since $a+2\le t-2$. The reserve still witnesses failure of the third color.

For one varying face with the remaining choices fixed, use
$$
 |v_0|^2\le9|v_0+v_1+v_2|^2+\tfrac94(|v_1|^2+|v_2|^2)
$$
where zero labels the specified choice. Multiply by $3^{-j}/n$ with $j$ the number of other changes. The first term on the right is 18 times the one-flip face energy before weighting. The weight depends only on the exterior of this face because inserting the specified edge determines the group, including the reserve. Extend by zero for missing groups. Other local sectors may be added by positivity.

Summing leaves coefficient $(1-31i/(4n))3^{-i}$ at a word with $i$ changes, moving the alternatives to the left. This equals one at the specified word and is at least $-7\cdot3^{-4n/31}$ elsewhere. Consequently the probability costs the weighted energies and a remainder of at most
$$
 2^{-120}(32/t)^{10}\Pr(b(y)\le u).
$$
The scalar check starts at $t=32$ in the first case and $t=256$ in the second, using $n\ge650$ at 32 and $n\ge t^2/2$ at subsequent untruncated scales.

## Summing the energies

Fix a monitored face at $p$, a color pair and an exterior word at this face. Insert the specified edge once. At a contributing dyadic scale the first specified color fails in this completed word at distance in $(t/16,3t]$ from $p$, since a failure beyond $t-2$ from $y$ persists and $a\le7t/8$. The specified word of the group passes that color throughout $B_{\lfloor t/16\rfloor}(p)$.

Group active scales by exponent modulo seven. At the scale of index $l$ in such a list, starting at zero, the earlier failure witnesses all lie in this last ball and are pairwise more than four steps apart by the factor 128 between scales. Each requires a separate changed face since a change affects tests only within two steps. Thus $j\ge l$ for every contributing center. At each scale there are at most $4t^2$ such centers, and $1/n\le32/t^2$. Including the extra test and all three pairs costs at most
$$
 18\cdot128\cdot3\left(7\sum_{l\ge0}3^{-l}+1\right)<2^{17}
$$
per face energy. This applies to the operator since the weights commute with that face. Finally the remainders cost at most
$$
 3\cdot2^{-120}\left[V(3R)+\sum_{k\ge0}2^{-10k}V(64\cdot2^k)\right]\,(f+z)
 <2^{-60}(f+z).
$$
This proves the first part of (2).
