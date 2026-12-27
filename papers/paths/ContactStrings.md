# Long strings of diagonal contacts are necessary for a jump

The conclusion applies to arbitrary packings in the full grid regime of [CycleGrids](CycleGrids.md). A missing contact has a location in a **diagonal orbit** of the reflected torus. If the missing contacts form a sufficiently fine net on each orbit one can strictly increase every contact distance in the square. This works for an arbitrary subset of the population, even if some vertices outside that subset have already been discarded in a rigidity test.

An application is that certain entire-atom constructions with a bounded link, including **exact equality** of a successor step, are in the right trace. We distinguish this from [StrictLinks](StrictLinks.md) which gives a necessary condition on competing packings with strictly greater spacing.

## 1. Contact strings

Use a fixed orbit with $D>0$, fixed common divisor $g$, full population $n$ and the enlarged square and steps $P,Q,P+Q$ of CycleGrids §§1–2. Write $\mathcal I$ for reflection interchanging the two diagonal steps. For an enlarged minimum distance threshold $\sigma$ assume
$$
                         |N(\sigma-1)/B|\le C_0.                   \tag{1}
$$
Recall $N=2Mk/g\asymp n$, $B=v(2v-1)\asymp N^{-1}$. Constants may depend on the orbit and $C_0$. We call a subset a rigid core if its contact and wall inequalities at threshold $\sigma$ allow only zero first-order velocity. A constraint is imposed only at equality. Use the grid assignment after the symmetry furnished by CycleGrids. For any subset $K$ of the vertices, mark the starts $I=(a,b)$ of reflected $P$-edges for which the two folded vertices are both in $K$ and their distance is exactly $\sigma$. All other starts are unmarked.

**Theorem 1.** There are $\epsilon,c>0$ such that, for all sufficiently large terms, every nonempty rigid core has at least $\epsilon N$ successive marked starts on one layer. Here successive means consecutive in the $P$ direction, with wraparound. In particular the chain in the reflected torus contains at least $\epsilon N/4$ distinct physical contacts after folding.

If there is no such string for $K$, there is a wall-admissible velocity on $K$ of supremum norm $O(B)$ increasing all active distances in $K$ at rates at least $cB/N$. For the full set it can be chosen with $O(1)$ score derivative in unit-square units. Thus at any point of (1) with an optimizer without such a string the right trace equals the closed value and the lower right derivative in the coordinate $\mu=N(\sigma-1)/B$ is bounded below by a fixed negative constant.

**Proof.** Use all the vertices of the packing to define a velocity and then restrict it to $K$. In physical grid coordinates $(i,j)$ the reference steps are $D_+=(v,h_0), D_-=(v,-h_0)$ and $D_x=(2v,0)$, with $v^2+h_0^2=1$. Write $U_I$ for the actual displacement from the reference in the enlarged square. We have $\|U\|_\infty=O(B)$ by CycleGrids §3. Only these three types of edges can be active. First include velocity $-\lambda U$ on the actual square, where $\lambda>0$ is a sufficiently small fixed constant. It respects the walls. For a current contact vector $D$ with reference vector $D_0$ the dot product with the relative velocity is
$$
        \lambda D\cdot(D_0-D)=
                 \tfrac\lambda2(|D_0|^2-\sigma^2-|D-D_0|^2).
$$
This is bounded below by $-C\lambda B/N$ for either diagonal and by $c_0\lambda B$ on horizontal contacts, since $2v-1=B/v$.

Suppose no marked string has length $\epsilon N$. On each layer choose a nonnegative measure $\nu$ of mass one supported on the unmarked starts by sending $1/N$ at every start to a nearest unmarked start on the layer. Its discrepancy on every interval is at most $4\epsilon+O(1/N)$, since only sites within $\epsilon N+1$ of its two endpoints can change membership. Average with the image under $I\mapsto-I-P$ (also interchanging the corresponding layers). This preserves the bounds and support by the reversal of the same folded edge. Take the layerwise mean-zero primitive $p$ of
$$
                       p_{I+P}-p_I=1/N-\nu_I .
$$
It is odd, $\|p\|_\infty\le4\epsilon+O(1/N)$, with total variation at most two on each layer. Add the velocity
$$
             B\,[Jp_I+\bar J p_{\mathcal I I}],\qquad
              J=(1/(2v),1/(2h_0)),\quad\bar J=(1/(2v),-1/(2h_0)).
                                                                    \tag{2}
$$
This formula has exact vector reflection across the walls, hence zero normal component on them. The first part $-\lambda U$ was defined directly on the square, so no assumption that wall vertices have stayed on their original walls is needed.

For a marked $P$-edge the reference dot product from (2) is exactly $B/N$, by $D_+\cdot J=1$, $D_+\cdot\bar J=0$. The same holds for the other diagonal using $\mathcal I$. Each physical edge has a representative in the original block or its reflection, and the dot product changes by at most $O(B^2\epsilon+B^2/N)$ when evaluated on the actual vector. The horizontal cost is $O(B\epsilon+B/N)$. Choose first $\lambda$ so that $C\lambda<1/4$, then $\epsilon$ small enough and finally $N$ large. This gives the claimed rates. If there are no active edges in $K$, there is a nonzero wall-admissible velocity there regardless of the formula. Each folded diagonal edge has bounded multiplicity at most four among $P$-edges, by the four reflected squares and the absence of diagonals contained in a wall.

For the full set the score derivative of (2) is bounded by the summation by parts estimate in CycleGrids §4, using bounded supremum and $P$ variation on each layer. The same bound holds for $-\lambda U$ by that proof, using (6) of CycleGrids with the $O(B)$ displacement bound, including the wall retreats. Indeed the projected scalar $vU_x+h_0 U_y$ after normal restoration and reflection has $P$ variation $O(B)$, and the sum of normal retreats is $O(B)$. The change of gradient from the reference costs $O(n^2 B^2/\ell^2)$ by the reciprocal-distance bound. A short straight segment of this velocity increases all active distances at the stated rate up to a fixed factor, while inactive constraints retain their strict margins for sufficiently small times. This proves the derivative assertion. $\square$

### Removing vertices

If no nonempty subset is a rigid core, arbitrary strict improvement in a neighborhood follows by the elementary argument in [FrontLock §4](../square/FrontLock.md). In brief, on the subset still participating in active contacts use a nonzero feasible velocity. Any edge with a nonzero relative velocity becomes strict by the squared-distance expansion on a short segment. If all contact components move by translations with no wall release, on a component with nonzero translation choose a moving coordinate and use strictly ordered individual velocities in that coordinate, breaking ties arbitrarily. It touches neither of the corresponding walls, so this opens contacts. Remaining active edges have unchanged contact vectors and remaining wall constraints have unchanged normals. Repeat with arbitrarily small total displacement. This also shows that one may first rule out membership in **any** rigid core by a sequence of individual vertex tests, and use Theorem 1 on the remaining possible vertices. No connectivity assertion about the full feasible set is needed.

Consequently for a genuine jump in (1), **every** attaining configuration has a rigid core with the stated long string. Conversely the presence of a string is only necessary.

## 2. A pair of consecutive masses

Use an entire-atom reference of [CornerScale §3](CornerScale.md), with $H$ fixed distinct limiting sites in successor order, $H$ finite centers $C_i$, and $x_I=A$ exactly at the centers, zero elsewhere. Require the mass reflection symmetry. The spacings and coordinates are those of CornerScale (6)–(7), so the threshold in (1) is $u$. Use $Z_d=P+Q$. Suppose all successor margins
$$
             d_i=T-(b_{i+1}-b_i)
$$
in those lifts are bounded below by a fixed constant $-C$. As in CornerScale the complementary low lengths have a fixed positive lower bound in limiting phase units. All assertions below concern this exact reference, before any higher-order correction is added.

**Theorem 2.** When all $d_i\ge -1$ these arrays give feasible packings at $t^0=u/\ell$. More generally assume feasibility there. Suppose that for each member of a sequence there is a pair with $d_i\le0$ and the physical center $C_i$ stays a fixed positive distance from all walls in unit-square coordinates after folding. For all sufficiently large members the packing belongs to the closure of the strictly feasible set at $t^0$. Its score is at most $F_n(t^0+)$.

In particular the uncorrected chains used in [ThinPressure §4](ThinPressure.md) cannot themselves witness a jump at the reference spacing. The result does not apply directly to split masses or to the corrected configurations there.

**Proof.** The short labels $H_I$ are the signed intervals of CornerScale §3. With our hypotheses the labels lie in $\{-A,0,A\}$, and the long labels $Y_I=H_I+x_{I+Q}$ are also in this set, using the signed intervals of lengths $d_i+1$ ending at $C_i$. Distinct arcs stay separated by the limiting low margins. In the exact diagonal inequality of CornerScale (7) at $\Delta=0$, the right side is nonpositive and the left side is nonnegative. If all $d_i\ge-1$ then the long labels are nonnegative and give the horizontal bounds. With more negative margins we need only consider feasible starts. All wall normals vanish, and the positions are inside the square for large grids. The following contact facts will be useful, referring to an interior reflected block.
* The outgoing $P$-edge at a mass is slack. An outgoing $Q$-edge at $I$ is slack if $H_I=-A$. When in contact its vector is the reflection of $E_0+B\bar J H_I$ from CornerScale (6), since $x_{\mathcal I I}=0$ in that case. Thus equal $H$ values on two consecutive contacting $Q$-edges give exactly collinear vectors.
* A contacting horizontal edge is exactly horizontal. Indeed the horizontal component is $u+B(Y_I+Y_{\mathcal I I})/(2v)$ and the vertical one $B\xi(Y_I-Y_{\mathcal I I})$. A nonzero sum cannot give equality for large grids since its absolute value is at least $A$, and at zero sum the difference must vanish too. If $Y_I=A$ the outgoing horizontal edge at $I$ is slack.

Put $m=C_i$. Fix any positive integer $R$ independently of $N$. The following argument takes place in one open reflected square, which is possible by the wall assumption. A vertex that admits a nonzero velocity by itself against all neighbors still under consideration cannot belong to any rigid core. The velocity can be tested in the orientation of that reflected square.

First note a general removal rule. If at a vertex the outgoing $P$ and incoming $Q$ neighbors are absent or the edges slack, an upward velocity works. Both remaining diagonal directions, $-P$ and $Q$, have negative vertical components, and horizontal contacts have zero vertical components. Also, if the outgoing $P$ and outgoing horizontal neighbors are absent or slack, and the two $Q$ contacts are collinear or at most one is present, a velocity perpendicular to the contacting $Q$ direction, pointing up and right, works. The incoming $P$ and incoming horizontal contacts then open. If neither $Q$ contact is present use the same direction as for an undeformed $Q$-edge.

If $d_i=-d<0$ then $C_{i+1}=m+Q+dP$ and $H_{m+jP}=-A$ for $1\le j\le d$. Remove $m+Q+jP$ successively for $j=d,d-1,\ldots,1$ by the first rule. Its outgoing $P$-edge is slack at the initial mass and then has the other endpoint removed, while its incoming $Q$-edge is slack throughout. This removes $m+Z_d$. If $d_i=0$ then the horizontal edge out of $m$ is slack since $Y_m=A$. In either case the outgoing horizontal edge is absent or slack when considering $m$. Use the second rule to remove $m$: its outgoing $P$-edge is slack, $H_m=0$ and $H_{m-Q}$ is zero or $-A$. Indeed $m-Q$ is the excluded left endpoint of the preceding positive interval or its degenerate counterpart, or the last negative start if $d_{i-1}<0$. Remove $m+Q$ by the first rule. Its incoming $Q$ neighbor is gone and its outgoing $P$ neighbor is either gone or its outgoing $P$-edge is slack because $m+Q$ itself is a mass.

Now remove, in this order for $1\le j\le R$,
$$
                   m-jP,\qquad m+Q-jP .
$$
At the first vertex the two required outward neighbors for the second rule have already gone. The short label at $m-jP$ is zero and the one at $m-Q-jP$ is nonpositive. We are just before a zero or negative interval, and on the other side we are either within a negative interval or on low. This uses the low margins and $R$ fixed. Thus any two $Q$ contacts are collinear. At the second vertex the first rule applies as both specified neighbors are gone. This proves all these exclusions by induction.

In the reflected torus, the starts $\mathcal I(m-jP)=\mathcal I m-jQ$, $0\le j\le R$, must therefore be unmarked for every rigid core. For $R$ sufficiently large depending only on the fixed data they form an $\epsilon/4$-net on each layer for all sufficiently large grids. Indeed every $g$ steps advance by a phase tending to $-z$, irrational. Take a fixed finite dense segment and use translation invariance. This contradicts Theorem 1, so the packing admits strict improvements arbitrarily close. $\square$
