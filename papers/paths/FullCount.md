# Exact full population and matching at a growing capacity deficit

Let $s=\sqrt3,\alpha=s/2$, and let $n$ points have pairwise distances at least one in a square of side $L$. Put
$$
 \mathcal P(L)=L^2/\alpha+(1+1/s)L,\qquad
 d=1+(\mathcal P(L)-n)_+ .
$$
Denote by $M,k$ the nearest integers to $2L,L/\alpha$. Put $m=M/2,\ a=\alpha k$,
$$
 \begin{split}
 n_0&=\left\lceil (M+1)(k+1)/2\right\rceil,\\
 X_p&=\{(i/2,\alpha j):0\le i\le M,\ 0\le j\le k,\ i+j\equiv p\bmod 2\}.
 \end{split}
$$
The labels in $X_p$ refer to the rectangle of sides $m,a$. Distances in the estimates below are in physical units with minimum separation one.

**Theorem 1.** Fix $0<\epsilon<1$. For all sufficiently large $L$ and $d\le L^{1-\epsilon}$,
$$
                       n\le n_0 .                                  \tag{1}
$$
When $n=n_0$ there is, after an interchange of axes if needed, a complete matching to some $X_p$ with maximum distance
$$
                         O_\epsilon(d/L).                          \tag{2}
$$
In particular the larger parity is selected if the counts differ. The conclusion applies to every feasible packing, independently of its distance sum.

Here is a form allowing missing points. For $p_0=(n_0-n)_+$ and $d\le L^{1-\epsilon}$, after excluding $O_\epsilon((1+p_0)^2)$ sites on both sides we can obtain a matching for which the displacements $u$ satisfy
$$
           \sum (|u|-C_\epsilon d/L)_+^2\le C_\epsilon(1+p_0)^2.    \tag{3}
$$
In particular the error after truncation depends on the deficit from the **integer count** rather than the size of the geometric mismatch.

For comparison, [DefectCircles](DefectCircles.md) gives $n\le n_0+o(d)$ at arbitrary $d=o(L)$. [SurfaceMatching](../square/SurfaceMatching.md) gives (1) and an $o(1)$ full matching for bounded $d$. We use the same local rigidity results as in the latter proof. The new part is to reduce the total error that enters them even when $d$ grows as a power. We keep replacing the already matched exterior by exact labels. The area of the regions still needing work and the number of cut edges enter with different small factors.

## 1. Initial geometry and the replacement operation

Complete to a maximal packing with $n'\ge n$ points and perturb the walls outward by $O(L^{-3})$ as in [LatticePhases §5](LatticePhases.md), keeping a square of side $L'$, covering radius strictly below one and a diagram in general position at the walls. Use the new corner as origin. The same nearest integers work, and
$$
             |m-L'|+|a-L'|\le C d/k,\qquad p_0\le C d .           \tag{4}
$$
Indeed the first estimate is LatticePhases §6 with [PhaseRigidity](PhaseRigidity.md), and the second follows by expanding the polynomial. Write $\delta=d/k$. Map the square to the rectangle by the diagonal linear map $D$ with factors $m/L',a/L'$. This costs $O(\delta)$ in supremum distance and $O(\delta/k)$ on unit vectors. Call the resulting set $Y$. We use the original clipped Voronoi diagram and its inner triangulation on the square, transported affinely when discussing $Y$.

Initially the hypotheses of [ThinLifts](ThinLifts.md) hold with $E=d$. Indeed the triangle, wall and projected mesh estimates in LatticePhases §5 have total error $O(d)$. The projection bound there holds also for the sum of the absolute projection distances by the wall-step estimate outside the $O(d)$ exceptional regions. The identified lattice in §6 has the same orientation as the one in the wall estimates. On a fraction tending to one of the interior the strip estimate of [SquareSurface §3](../square/SquareSurface.md) gives sixth powers of the directions tending to $1$ after the dense walls are made horizontal. The root coordinate fit has this same limiting orientation, excluding the interchanged choice. Transport the projected mesh by $D$. The total triangle error increases by at most $O(k^2\delta/k)=O(d)$, and the identity class comparison is preserved up to $O(\delta)$ since the values of the elementary affine chart on corresponding points are unchanged and polar rotations change by $O(\delta/k)$. We use the parity $p$ so identified throughout. On genuine steps, projecting shallow sites onto the mirrors cannot shorten diagonals and increases length by at least a constant times each retreat on a regular star. Horizontal steps off the dense mirrors and through wall labels are also genuine, with projection only increasing the horizontal length when it is needed. Thus (2) of ThinLifts holds in the scaled chart.

Fix $b=\epsilon/8$. Suppose we now have a two-sided local match of $Y$ to $X_p$, at error $C\delta$, off disks of total radii $R=o(k)$, $R\ge1$. Include the corners in the disks. We may increase every radius by a fixed amount at a constant factor in $R$, since all radii can be taken at least one. Use such an enlargement so the two-sided match holds in a buffer of width at least 100 about the boundary of the union, relative to the rectangle. In particular every original star there has the ideal combinatorics. This uses the strict local empty circles and strict wall switches for the triangular array as in SurfaceMatching §1 and [WallFlux §5](../square/WallFlux.md). There are no corners in this buffer. The area of the enlarged union is $O(R^2)$, and the number of sites and cells near its boundary within any fixed distance is $O(R)$ by covering the individual circles.

Make a temporary set $Y'$ on the rectangle by replacing each label outside the enlarged union together with its matched point by the exact label. Equivalently, move each of those matched points to its label. Keep all other sites. Thus $|Y'|=n'$, even if there are missing or additional points deep in the union. The minimum distance in $Y'$ is $1-o(1)$ or larger, and all genuine edges except at the join have lengths at least $1-C\delta/k$. Across the join local errors are $O(\delta)$. The exterior away from it is exact.

**Replacement estimate.** The hypotheses of ThinLifts hold for $Y'$ with
$$
                 E'=C\big(1+p_0+\delta R+R^2/k\big)               \tag{5}
$$
whenever the right side is $O(d)$ and $R=o(k)$. The constant may depend on that of the input match. Only boundedly many uses with bounds depending on $\epsilon$ are needed.

## 2. Proof of the replacement estimate

Use the faces of the original diagram transported by $D$ on the unchanged interior. On the exterior use the ideal faces, and at the join use the same combinatorial faces with the new coordinates. The identifications follow on the common regular buffer. In particular the wall-step strips in the face decomposition agree there. The pieces on this buffer stay embedded since their site triangles are uniformly nondegenerate and change by $O(\delta)$, and wall projections retain their order. Zero-depth pieces can have zero area. The count and oriented area identities of WallFlux (6)–(8) hold for this decomposition. One can see this directly by retaining the common edges, cancelling the two incidences of each interior edge, and adding the wall trapezoids and the corner terms. No assertion about a new Delaunay test at the join is needed.

Use the second coefficients in SquareSurface §§1,4 and $G(e)=(1-2x_e/m)g(e)$ with $x_e$ the abscissa of the edge midpoint. Take $\lambda_W=1$ on horizontal walls and $1/s$ on vertical ones. In (8) of WallFlux the left side is now
$$
             2+4ma/s+2m+2a/s-2n'
                 =2+Mk+M+k-2n'\le 1+2p_0 .                      \tag{6}
$$
Every ideal exterior triangle and wall step has zero charge, since $g$ vanishes in all six ideal unit directions and the wall-step areas are the ideal ones. The join costs $O(\delta R)$ in absolute value by continuity with bounded first derivatives near the ideal data. Treat corners at cost $O(1)$.

For the other faces compare the charges with those on the original square before applying $D$, using $1-2x/L'$ there. The affine map takes feet on walls to feet, and charges of a face change by $O(\delta/k)$ since all relative lengths are bounded, all site edges bounded below, and the fractional abscissas are unchanged. In particular the original diagram is the one on which the local inequalities are used. Freeze the coefficients on each triangle at the centroid and on a vertical switch at its wall. This costs $O(1/k)$ per face. There are $O(R^2)$ such faces. On a horizontal wall one uses the available convex combination of the two dense-wall signs. The inequalities (5)–(6) of SquareSurface now show that
$$
       \sum_{\rm inside}\eta_T +\sum_{\rm inside}\bar C_e\le C E'. \tag{7}
$$
Here $\eta_T$ is the original maximum unit edge excess on a triangle and $\bar C_e$ is the original nonnegative remaining switch cost. In applying those inequalities the edge that pays for an obtuse triangle of the specified type has length at least $8/5$, so payment cannot pass through the regular buffer. This proves (7) directly from (6), with the $O(\delta R+R^2/k+1)$ errors. Including distances from ideal data on the join and the change on scaling, we have total triangle error $O(E')$.

For the wall geometry, apply the local argument of SquareSurface §§3,5 to the original data in the interior and use the given regular match on the join. More explicitly, form unit-width strips with the same fixed enlargements and sum the errors of (7), adding $O(\delta)$ per join cell and zero in the exact exterior. The sum of the strip costs in either family is $O(E')$. The $O(1/k)$ change per interior cell can be included at the same cost. On a strip of sufficiently small cost away from corners, the local switch alternatives and linear errors hold on the interior portion of a wall, and the sixth-power direction can be compared from cell to cell along the strip with error bounded by a constant times its cost. The proof via the cells in SquareSurface §3 applies up to the regular buffer, where actual edge directions and the ideal ones agree to $O(\delta)$. Each strip contains an exact portion a fixed distance from the disks, since the sum of the lengths of all disk projections is $O(R)=o(k)$. This picks the dense alternative on the horizontal walls and the staggered one on the vertical walls. High-cost strips and corner neighborhoods account for $O(E')$ exceptional wall length. Thus outside that length the depth and step errors have absolute sum $O(E')$ by the local linear estimates of SquareSurface.

Project shallow sites as in §1, using the original decision on the unchanged part and the ideal decision on the exterior. Ambiguities with depth near $1/4$ are confined to the exceptional sets. Reflect the projected set across the rectangle. On the unchanged part the projected triangulation used at the start may be transported by $D$ and on the exterior use the exact triangulation. These agree combinatorially through the buffer by the same projected regular stars. This gives uniformly bounded shapes. By the local argument of SurfaceMatching §1 with (7) and the wall estimates, the total absolute triangle error in (1) of ThinLifts is $O(E')$, as is the sum of projection distances. The number of fixed-radius exceptional regions in item 1 there has the same bound. This proves the geometric hypotheses, including item 3 since in the changed exterior the steps are exact and a path entering the joining buffer can stop.

Finally PhaseRigidity and the bounded-scale proof in LatticePhases §5 give a root fit at class error $O(E'/k)$ in root mean square. The identity fit already holds exactly outside a set of area $O(R^2)$ on this period. On a positive area fraction the two fits therefore agree to $O(E'/k)$. By LatticePhases (3) this controls their difference on the whole period, giving precisely the needed identity comparison. This proves (5). $\square$

## 3. Iterating and closing the integer count

Start with $E=d$. Each application of ThinLifts gives a match to $O_\epsilon(\delta)$ outside disks with
$$
                           R\le C_\epsilon E k^b .
$$
After the first replacement the conclusion for a temporary set gives the same conclusion for $Y$ itself. In fact inside the old disks away from the join nothing was changed, and in their exterior and the joining buffer the match was already known at that accuracy. At overlaps it is the unique near-label match. Make a **fresh** temporary set each time from $Y$, with the new disks. Formula (5) gives
$$
                 E'\le C_\epsilon(1+p_0+ k^{-3\epsilon/4}E)
                          \qquad (E=O_\epsilon(d)).                \tag{8}
$$
Indeed $E k^{2b}/k=O_\epsilon(k^{-3\epsilon/4})$, and $\delta k^b$ is smaller still. All radii remain $o(k)$ in total. After a bounded number of iterations, for example $\lceil 3/\epsilon\rceil+1$, there is a temporary set with $E'=O_\epsilon(1+p_0)$. Constants are taken successively, independently of $k$.

By (4) of ThinLifts and the following vertex estimate there, for this last temporary set
$$
           \sum_{y\in Y'}\operatorname{dist}(y,X_p)^2
                                      \le C_\epsilon(1+p_0)^2 .
$$
One may first use the infinite parity lattice since a point in the rectangle within $1/10$ of the lattice has its label inside the rectangle. The remaining points cost a bounded amount each by the elementary covering bound. The nearest labels within $1/10$ are distinct. Since $n'\ge n_0-p_0$ this leaves only $O_\epsilon((1+p_0)^2)$ unmatched terms on either side. Returning to $Y$ costs at most $C_\epsilon\delta$ pointwise, because each moved site was within that distance of its replacement. Undoing the linear scaling has the same cost. Discarding the added points leaves at most $O_\epsilon((1+p_0)^2)$ labels without an original site, by the same count with $n$. This proves (3).

Now suppose $n\ge n_0$, so the last temporary set has a bounded square sum after excluding boundedly many sites on both sides. Its distances are at least $1-o(1)$. Here we apply the grouping argument of [SurfaceMatching §3](../square/SurfaceMatching.md). Mark the unmatched sites and matched sites with errors above any fixed small tolerance. Their number is bounded. After extraction, group the marks at bounded mutual distances with different groups diverging. About each group take a local limit. It is a packing in the plane, a lattice half-plane or a lattice quadrant, with square-summable displacement outside a finite alteration. Its separation is at least one, including when it meets the artificial join in the approximants. The group excesses over the label counts sum to $n'-|X_p|\ge0$. Indeed deleting the matched pairs outside the groups changes no count, and their small errors identify their own labels in each local limit. By [BoundaryReduction](../square/BoundaryReduction.md) and [WallFlux](../square/WallFlux.md) every group with nonnegative excess has excess zero and agrees as a point set with the original lattice. No positive group is possible, so all groups have zero excess. If there are no marks the count already agrees.

It follows that $n=n'=|X_p|=n_0$. Local rematching as in SurfaceMatching gives a complete match with maximum error tending to zero. For the last temporary set the sum of squared errors in this match is bounded, since for sufficiently large $k$ it is the unique nearest-label match. Returning to the original sites therefore gives
$$
               \max |u|=o(1),\qquad
                     \sum (|u|-C_\epsilon\delta)_+^2\le C_\epsilon, \tag{9}
$$
with actual displacements in the original square from the triangular rectangle. The contradiction argument works uniformly on sequences, establishing (1).

## 4. Removing the last large errors

For completeness we supply the local argument for the truncated square bound (9). It is the rescaling argument of [the bulk-jumps note on local errors](https://github.com/RunxuanMa/dyadic-separation/blob/e9dcbd2f87842d02bf6be7957682ef01385713eb/papers/bulk-jumps/proofs/NoBubbles.md), with a truncation and arbitrary integer dimensions. Suppose $A=\max|u|$ has $A/\delta\to\infty$. Use lengths $R_*=1/A$ about a site of maximum error. Thus $R_*\to\infty$, $R_*/k\to0$. In coordinates divided by $R_*$ the label domains converge locally after extraction and reflection to the plane, a half-plane or a quadrant. Let $w=u/A$. It has norm at most one, and on each fixed rescaled ball the squared integral of its piecewise constant interpolation is bounded by a constant independent of the ball in the limit. Indeed use (9) and the area factor $R_*^{-2}=A^2$. The truncated baseline contributes $O_{\rm ball}((\delta/A)^2)$, which tends to zero. Each wall error divided by $A$ tends to zero.

In the original labels let $v$ be any directed unit step. On actual edges
$$
                (v\cdot\Delta u)_-\le |\Delta u|^2/2 .
$$
Cut $u$ to zero with a cutoff supported on a larger rescaled ball, with one-step variation $O_{\rm ball}(1/R_*)$, and extend by zero outside the label rectangle. The negative projected increments of this new field have absolute sum $O_{\rm ball}(1)$: the three contributions cost $O_{\rm ball}(R_*^2 A^2)$ on actual steps, $O_{\rm ball}(R_* A)$ at the boundary and $O_{\rm ball}(R_* A)$ from the cutoff. The positive increments obey the same bound by telescoping. On elementary triangles the three projections control the symmetric part of the affine gradient, and the gradient is uniformly $O(A)$. The integral of its squared norm is at most twice that for the symmetric part by integration by parts for a compactly supported field. Hence on each original ball the sum of squared edge changes is $O_{\rm ball}(A)$. In particular the negative projections on actual edges sum to $O_{\rm ball}(A)$ there.

After rescaling, the directional projections of $w$ have locally bounded variation in their own directions in integral norm, with the negative parts tending to zero in interior rectangles. This gives strong local integral compactness. For instance average each projection over a short segment of mesh steps in its own direction. The cost in integral norm is $O_{\rm ball}(r+1/R_*)$ for normalized length $r$. Express the projection as a linear combination of the other two before averaging, and average each of those also in its own direction at the same cost. The double averages over parallelograms are compact for fixed $r$ by the translation bound from their boundary strips. The steps in each such pair form a lattice basis. This is the argument of [CutScore §2](CutScore.md). Strips at the domain boundary have small integral cost by boundedness.

The limit is square integrable, and each of its projections is nondecreasing on almost every line of its direction in the interior. Thus it vanishes. In the plane use whole lines in two directions. In a half-plane or quadrant extend by zero as follows. Write the limit as $(U,V)$ and arrange possible walls on the left and bottom. Along horizontal lines $U$ is nondecreasing. In the presence of a left wall its value on long rows at that wall is bounded below by $-o(1)$. To justify the lower bound in the limit even with alternate short rows, take horizontal projections only on long rows. Their piecewise constant interpolation using two row heights has the same interior weak limit by strong integral convergence and the factor-two bound on sampling, first comparing with a smooth function. Summing horizontal differences against nonnegative test functions gives the bound up to the wall upon extension by zero. With no left wall the lines are complete. Thus $U=0$ by square integrability. Adding the two upward diagonal tests gives that $V$ is nondecreasing in height. At a bottom wall one can use test functions up to the wall away from the left edge. More explicitly, sum the two upward projected increments against a nonnegative smooth test at their starting sites. The bottom term in summation by parts is minus the sum of the two projections of $w$ there times the test, up to a first-difference error. That sum of projections is $s w_y\ge-o(1)$, so the distributional inequality holds on extending $V$ by zero downwards. Consequently $V=0$ too.

Finally a nonzero point value cannot disappear in this integral limit. Take limits $(a_1,a_2)$ of values on any convergent sequence of rescaled vertices. If a directed step $v$ can enter the interior for a short segment then $v\cdot(a_1,a_2)\le0$. Otherwise propagate a positive projection over $c R_*$ steps by the one-step lower error $O(A)$ in $w$. In the second half of the segment at each vertex choose one of the two directions turned by $60^\circ$ which carries at least half this positive projection. Continue $c' R_*$ steps, taking first $c$ and then $c'$ sufficiently small. A positive fraction have the same chosen direction, giving disjoint parallel segments and order $R_*^2$ vertices with a fixed positive norm, impossible. Along $o(R_*)$ steps in any one available direction the total negative error is $o(1)$.

For clarity here is the check at the edges of the limiting domain.

* In the interior the six directions suffice. At a left wall alone the two right diagonals give $a_1+s|a_2|\le0$. A long row gives $a_1\ge0$ by starting at the wall. A short row has both left diagonals available to long rows and these endpoint limits are zero, giving the reverse inequalities for its two missing tests.
* At a bottom wall alone the two upward diagonals give $sa_2+|a_1|\le0$. The bottom row has $a_2\ge0$ and hence zero limit. Approaching vertices on higher rows inherit the two reverse inequalities by starting on the bottom row.
* At the left bottom corner the right upward direction gives $a_1+sa_2\le0$. Bottom-row limits have $a_2\ge0$, so $a_1\le0$. Approaching any vertex from the bottom row on its right by upward left steps gives $-a_1+sa_2\ge0$. Thus $a_1\le0$ on every row. Long rows also have $a_1\ge0$ and then both components vanish. From a short row one step to the upper left leads to a long row, so $-a_1+sa_2\le0$. If the row is above the bottom use the lower left step too, giving $-a_1-sa_2\le0$. For a short bottom row use $a_2\ge0$ instead. Both cases give zero.

At the chosen maximum the norm was one. This contradiction proves (2). $\square$

### What this says about jumps

For a full population the result removes the alternatives of arbitrarily relocated patches, changed parity counts and missing labels throughout this range. In particular all contacts are nearest-neighbor edges of the same labeled triangular net for sufficiently large $L$, with direction errors $O_\epsilon(d/L)$. An edge can turn through such a small angle and still be crucial for rigidity. This theorem alone gives no continuity conclusion about $F_n$.
