# Accurate labels off disks for a changed exterior

We prove an estimate used in [FullCount](FullCount.md). The exponent in the exceptional radius can be made arbitrarily small. The argument uses the turns of [TurningPaths §3](TurningPaths.md). Here they end at ordinary points of small displacement, with no requirement of full rows between two mirrors. We keep separate the two bounds used in the iteration. One bounds the total geometric error in a new system of triangles. The other bounds the old displacement at the place where the new exterior begins.

## 1. The estimate

Write $s=\sqrt3,\alpha=s/2$, $m=M/2$, $a=\alpha k$, where $M,k$ are positive integers and $m\asymp a$. Work on the rectangle $[0,m]\times[0,a]$ with labels
$$
     Z_{ij}=(i/2,\alpha j),\qquad i+j\equiv p\bmod2 .
$$
Use axial reflections and periods $(2m,0),(0,2a)$. The horizontal step in indices is $(2,0)$ and the diagonals are $(1,\pm1)$, allowing negatives. The full lattice is invariant under the reflections even when $M$ is odd.

Fix $0<\epsilon<1,\ 0<b<\epsilon/2$. Let
$$
   1\le E\le C d,\qquad 1\le d\le C k^{1-\epsilon},\qquad
                             \delta=d/k .
$$
Suppose the following facts hold for sites on the rectangle.

1. Shallow sites have been projected normally to the mirrors, reflected and repeated as in [LatticePhases §5](LatticePhases.md). There is a triangulation on the reflected plane, with triangle diameters bounded, areas bounded below, and
$$
      \sum_T b_T\le CE,\qquad b_T=\max_{e\subset T}\big||e|-1\big|
                                                                    \tag{1}
$$
per period. The sum of projection distances is $O(E)$. One may mark $O(E)$ further bounded regions with fixed buffers, including the corners. At the other wall stars the shallow and deep labels are those of the projected mesh of [SurfaceMatching §1](../square/SurfaceMatching.md). In particular a sufficiently accurate local match with the given lattice identifies the reflected diagonal steps with genuine steps, up to reflection. A horizontal step is genuine on rows off the horizontal mirrors unless it crosses a vertical mirror between two deep sites.
2. For the coordinate field $\mathcal F$ of LatticePhases (12)–(13) taking a triangle onto an elementary one, its root mean square class distance to the identity fit of the specified parity is $O(E/k)$ on a full period. The fit refers to the coordinates **in the rectangle**. Equivalently translate the parity lattice to the reference lattice in the definition of the class. We use the same bound on fixed enlargements by periodicity.
3. On genuine edges in the retained stars, writing $u$ for projected displacement from the labels, each directed unit step $v$ satisfies
$$
                v\cdot\Delta u\ge-\tfrac12|\Delta u|^2-C\delta/k . \tag{2}
$$
It suffices that (2) hold in the region of the original packing. One may replace its exterior by the exact lattice, with a fixed-width band at the join in which all sites are already matched with error $O(\delta)$ before and after projection. Any edge on which (2) is unavailable must have both ends in this band. Every retained path meeting the band can stop there. The unprojected points at retained wall stars in the original region have genuine edge lengths at least $1-C\delta/k$, and projecting shallow sites to the mirrors (setting their normal displacements to zero) increases the length of an incident diagonal by at least a fixed multiple of each such projection distance. The same alternative of stopping in the band applies.

The geometric assumptions here are verified for each use in FullCount. The identity class bound in item 2 can have a constant independent of $d/E$.

**Proposition.** Except on disks of total radii $O_{\epsilon,b}(E k^b)$ per period, the unprojected sites and the specified labels match in both directions with error $O_{\epsilon,b}(\delta)$. All exceptional regions can be enlarged by any fixed radius with a change of constant. The disks can be repeated and reflected.

### Preliminary lift and absolute variations

Choose a small number $\eta>0$ with $10\eta<b$. We first obtain a projected match to accuracy $k^{-\eta}$ outside disks of total radii $O(E k^{2\eta})$, and
$$
              \sum_{\text{retained steps}}|\Delta u|
                                      \le C E\log(2k).              \tag{3}
$$
For this, subdivide a bounded number of periods dyadically down to side one, using fixed enlargements. On each square $S$ of side $r$ take the bound
$$
        e_S=(C/r)\sum_{T\text{ near } S} b_T
$$
for the root mean square class error by [PhaseRigidity](PhaseRigidity.md). Near means in a fixed enlargement, large enough to include the larger squares in that estimate. Use the identity fit at the top, including $CE/k$ in its bound. The bounded-scale hypothesis follows from (1) by the proof in LatticePhases §5, valid also for a triangulation that need not be Delaunay. In each generation $\sum r e_S\le CE$. Remove every square with $e_S> k^{-3\eta/2}$ and the marked regions of item 1, with fixed buffers. The radius expense is $O(E k^{3\eta/2}\log(2k))$. At a retained point the successive fits agree in value modulo the lattice to $C(e_S+e_{\rm parent})$ and in rotation modulo lattice rotations to $C(e_S+e_{\rm parent})/r$, by [LatticePhases (3)](LatticePhases.md). At the unit scale apply this comparison also to each meeting triangle, using an enlargement to cover a whole triangle and the vertex estimate in LatticePhases §6.

Thus each retained triangle identifies its vertices with lattice vertices within $O(k^{-3\eta/2}\log k)$, and identifies its affine derivative with the identity to within
$$
             C b_T+C\sum_{S}\frac{e_S+e_{\rm parent}}{r}.
$$
Here we take one chain of ancestors for the triangle, with the top error included. The vertex matches agree by uniqueness, and every label off enlarged disks has a vertex. For the latter, the triangle covering the label maps to an elementary triangle with vertices this close to the original ones, so the label must be a vertex of the image by the fixed gap to all nonincident triangles. The match respects reflections by uniqueness, irrespective of any choices at cocircular faces. In restriction to the closed rectangle the nearest labels of points in it cannot be outside, since the coordinate step is bounded below. Conversely a reflected vertex matching an interior label is inside and a vertex matching a mirror label must lie on that mirror. To prove (3), sum the displayed derivative errors over triangles. Each square is used on $O(r^2)$ triangles, so each generation costs $O(E)$. A matched nearest-neighbor pair away from the disks is an edge by the elementary star. This proves the preliminary claims.

We also have the useful estimate
$$
                   \sum_{\text{matched labels}} |u|^2\le C E^2     \tag{4}
$$
from items 1–2 by the vertex estimate in LatticePhases §6. We will use this on the projected sites. The same estimate for distance to the nearest lattice label before projection, now without a matching restriction, follows by adding the sum of squared projections. The label on a retained site is the unique nearest one.

## 2. Improving accuracy while keeping the disks small

Suppose the projected error is at most $A\le C k^{-\eta}$ outside disks of total radii $R$ with $R\ge E k^{2\eta}$, using a fixed enlargement at unit scale. We need only a bounded number of improvements of the form
$$
              A\ \mapsto\ C'(\delta+A k^{-\eta}),                 \tag{5}
$$
where constants can grow at each application. We take $n_1=\lceil2/\eta\rceil$ applications and choose $0<\zeta$ so small that $2\eta+(n_1+1)\zeta<b$. During these operations (3) still applies to the remaining steps.

Take $\lambda_1=\delta+A k^{-\eta}$ and put a measure on the repeated lattice plane consisting of the old disk radii at their centers and $|\Delta u|^2/\lambda_1$ at the midpoints of retained edges. Its mass over any fixed number of periods is bounded by
$$
                   C R+C A E\log(2k)/\lambda_1\le C'R             \tag{6}
$$
by (3). Exclude every lattice point $x$ at which, for some $1\le t\le 20(m+a)$, the mass in $B(x,t)$ exceeds $k^{-\zeta}t$. Greedy selection of disjoint witnessing balls, in order of decreasing radius up to a factor of two, covers the exclusions by fixed dilates of total radii $O(k^\zeta R)$. Include the old disks, repeat and reflect as needed. The total radii are $o(k)$ throughout. Fixed buffers or changing between physical and lattice units only affect constants.

### Turns

For a remaining $x$ choose a diagonal unit direction $v$ with $v\cdot u(x)\ge |u(x)|/2$. We use lengths starting at $\lfloor k^{\zeta/4}\rfloor$, growing by factors $k^{\zeta/4}$ up to rounding, ending at $L_*= \lfloor c_* k\rfloor$ with a sufficiently small fixed $c_*>0$. Cap the last length at $L_*$. A segment in a chosen direction is usable when it avoids the old disks, has only genuine steps until stopped at a join, and has squared cost at most $\lambda_1$. The first segment is usable by the local test on the measure. In fact the measure in the ball of four times this length is $o(1)$, and a disk of larger radius meeting the segment would violate the local test at a radius comparable with its own.

Given a segment of length $l$ and next length $l'$, pick a turning vertex between one third and two thirds of the way along the segment. Use the two directions making angles $\pm\pi/3$ with the incoming one. Their sum is the incoming unit vector. As in [TurningPaths §3.2](TurningPaths.md), there are $\gg l$ choices at which both new directions can be used for the lattice geometry. Here is the parity detail. All paths stay within $10L_*$ of $x$, taking $c_*$ so small that this neighborhood meets at most one vertical mirror. When a child is horizontal, the incoming direction is diagonal. Choose a row off the horizontal mirrors with a label on that particular vertical mirror, if there is one. This fixes at most a parity of the row even for odd $M$. No artificial horizontal step is then used.

For either child, the possible segments are on distinct parallel lines. An old disk of radius $r$ meets at most $Cr$ of them and any edge belongs to at most one segment. All relevant centers and midpoints are within $C l'$ of $x$, by summing the earlier lengths and using the local test for larger disks as before. Taking the turn uniformly, the sum of the probabilities of hitting disks and the expected squared costs divided by $\lambda_1$ for the two children is bounded by
$$
                C k^{-\zeta}l'/l=o(1).
$$
Thus there is a choice for which both children are usable. At the final length $L_*$ use one more turn with both lengths $L_*$. At this turn also choose an endpoint on each child in the second half of its length. Its probability at any vertex is $O(k^{-2})$ because each child direction is independent of the parent direction as a vector. By (4) and $E\le Cd$ we can require both terminal errors to be $O(\delta)$, taking a sufficiently large constant. If a segment encounters the join earlier we just stop at the first such vertex. Formally one can choose the full proposed segments for the averaging, charging squared costs only on retained edges, then truncate. A path stopped before its proposed next turn needs no children.

Summing (2) along each used portion, the loss in projection is $O(\lambda_1+\delta)$. Sum over the tree, with at most a fixed number of segments since $\zeta$ is fixed. The initial projection test proves (5). This proves the asserted projected accuracy after the stated iterations, with final radius cost $O(E k^b)$.

Finally unproject the shallow sites. On an incident diagonal the projected length is at most $1+O(\delta)$ and the original length is at least $1-C\delta/k$. The projection gain in item 3 bounds each projection distance by $O(\delta)$. A fixed extra buffer ensures the incident edge is available, and at the join the same bound was assumed. This proves the proposition. $\square$
