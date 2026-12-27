# A small uniform matching error outside a controlled number of sites

Use physical lengths and unit separation. In a square of scale $R$ with total Delaunay length error $E=o(R)$, the root mean square lattice matching estimate of [PhaseRigidity](PhaseRigidity.md) has order $E/R$. We show that **the same order holds pointwise** outside $O(ER)$ sites. This is useful when joining a new patch along a side. We can keep the pointwise accuracy and leave only $O(E)$ exceptional sites at the join on average. The proof uses separation in two different lattice directions through each tested site.

## 1. Statement

Write $Q_R(a)=a+[-R,R]^2$. Let $R$ be sufficiently large. Suppose $Q_{1000R}$ is filled by Delaunay triangles of a unit-separated set, with circumradii at most one. It is enough that these conditions hold with a fixed buffer. Write
$$
    \eta_T=\max_{e\subset T}(|e|-1),\qquad
    E=\sum_{T\cap Q_{1000R}\ne\varnothing}\eta_T,\qquad
    \delta=E/R .
$$
Here $|e|$ denotes the length of a side. Take $\delta\le c$ for a sufficiently small absolute $c$. All squares are concentric unless a center is indicated. Use the usual unit triangular lattice $\Lambda$.

**Theorem.** There is a direct isometry $A$ with the following properties on $Q_R$.

* The root mean square class error of the lattice coordinates relative to $[A]$ on $Q_{5R}$ is at most $C\delta$ in the convention of PhaseRigidity.
* Except in at most $CER$ unit squares, the old points and the lattice $A^{-1}\Lambda$ match locally with error at most $C\delta$. This means that every point of either set in a remaining square has a point of the other set within that distance. The matches are unique and agree wherever compared. The exceptional squares may be enlarged by any fixed amount with a change of constant.

One can use any predetermined fit satisfying the first assertion, with constants depending on its bound. The exceptional count then concerns genuine mismatch. In particular there is no additive term of order $R$ needed when $E$ is small.

## 2. Keeping the angular error separate

If $E$ is below a sufficiently small absolute constant, [FreeEdge §4](FreeEdge.md) gives the result without exceptions on the smaller square, using fixed enlargements. Indeed the estimate there is valid on any fixed smaller concentric square after first working with ample buffers. On complete stars it also bounds the class error of the affine coordinates on triangles. The same fit can be used on $Q_{5R}$ by starting at a larger scale or comparing a fixed chain of overlapping fits. For $E=0$ the development itself is a rigid motion. Henceforth assume $E$ at least a fixed positive constant.

By PhaseRigidity choose the root fit $A$ on $Q_{10R}$ with root mean square class error at most $C\delta$. Here on each triangle the affine map to an equilateral triangle has polar rotation used for the rotation component, and the affine value itself for the second component. The bounded-scale hypothesis follows from the local development as in [LatticePhases §5](LatticePhases.md). Use the fitted rigid coordinates so that the reference is the identity, allowing the original square to be rotated. Put
$$
                       \lambda=\sqrt{\delta}.
$$
The following consequences of [ExteriorCoordinates §§3–6](ExteriorCoordinates.md) will be used in this single interior chart.

1. There is a map $P$ from the physical side to lattice coordinates on a buffered square, with
$$
         \|DP-I\|_\infty\le C\lambda,\qquad
                   |P(x)-x|\le C\lambda R .                      \tag{1}
$$
Here a buffered square can be taken to contain $Q_{4R}$ with the original axes. The map has an inverse on $Q_{3R}$. Outside disks of total radii $C E/\lambda$ in either set of coordinates it sends actual triangles to elementary lattice triangles, with any fixed buffer on the regions where this is needed.
2. With $P^{-1}(Z)=Z+u(Z)$ on lattice vertices, the genuine nearest edges off those disks satisfy
$$
                 \sum |\Delta u|^2\le C\lambda E .                \tag{2}
$$
3. For any prescribed small $\zeta>0$ one can choose the lift of $P$ so that
$$
                  \#\{Z\in Q_{3R}:|u(Z)|>C_\zeta\delta\}
                                                   \le\zeta R^2 . \tag{3}
$$
These statements hold for small enough $\delta$ depending on $\zeta$. We fix $\zeta$ as an absolute constant below.

Here are details of the reduction to the cited estimates. Use the measure putting $\eta_T$ at each barycenter and the bad-square test there with threshold $\lambda r$ at radius $r$. In the notation of that proof the factor $K$ is $\delta^{-1/2}$. All constants in the covering, angle, and filling estimates are uniform when it is large. Indeed every bad radius is at most $E/\lambda=\lambda R$, and the disks have that same bound on their **sum** of radii up to an absolute factor. Their radii are at least one. Parent fits at successively doubled scales down to retained tiles give the rotation estimate and the sum of squares in (7) there. In this case the root fit is fixed, with no period correction. Explicitly, at each scale $r$ the contributing masses $M_i$ are bounded by $C\lambda r$ with sum $O(E)$, and the sum of squared changes of rotation times tile area is bounded by $C\sum (M_i/r)^2\le C\lambda E/r$. Summing the square roots and including unit-scale errors proves (2) after inversion. The filled map of §4 there uses only the local fits off the disks and at scales larger than their bad radii. There is no need for the optional reflection averaging. All these constructions use enlarged squares well inside the given one. The lift exists on the buffered square by simple connectivity.

For clarity, the real-value estimate used in (3) does not follow just from the derivative bound $O(\lambda)$. On the physical side the integral of the absolute symmetric part of $D(P-I)$ **off the disks** is $O(E)$ by the metric identity and (2) in the triangle coordinates before inversion. A random segment in a square of comparable size meets the disks with probability $O(\lambda)$ and has expected integral of this bound $O(E/R)$. These are the segment estimates in §5 there. Three separated anchors tested by these segments give a single infinitesimal rigid motion approximating $P-I$ to $O_\zeta(\delta)$ except on an arbitrarily small fixed fraction of the square. On a common fraction arbitrarily close to one, $P-I$ is within $O_\zeta(\delta)$ of a lattice translation by the class estimate, since the chosen rotations there are near the identity. As in that section, a nonzero infinitesimal rotation with coefficient $\omega$ takes the square to a square of scale $|\omega|R$. The area fraction of this image within $O_\zeta(\delta)$ of the lattice is at most $C_\zeta\delta^2(1+(|\omega|R)^{-2})$. Thus $|\omega|R=O_\zeta(\delta)$, and a **single** lattice translation gives the small real error on the common fraction. The case $\omega=0$ is immediate. Together with the derivative bound this proves (1), and inversion is valid by contraction.

To pass the area statement to vertices at the finer tolerance $\delta$, discard all triangles meeting the disks with a fixed buffer. They occupy area $O(\lambda^2R^2)$, negligible for the fixed exceptional fraction. On each remaining triangle $P-I$ is affine. A vertex with error above twice the area tolerance requires a fixed positive fraction of the area of an incident triangle to exceed that tolerance, by taking the largest vertex value in norm and using barycentric coordinates near it. Areas are bounded below and overlaps bounded. On taking the initial exceptional fraction sufficiently small this proves (3). The same reasoning works if $\delta R$ is bounded. The prescribed dimensions of the buffers in the theorem permit all these shrinkages, for instance the real lift test can be made on $Q_{5R}$ after filling on $Q_{6R}$ and using fits up to scale $10R$.

## 3. A turn and two exceptional lines

On the lattice side in $Q_{3R}$ mark an entire lattice line in one of the three directions if it meets a discarded disk with a fixed buffer, or if the squared sum of changes on its retained edges is greater than $\delta$. Per family the number of marked lines is at most
$$
              C E/\lambda+C\lambda E/\delta\le C\sqrt{ER}.        \tag{4}
$$
The first bound counts parallel lines at fixed spacing, the second uses (2). Along any unmarked line, in either unit direction $v$, and on any segment inside the square,
$$
                v\cdot u(\text{start})
                    \le v\cdot u(\text{end})+\delta/2 .           \tag{5}
$$
Indeed each step has length at least one in the actual packing, so the negative part of the projected increment is at most $|\Delta u|^2/2$.

Take a vertex $Z$ in $Q_{2R}$ on an unmarked line in direction $v$. Start along $v$ and turn after a uniformly chosen integer number of steps between $R/10$ and $R/5$. At the turning point use both outgoing directions $v_1,v_2$ at angles $\pm\pi/3$ to $v$. They satisfy $v_1+v_2=v$. Each of their lines is marked with probability $O(\sqrt\delta)$ by (4), since a specified line fixes the turn. Choose also an endpoint on each line after a number of steps in the same range, with uniform choices. Each of these endpoints has probability at most $C/R^2$ at a specified vertex, since the two successive directions are linearly independent. Hence by (3), for sufficiently small fixed $\zeta$ and then $\delta$, there is a choice with neither line marked and both endpoint errors at most $C_\zeta\delta$. Apply (5) up to the turn, then add the two outgoing comparisons. This proves $v\cdot u(Z)\le C\delta$. Starting in direction $-v$ gives the opposite bound.

Thus **two unmarked lines** suffice for $|u(Z)|\le C\delta$. Points failing the test lie on intersections of two marked lines and there are at most $CER$ such points by (4). Disks with their buffers cost at most $C(E/\lambda)^2=CER$ in area or site count, on both the physical and the lattice sides by (1) and separation. Outside them the inverse gives exactly the actual sites. Every physical point in $Q_R$ still has its label in $Q_{2R}$ by (1). A failed lattice vertex and its physical inverse cost only a bounded number of unit squares even with fixed buffers. This proves the second assertion.

Finally, two fits of the prescribed quality agree, modulo a lattice isometry, to $O(\delta)$ on the working square and $O(\delta/R)$ in rotation, by [LatticePhases (3)](LatticePhases.md) on the overlap. This proves the assertion about the choice of fit. $\square$

In particular, on a candidate line segment of length comparable with $R$, translated normally through an interval of length comparable with $R$ in the smaller square, the expected number of unit squares failing the local match within any fixed distance of that segment is at most $CE$. The translation need not be chosen independently in different squares. Linearity gives the bound on the sum across a whole strip.
