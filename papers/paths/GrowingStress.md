# The stress bound on polynomially many intervals and the central face of every rigid core

We give two applications of [the edge estimate](EdgeDecay.md). The first is a force test that can be applied on a growing number of disjoint intervals at the same population. The second also tests **unloaded** contacts. In a true drop in this regime every rigid core of every maximizing configuration must leave a positive fraction of the population in the interior of its central face. There is a specific open hexagon that the limiting core cannot enter.

## 1. Statements

Take the setting and normalization of [BoundaryStress](BoundaryStress.md), $a=\alpha n/\ell^2\to a_*\in(1-\delta,1)$, $b=1-a_*$, with the following weakening of the deficit hypothesis:
$$
                     d(X,\ell)\le\ell^{\epsilon_*},                \tag{1}
$$
where $\epsilon_*>0$ is as in EdgeDecay. These statements concern global maximizers on the closed constraint or on the strict right trace. Choose the dense-wall orientation as in those notes. Write $K=K_{a_*}$, $z=1/\sqrt3$, $W=2\max_K(x-zy)$ in centered coordinates and
$$
             P=\{|y|<\max_K |y|,\quad
                              |x-zy|,|x+zy|<W/2\}.
$$

**Theorem 1.** All conclusions of BoundaryStress (3)–(4) and [StressRatio, Theorem 1](StressRatio.md) hold under (1). In particular, for $D_i<W<D_{i-1}$ and $c_n\to0$, the limiting vertical fraction of the stress satisfies
$$
                       Y\le\beta_i=\frac{q_i}{q_i+zp_i}.
$$

**Theorem 2.** Consider any rigid cores of such configurations, and the closed faces $P_n$ containing the center in their contact graphs with the square sides drawn as in [Directions §1](../square/Directions.md). Every Hausdorff limit $P_\infty$ of these faces is a convex polygon. Its sides are parallel to the three crystal lines, with the possible addition of pieces of the square walls. In particular
$$
       \overline P\subset P_\infty,\qquad
       \liminf\frac{\#(X\cap\operatorname{int} P_n)}n
                                   \ge \frac{|P|-|K|}{a_*}>0 .    \tag{2}
$$
All sites counted here are outside the core. As $b\downarrow0$ the lower bound on the right is asymptotic to $(2\sqrt3/\pi-1)b$. As usual one first fixes $b$ in the indicated range. The result strengthens the alternatives in [TraceClasses](../square/TraceClasses.md) for these deficits. It does not exclude a proper rigid core.

## 2. Forces in the shrinking tube

We give the changes to the proof of BoundaryStress. Use the physical signed distance $x'$ to the empirical curve $\ell\Gamma'$ of EdgeDecay, and use $I$ of radius $.02$ in normal angle about each signed crystal direction. There are no original sites at $x'<0$. The local limits of the empirical distributions and the force convergence are unchanged. Consequently the proof of (4)–(5) and (10) in BoundaryStress applies. The limiting force tensor vanishes in the open hole. On any compact part of the exterior, including the walls, the noncrystalline directions lie in disks of total radii $o(\ell)$ in physical units, for any fixed positive angular tolerance. Indeed $d/\ell$ is bounded by a negative power and the tile argument of [TurningPaths §1](TurningPaths.md) applies there. At a wall discard also the projections of shallow sites of depth exceeding $\ell^{-1/3}$, with their fixed neighborhoods, costing $O((1+d)\ell^{1/3})=o(\ell)$ by the wall estimates. These disks can be used for unweighted contact edges as well.

In the tube with normals in the middle half of $I$ the following covering holds. For every fixed angular tolerance $\gamma>0$ and fixed $R$ sufficiently large, contact edges at $x'>R$ whose angles miss the crystal directions by at least $\gamma$ can be covered by disks of total physical radii at most
$$
                         C_\gamma\ell/R+o(\ell).                  \tag{3}
$$
Use the midpoint for $x'$. Indeed at $x'_T>R/2$ in the larger arc the total triangle error in a fixed small tube is at most
$$
                C\ell/R+C\ell d/\ell^{1/20}
                                   = C\ell/R+o(\ell)
$$
by (2) and (4) of EdgeDecay. The area of the portion with orientation a fixed distance from the crystal is $o(\ell^2)$ in physical units by first cutting out an arbitrarily small fixed tube in unit coordinates and then using the exterior estimate. Apply the variation and level-set perimeter argument of BoundaryStress §3. For the two lateral sides choose normal rays in the available angular margins on which the length of the bad set at the lower tolerance is $o(\ell)$, by the area estimate and uniform curvature bounds. The outer side of the resulting curvilinear rectangle has the same estimate for a suitable fixed-range cutoff. The bad length on the inner side is bounded by the outer one and the relative perimeter, by projection along normal segments. The whole perimeter bound and the disk cover follow as there. All triangles in the test are original Delaunay triangles with the radius bound in EdgeDecay §2. In particular the argument does not count exact empty unit disks as strictly open places for a replacement.

## 3. The tangent law at the empirical level

Sample a uniform proportional arclength on $\ell\Gamma'$ and rotate as in BoundaryStress §4. The same local compactness and stationarity proof applies, marking the original triangles at heights above ten, with any fixed extra buffer if needed, and the forces when present. One can record all triangles at heights above five with centers staying in the tube, then restrict to heights above ten in the limit. At the interior of the selected arcs, the first moment in [FreeEdge (1)](FreeEdge.md) is finite almost surely in the conditional laws, in the expectation-per-unit-length convention there. Indeed apply EdgeDecay (2) first on fixed bounded test windows as in BoundaryStress (11), then exhaust. The bounded-height part has bounded local counts. A covering radius of one holds above height one. Along normal rays beyond height $R$ the mean variation of angle up to the fixed exterior, integrated over compact subarcs, is at most $C/R+o(1)$ by the sum in §2 and the tubular coordinates. Hence the almost sure bulk orientation is again the prescribed one, using the ray limit from the finite first moment.

The linear reward now has the expansion
$$
               \ell(U-\sigma)=A(s')x+o(1)
$$
on each bounded window by EdgeDecay (5), where $s'$ denotes proportional arclength, $A(s')$ is the positive limiting normal derivative, and $\sigma$ here denotes the minimum empirical potential. As in BoundaryStress §4, every finite list of strict changes in the support whose net count is zero has total limiting reward at most zero. This comparison uses arbitrarily close patterns on positive arclength fractions, so they can be placed disjointly with repetitions. Only boundedly many sites are changed and the quadratic term after scaling is $O(\ell/n)$. Insertion in the negative half-plane and deletion in the positive half-plane provide both signs of count changes. Thus one common finite price $\lambda$ makes all the limiting configurations optimal for finite strict changes with reward $x-\lambda/A(s')$ at almost every selected $s'$. The sites lie above the new level, and all points above it have a site within one, by the one-point tests. The price shift is bounded, so the far-field hypotheses of FreeEdge are preserved.

At almost every position where the normal angle differs by less than $.01$ from one of the signed lattice directions the tangent is parallel to no lattice vector. FreeEdge now forbids any bi-infinite tangential unit chain in this local law, **even without marking forces**. For a positive contact force in the law, the tangency and local balance arguments of BoundaryStress §5 force just such a chain. Together with (3) and the tangency of the limiting tensor this proves vanishing of the stress on those arcs, exactly as there. The distributional inequalities of BoundaryStress §6 extend it to the full boundary. The arithmetic and flux tests of StressRatio can now be used without change. This proves Theorem 1. $\square$

## 4. The shape of the central face

A rigid core means a nonempty subconfiguration with only the zero feasible first-order velocity under its own contact and wall inequalities. By [Directions §1](../square/Directions.md), the faces of its embedded graph are convex polygons with strictly turning boundaries. The open interior of a face has no core vertex. Since all original points are outside $\ell\Gamma'$ and $\Gamma'\to\partial K$, the central face contains each compact subset of the interior of $K$ eventually. For example shrink $K$ homothetically by any fixed positive amount. Contacts of length $1/\ell$ cannot reach the smaller set. Thus $K\subset P_\infty$ and the polygons have a common positive inradius for all large indices.

On the part of $\partial P_\infty$ off $K$ and the walls, almost every tangent is a crystal line. To see this, work on a compact subarc with positive clearance and use the exterior disk cover in §2. In physical coordinates a disk of radius $r$ meets at most $2\pi r$ length of a convex polygon boundary, by applying monotonicity of perimeter to its intersection with the disk. Hence the total length of edges off the indicated directions tends to zero in unit coordinates for every positive tolerance. At a point of unique supporting normal all nearby edges on the approximating polygons have normals close to that one, by compactness of supporting lines. If the tangent there were different from the three lines a whole subarc would violate the length estimate. This proves the assertion. On a convex curve the normals are cyclically ordered. Thus this part of the boundary is covered, apart from a set of arclength zero, by straight faces with one of the six signed normals perpendicular to the crystal lines. Each such normal gives at most one face of the convex body. The portions on the walls are covered by at most four additional segments or points.

We next show that no open arc of $\partial K$ with normals in the interior of the middle half of a selected $I$ can be part of $\partial P_\infty$. Suppose there is one. Restrict to a shorter compact arc of positive length inside it. All edges of the central faces near this arc make angles bounded away from the crystal directions for large indices, since the normal is within $.01$ of a crystal direction and the curve has unique tangent. They are contact edges, away from the walls. Their total length in physical units is at least $c\ell$, by convergence and projection onto a tangent. By (3) and the disk length bound at least $c\ell/2$ of this length is within a fixed physical distance $R+2$ of $\ell\Gamma'$ for sufficiently large fixed $R$. Here first use an arc with an extra margin inside the indicated angles, so that the normal footpoints lie in the range of (3).

It follows that with probability bounded below the sampled pattern of §3 sees a vertex on this part of the central face within a fixed distance of the origin. In detail, each of order $\ell$ such vertices is seen on an arclength fraction at least $c'/\ell$, and the number in the window is bounded by separation. In the limit such an observation gives a two-sided infinite chain parallel to the local tangent. To justify the passage, for any fixed number of successive edges on each side their angles converge uniformly to the tangent at the sampled footpoint, by the supporting-line comparison on the compact smooth arc. The edges have length one and stay away from wall edges. Use closed events for the first vertex in a fixed enlarged disk and the finitely many neighbors with angular tolerance tending to zero. Weak convergence, followed by decreasing tolerances and increasing the number of neighbors, yields positive probability of a full chain. This contradicts §3.

Finally, if a point of $\partial K$ belongs to $\partial P_\infty$, its supporting normal on $P_\infty$ is unique and is the normal of $K$ there, since $K\subset P_\infty$ is smooth. In each open sector of normals between consecutive crystal **side normals**, the set of angles where the support point of $K$ is also on $\partial P_\infty$ is closed relative to the sector. It is open there as well. Indeed the finitely many straight faces described above cannot meet such a point, by the normal condition and positive distance to the square walls. In a neighborhood missing those closed faces the boundary lies on $\partial K$, since any nonempty relatively open portion outside $K$ would have positive length. Thus a neighborhood on $\partial K$ is common to both boundaries, for example by their radial graphs about the origin. Each sector contains a middle interval of the excluded normal angles. It follows that the common set in every open sector is empty. The remaining six normal angles contribute at most six points by strict convexity of $K$. This proves the polygon assertion.

Every side inequality of this polygon contains $\overline P$: for a crystal normal this follows from containment of $K$ and the definition of $P$, and for a wall it follows from the small size of $K$. This gives the first part of (2). Every compact subset of $P\setminus K$ lies in the open faces eventually, so empirical convergence to density $1/a_*$ there gives the count in (2) by exhaustion. Strict positivity follows from the smooth positive curvature of $K$. By [HoleWidth §2](HoleWidth.md) its radii are uniformly asymptotic to $\sqrt{b/\pi}$. The corresponding regular circumscribed hexagon has area $2\sqrt3\,b/\pi$, giving the last assertion. $\square$

## 5. A growing number of windows at each population

Fix finitely many steps and compact subintervals of their interiors as in [StressRatio §5](StressRatio.md), all sufficiently near saturation. Take $\epsilon_*$ common to the compact ranges. For every $0<\epsilon<\epsilon_*$, at every sufficiently large population $n$ and for each integer $1\le r\le n^{\epsilon/2}$, there are $r$ mutually disjoint interior intervals per step, of widths $O(r^2/n^2)$, each with the following property.

* Either there is a true jump with the core restriction (2) on **every** optimizer and every rigid core there, or regular points with normalized pressure at least $c\sqrt n/r$ carry continuous loss at least $nr/2$.
* In either case, any normalized nonnegative self-stress at the jump, or the derivative equilibrium at those regular points, satisfies $Y_n\le\beta_i+o(1)$ in the axes for that optimizer. All limits also have zero stress on the closed hole. With zero limiting body term the open hexagon $P$ has zero stress as well.

In the jump assertion one can take a uniform positive lower bound for the fraction in (2), since the limiting parameters belong to a fixed compact set. Every optimizer at a jump has a rigid core by the criterion of [Paper II](../polytopes/SeparationPolytopes.pdf), also proved by successive strict openings in [FrontLock §4](../square/FrontLock.md).

For the claims, use the translated grid choice in [HoleWidth §6](HoleWidth.md) with $g=\alpha k-m\asymp r/m$. At $1/L_*$ there is a competitor with $d=O(r)$. Take the second spacing $1/(L_0-Hr^2/m^2)$, with $H$ a sufficiently large fixed constant. The endpoint bound (5) of HoleWidth gives $d\ge c\sqrt H\,r$ there. The reference score changes by $O(n m(r/m)^2)=o(nr)$ over the interval. Thus the loss exceeds $nr$, and both spacings are internal and ordered with the asserted widths. Distinct $m$ give disjoint intervals since the side errors are $o(1)$. The first loss of $nr$ uses only configurations with $d=O(r)$ up through the starting value of any jump that crosses that loss, so (1) holds. In case of any jump before reaching this loss, take the first one and apply Theorems 1 and 2. Otherwise the logarithmic width is $O(r^2/n^{3/2})$, so regular points at pressures below $c\sqrt n/r$ contribute at most $nr/2$ with $c$ small. The rest have $c_n=O(r/\sqrt n)=o(1)$ in the notation of BoundaryStress. Theorem 1 applies as stated, proving the alternatives by subsequence compactness.

The geometric restrictions on the two alternatives are different. At a jump the central polygon concerns the actual contact graph of a rigid core. In a continuous loss only the restriction on the limit of suitably normalized forces has been shown. That restriction alone does not decide the number of genuine jumps.
