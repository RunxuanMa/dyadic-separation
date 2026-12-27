# Making lattice labels single valued off small disks

A coordinate known only modulo lattice isometries need not label a long path, even if its mean squared error is small. Here we make one choice of the labels, agreeing on crossings, periods and reflections. The cost in the sum of squared edge changes has **no logarithmic factor**. The deformation need not be small in absolute value at every site. The proof first fills the defects by a field with values modulo translations. Three test segments on a large square then fix its real lift.

## 1. Statement for the reflected crystal

Use the reflected triangulation in [ReflectedFans §1](ReflectedFans.md), with the linear estimate of [PhaseRigidity](PhaseRigidity.md) in place of the logarithmic one. Let $s=\sqrt3,\ \alpha=s/2$. We work on a fixed finite number of reflected cells in the plane. Lengths are in units of the required separation. The physical side $\ell'$ includes the generic perturbation of size $O(m^{-4})$. We assume
$$
              |\ell'-m|+|\ell'-\alpha k|\le c_*,                  \tag{1}
$$
where $m,k$ are positive integers, $m$ is sufficiently large and $c_*$ is a small absolute constant. We use a fixed closed exterior region, with fixed buffers throughout, in coordinates divided by $\ell'$. For example it may be the complement of open disks of small fixed radius about $(1/2,1/2)+\mathbb Z^2$, restricted to these cells. More generally use the complement of translates of a small convex hole with both reflection symmetries, with a fixed positive clearance. All estimates may depend on these regions and the number of periods. Work also on nested slightly larger exteriors and systems of periods, so squares of radii $c m$ and their fixed enlargements are available around each point needed, for some $c>0$. Use the same conventions on the label side, dividing by $m,\alpha k$ in the two coordinates.

As in ReflectedFans we assume that the reflected triangulation has uniformly bounded shape constants and
$$
                      \sum_T b_T\le C d,\qquad d\ge1,             \tag{2}
$$
on the buffered region, where $b_T$ is the largest absolute error from one of its three lengths. There are $O(d)$ exceptional unit neighborhoods, including those where the triangulation does not reflect, special corner stars and added sites. We use the reflected fan properties there outside the exceptions. In applications $d=1+((\mathcal B_n-S)/n)_+$ and these hypotheses follow from [WeightedSurface](WeightedSurface.md) and [OuterResonance §1](OuterResonance.md) wherever the weight is bounded below by a fixed positive constant.

**Theorem.** Fix any small constant $\eta>0$. Suppose $d\le c_\eta m$, for $c_\eta>0$ small enough. After a possible axis interchange, in the lattice of one parity
$$
          Z_{ij}=(i/2,\alpha j),\quad i+j\equiv e\pmod2 ,
$$
discard disks of radii at least one of total radii at most $\eta m$. On the remaining exterior there are reflected sites $Z+u_Z$ with the indicated labels, respecting periods and mirrors. On nearest lattice edges with retained endpoints in the exterior,
$$
     \max |\Delta u|\le C_\eta d/m,\qquad
                  \sum |\Delta u|^2\le C_\eta\, d^2/m .           \tag{3}
$$
Each retained edge can be given a fixed buffer free of the original exclusions by enlarging the disks. Every nearest diagonal is of physical length at least one. The same holds for a horizontal edge away from the mirrors. In particular we need no assumption of a global continuous lattice development along paths winding around the holes.

More precisely, locally on the buffered exterior a real continuous coordinate $P$ with
$$
                \|DP-I\|_\infty\le C_\eta d/m,\qquad
                   |P(x)-x|\le C_\eta d                            \tag{4}
$$
gives the labels and agrees on overlaps. It sends the physical mirrors to the corresponding mirrors of the rectangle of sides $m,\alpha k$. The inverse on the target exterior is unique in the working region. The disk exclusions are needed for the agreement with actual sites and for (3). No distance inequality is imposed on the artificial filling.

## 2. Initial frame and local errors

Let $\Lambda$ be the triangular lattice with unit horizontal period and a vertex at zero. On each triangle $T$ use an orientation preserving affine map $F_T$ to a unit elementary triangle of $\Lambda$, with polar rotation $U_T$. The classes of $(U_T,F_T(x))$ are as in [LatticePhases §§2,5](LatticePhases.md). Let $\nu$ charge $b_T$ at its centroid and charge one for each exceptional neighborhood. Enlarge by reflected copies of the measure so it is symmetric and periodic. Its mass on the working region is $O(d)$. Put $Q_r(z)=z+[-r,r]^2$. By PhaseRigidity and the bounded-scale argument of LatticePhases §5 the least root mean square class error on each square of radius $r\ge1$ is
$$
                        \le C\,\nu(Q_{40r})/r .                   \tag{5}
$$

Put $\delta=d/m$. On a fixed connected cover by squares of radius comparable with $m$, use (5) and the isometry comparison of LatticePhases (3). Comparing also on their translates and reflections, the period and axial argument of [ReflectedFans §1](ReflectedFans.md) gives a single global comparison with root mean square error $O(\delta)$. Its rotation and translation can be corrected to identify the two mirrors exactly, placing the target lattice at $\Lambda_e=\Lambda+(e/2,0)$ as in LatticePhases §6. We express all target coordinates in this corrected frame. The comparison is the identity. The classes still allow translations in $\Lambda$ and rotations by multiples of $\pi/3$ about a vertex of $\Lambda_e$. The period discrepancies have size $O(\delta)$. By (1) the period vectors are exactly $(2m,0),(0,2\alpha k)$ on the label side. In particular for
$$
                      B=\operatorname{diag}(m/\ell',\alpha k/\ell')
$$
we have $|B-I|\le C\delta/m$. The same $O(\delta)$ class comparison with the identity holds on every square of the finite cover. Its constants do not use a factor depending on $m$.

## 3. Exceptional disks and the angle estimate

Choose a large fixed $K$ and set $\lambda=K\delta$. We take $\lambda$ sufficiently small after fixing $K$. Call a square of radius $r\ge1$ bad if
$$
                         \nu(Q_{40r}(z))>\lambda r.               \tag{6}
$$
Consider centers in a slightly enlarged working region and radii up to a fixed small multiple of $m$ permitted by the buffers. All bad radii are at most $C m/K$. A fixed enlargement of every bad square can be covered by disks of total radii at most $C d/\lambda=C m/K$. Indeed greedily select disjoint $Q_{40r}$, in decreasing dyadic size classes using a maximal disjoint family in each class. Every remaining one meets a selected square of at least half its radius, and the selected radii sum to at most $C d/\lambda$ by (6). Throughout we use fixed enlargements, including the ones needed below, **before** choosing $K$.

At a point with no bad square centered there, at all scales $r$ from one to the fixed macroscopic scale we have (5) bounded by $C\lambda$. Compare the fitted isometries over successively doubled squares, up to the global comparison. The rotation change in each comparison is bounded by $C$ times the sum of the two errors divided by the smaller radius, by LatticePhases (3). Thus on choosing representatives near the identity rotation, the rotation at scale $r$ differs from $I$ by at most $C\lambda/r$. The same conclusion holds if the test is passed only from that scale upwards. At unit scale, off the enlarged exclusions, the triangle maps themselves can be used with error $C\lambda$ in derivative and value modulo translations relative to the fit. Indeed their length errors and those within a fixed local buffer have sum $O(\lambda)$ by the test, so the bounded patch argument of LatticePhases §5 applies. Consistently choosing the rotations near $I$ makes the values of neighboring maps agree along the common edge modulo $\Lambda$. This follows also by taking the adjacent elementary triangles across that edge, which changes the two rotations by at most $C(b_T+b_{T'})$ relative to each other.

With a fixed extra buffer on the exclusions the following stronger estimate holds:
$$
                       \sum_T |DF_T-I|^2\le C\lambda d,           \tag{7}
$$
where we sum **only over retained triangles**, with the rotations chosen as above. To see it, subdivide each of the fixed macroscopic squares into dyadic tiles down to sides between one and two. Fit on concentric squares of radius the side $r$ of a tile. On chains to retained leaves, write $M_i=\nu(Q_{40r}(z_i))$ at the tile center. Then $M_i\le\lambda r$ since otherwise a fixed enlargement of the bad square covers the leaf. At each scale $\sum_i M_i\le C d$ by bounded overlap. The change of rotation from parent to child, measured in $L^2$ over the retained leaves, is at most
$$
          C\left(\sum_i(M_i/r)^2\right)^{1/2}
                              \le C\sqrt{\lambda d/r},
$$
including the parent contributions by bounded multiplicity. Here the area factor cancels the squared inverse radius from rotation comparison. The root contribution is $O(\delta)$ in $L^2$. The bottom comparison with the actual triangle maps contributes $O(\sqrt{\lambda d})$ by the local error sums, each $O(\lambda)$, of total $O(d)$. Sum the geometric series in $r^{-1/2}$ and use the lower area bound for each triangle. One may integrate on the whole of each retained triangle by having included its diameter in the buffer. This gives (7) as in PhaseRigidity §6.1, now using the linear estimate at all scales.

## 4. Filling in coordinates modulo translations

Define the scale at a physical point $x$ by
$$
       r(x)=\max\big\{1,\ \sup_{(z,t)\ {\rm bad}}
                         (t-|x-z|/100)\big\}.                     \tag{8}
$$
Here $(z,t)$ describes the center and radius. The scale is $1/100$-Lipschitz, is one outside the enlarged exclusions and is at most $\max(1,Cm/K)$. Use (8) on the periodic reflection system, so the scales agree at reflected points. The fixed enlargements and buffers can be chosen so large that the local definitions on the working region use exactly the same tests as on this periodic system. At any center $x$, all radii strictly larger than $r(x)$ up to the fixed macroscopic scale pass the test.

Take points $x_i$ with disjoint balls of radii $r_i/10$, $r_i=r(x_i)$, maximal on a buffered region. Balls of radii $r_i/2$ cover the required region, because intersecting small balls have comparable radii by Lipschitz continuity of the scale. Balls of radii $r_i$ have bounded overlap, again by comparability and disjointness. Use the weights $(1-|x-x_i|/r_i)_+$ normalized to sum to one. At each point the participating radii are comparable with $r(x)$ and weight derivatives bounded by $C/r(x)$. Fit isometries $A_i$ on $Q_{10r_i}(x_i)$. By §3 all their rotations can be taken within $C\lambda/r_i$ of $I$, and on any overlap of the weight balls the values of the two maps differ modulo $\Lambda$ by at most $C\lambda$, using (5) and LatticePhases (3) on the larger squares.

Average the values $A_i(x)$ modulo translations by lifting all participating values locally to a common small disk and using the ordinary weighted average. This defines a continuous map into $\mathbb R^2/\Lambda$. For clarity, when $\lambda$ is sufficiently small, translating the first participating value determines uniquely the nearest translate of each other value, and all pairwise differences so obtained have size $O(\lambda)$. The result is independent modulo $\Lambda$ of the initial translate and of the first index. This also works locally at a change of the participating set, by including the closed weight balls through the point. In a local lift the derivative differs from $I$ by at most $C\lambda$, by the derivative bound on the weights and cancellation of their derivative sum.

Where $r(x)<2$ the actual triangle maps give a continuous coordinate modulo $\Lambda$, with derivative within $C\lambda$ of $I$ and values within $C\lambda$ of this average. Indeed the test at radius three passes there and gives the required local patch by the unit-scale argument of §3. Use the same argument on a fixed larger patch to compare with the participating $A_i$. Interpolate to the actual coordinate with coefficient $(2-r(x))_+$ by the same lifting rule. This changes the derivative estimate only by a constant and gives agreement with the actual coordinate for $r(x)=1$.

We can insist that this filling respects the two mirrors and the periods. For this, choose the centers on the torus of physical periods, using also the translated charts in the plane with target shifts $Bt$ for physical translations $t$. On fibers modulo translations these target shifts belong to $\Lambda$. The choices used for a chart and its period copies are compatible with the local fit and near rotation. Take the mean of the four maps obtained by reflecting both the domain and target in the two axes. These maps are pointwise within $C\lambda$ modulo $\Lambda$, as follows. A reflected fitted square has error $O(\lambda)$ for the reflected coordinate data. The exceptional area where these data could disagree with the original data is at most $C\lambda r_i$ in the fitting square, by (6) at the larger scale. This costs less than a small fixed fraction of an overlap disk and can simply be omitted in comparing the fitted maps by (3) of LatticePhases. Thus values at the common point are within $C\lambda$ modulo $\Lambda$. The actual maps used in the interpolation region reflect exactly by the local properties. Reflection of the target preserves $\Lambda_e$ as well as $\Lambda$. The four-map average therefore works by the same lifting rule and leaves the actual coordinate unchanged outside the exclusions. Denote the result by $\bar P$. It satisfies the derivative estimate in local lifts, even inside the discarded regions.

## 5. Choosing real lifts by testing a triangle

On each of a fixed finite mesh of overlapping macroscopic squares of radius comparable with $m$ in the exterior, take any continuous lift and subtract $x$, obtaining $W$. The lift exists since the square is simply connected. We show that a **single** lattice translation makes
$$
             |W|\le C\delta \quad\text{on at least } 1-\zeta
                  \text{ of the square by area},                 \tag{9}
$$
for a small fixed $\zeta>0$ chosen to accommodate all overlaps. The constants in this paragraph may depend on $\zeta$ and the mesh. Take $K$ sufficiently large depending on them.

For two uniform points in this square the probability that their segment hits the disks is at most $C/K$. For a disk of radius $R$, given the first point at distance $l>2R$ from the center, the possible directions have angular width $O(R/l)$. Integrating gives $O(R/m)$ including the near points. Also for any nonnegative density $f$ on the square the expected line integral on the segment is at most $C m^{-1}\int f$. Indeed along the first half of the segment one may condition on the second endpoint, with the first still having interpolation coefficient at least $1/2$, and conversely on the other half. These estimates hold up to fixed constants also with either or both endpoints restricted to fixed positive area fractions.

Off the disks, in direction $v$ of norm one,
$$
              |v\cdot DW v|\le C(b_T+|DF_T-I|^2)
$$
by polar decomposition and the cosine identity. The right side has integral $O(d)$ by (2), (7). Thus except for an arbitrarily small fixed proportion of pairs,
$$
       |(W(y)-W(x))\cdot(y-x)|\le C\delta |y-x|                  \tag{10}
$$
by testing segments avoiding the disks and applying Markov's inequality. This uses a single real lift along a whole segment. It makes no assertion about the total variation of the transverse component.

Take three anchor points in small fixed subdisks guaranteeing a triangle of area comparable with $m^2$. By averaging they can be required to satisfy (10) pairwise and with a common fraction $1-\zeta/4$ of the square. Interpolate their values affinely. The symmetric part of the linear coefficient is $O(\delta/m)$ by (10) on the three sides, which determine the symmetric form with uniformly bounded inverse after scaling. The remainder of the linear coefficient is $\omega J$, with $J$ the right-angle rotation. At every common good point there are two well-separated directions towards the anchors (use the area bound on the triangle), so (10) gives
$$
                      W(x)=a+\omega J x+O(\delta)
$$
there for one $a\in\mathbb R^2$. This is the real projection argument of [DiagonalChannels §3.1](DiagonalChannels.md).

On a fraction $1-\zeta/2$ of the same square we have $\operatorname{dist}(W,\Lambda)\le C\delta$. Indeed the enlarged disks have area at most $C m^2/K^2$. Use (5) at the macroscopic scale with the global frame from §2 and the agreement with the actual triangle maps elsewhere. On points of small class error the matching rotation has to be the near-identity choice by uniqueness. It follows by the similarity comparison in LatticePhases §2 that
$$
               m|\omega|\le C\delta,\qquad
                       \operatorname{dist}(a,\Lambda)\le C\delta
$$
in the fixed bounded system of periods. Explicitly, if the disk of values of $a+\omega Jx$ has radius comparable with $m|\omega|$, the fraction lying within $C\delta$ of a lattice vector is at most $C'\delta^2(1+(m|\omega|)^{-2})$ when $\omega\ne0$, by counting lattice points. That fraction is bounded below, giving the claimed bounds. This proves (9).

Choose the mesh so neighboring squares intersect in at least a fixed fraction of each area, including all overlaps used for identifications. One can use a regular mesh with spacing half the side of a square, and all relevant reflected and translated copies, taking the spacing to divide the physical side. Use only squares with the required buffers. Take $\zeta$ smaller than a quarter of the least positive overlap fraction. By (9) the translated lifts agree exactly on every overlap, since their difference is a lattice vector constant on the connected intersection and small at a common good point. Comparing translated squares and reflected squares works in the same way, since $Bt-t=O(\delta)$ for the finitely many period shifts under consideration. This yields a **real** coordinate $P$ obeying the reflection and period rules, even around the holes. Its derivative bound and (9) imply (4).

## 6. Inversion and edge estimates

On each macroscopic square the map is the identity plus a function of Lipschitz constant $C\lambda<1/2$. On the buffered system any two sufficiently close points, say at distance at most $c' m$, are covered by such a square by taking the mesh sufficiently overlapping. More distant points have distinct images by (4) with small $\delta$. Every point of the required label exterior has an inverse in the buffered system. One may solve $x=z-(P(x)-x)$ by contraction on a small fixed multiple of $m$ about $z$, using (4) and the buffers. Hence the maps respect the mirror lines in both directions. The sign of the side of each mirror is also respected, by local closeness of the derivative to $I$ and (4) away from the mirror.

Cover the images of the enlarged disks by disks of comparable radii, using the Lipschitz bound inside buffered squares. Include fixed further enlargements for the inverse images of neighboring label edges, and also the reflected copies in the bounded system. The final sum of radii is at most $C m/K$, which is at most $\eta m$ on choosing $K$ large enough. The constant in this covering is independent of $K$. A lattice vertex outside them is the image of an actual reflected site since locally $P$ takes whole triangles to elementary lattice triangles. An edge then uses the inverse affine map on an incident triangle. Thus (7) and the uniform $C\lambda$ derivative error of the actual triangles give (3), using bounded edge multiplicity. The physical length assertions follow as in ReflectedFans §1.2. A diagonal meeting a mirror can have its normal length increased by projection. No artificial step across a sparse mirror is diagonal. A horizontal edge in the interior has no projection modification. The exact real mirror identifications just proved suffice here even if a displacement in (4) exceeds a lattice step. This finishes the proof. $\square$

The filling resolves the possible integer shifts of the coordinate on separated good patches. The estimate $C_\eta d^2/m$ in (3) is for angular and length errors **together** outside the specified disks. It provides no estimate of the score at an actual threshold without a separate analysis of the packing.
