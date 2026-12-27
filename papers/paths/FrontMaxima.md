# Strict local maxima with a fourth-root loss at every large population

We use the original distance sum $S$ and the square. At every sufficiently large population, near the global optimum on the scale of [BendingScore](BendingScore.md), there are many **strict local maxima** at which the separation can be increased, and the optimal score in a neighborhood decreases like the fourth root of the increment. This is a local statement at each finite population. For the geometry of the opening we use [FrontDepth](FrontDepth.md).

## 1. The result and the choice of sites

Write $s=\sqrt3,\ \alpha=s/2$. Take the even grid of FrontDepth with $k=2N$ and **initial width zero** (the symbol $a$ there). Thus $g=m-sN>0$, $c=1-\sigma$, $\Delta=g-\sigma$, $c^2+\Delta^2=1$, $\ell=m-\sigma$. Suppose for some fixed $\epsilon>0$
$$
               mg\to\infty,\qquad g\le m^{-\epsilon},\qquad
               A=\alpha n/\ell^2\le1,\qquad A\longrightarrow1.     \tag{1}
$$
For each reference point $(x,sh)$ rank the sites using the continuous potential $V_A$ in the square $[0,1]^2$ at
$$
                         z=(x/m,h/N).
$$
All ties are ordered by taking entire orbits under independent reflections of the two coordinates about $1/2$, before beginning another orbit at the same level. These reflections preserve the grid. Keep the first $n$ points in decreasing order, so at most one orbit is split. Use the corresponding **deformed** sites
$$
 Y_i=(x,sh)+(0,\Delta)\quad\text{on type A},\qquad
 Y_i=(x,sh)+(-\sigma,0)\quad\text{on type B}
$$
as in FrontDepth, and $X=Y/\ell$.

**Theorem.** For all sufficiently large indices under (1), $X$ is a sharp local maximum of $S$ among the configurations in the unit square with separation at least $t=1/\ell$. It satisfies
$$
     0\le F_n(t)-S(X)=o(nmg).
$$
For each such index there exists a fixed closed neighborhood $\mathcal U$ of $X$ and a number $b_X>0$ such that
$$
 S(X)-\max\{S(Z): Z\in\mathcal U,\ \delta(Z)\ge t+u\}
              = b_X u^{1/4}+o_X(u^{1/4})\qquad(u\downarrow0).       \tag{2}
$$
Here the neighborhood is relative to the product of squares. The exponent and strict local optimality also hold for the **whole** rectangle without omissions under the first two assumptions of (1), with its own population. The approximation to $F_n$ is asserted under all of (1).

In particular, for each $0<\epsilon<1$ and **every sufficiently large integer $n$**, the theorem applies at $\gg_\epsilon n^{(1-\epsilon)/2}/\log n$ distinct interior spacings, by the even-grid choice in FrontDepth §5. The little-oh of the global approximation is uniform on those grids by extraction. The expansion (2) takes $u$ to zero at fixed $n$. There is no uniform claim about its range in $u$.

## 2. Forces on the selected sites

All positions in the proof of local maximality use the side $\ell$. Write $G_i=(G_{ix},G_{iy})=\nabla_i S(Y)$ and take the diagonal summand to be zero. We first establish the facts we need about the forces.

The potential $V_A$ is invariant under the square symmetries, uniformly strongly convex and bounded in $C^2$ by [WeightedSurface §1](WeightedSurface.md). In particular it strictly increases with each absolute coordinate difference from the center. The selection above leaves all sites outside the deletion box (1) of FrontDepth intact, eventually even for an arbitrarily small fixed box. In fact the number $q$ of omissions is
$$
             q=(m+1)(N+1)+mN-n
                  = (1-A)m^2/\alpha +(1+1/s)m+O(1+mg).
$$
Thus $q=o(m^2)$ and $q\gg m$. Strong convexity and the upper Hessian bound give
$$
                 |z-(1/2,1/2)|\gg\sqrt q/m
                           \qquad\text{at every retained site}.   \tag{3}
$$
Indeed all omitted sites have distance from the center at most a constant times that of this site, so grid counting gives $q\le C(1+m|z-(1/2,1/2)|)^2$. The outer containment of the omissions follows in the other direction by counting a smaller concentric disk.

Replacing $Y_i/\ell$ by $z_i$ in the ranking changes potentials by $O(g/m)$. By the level band and cell estimates of [BendingScore §6](BendingScore.md), only $O(m)$ sites can change in the selection, all in a level band of width $O(1/m)$ about the threshold $\tau_A$. To see the count, the level band has area $O(1/m)$ by strong convexity, and its two convex boundaries intersect $O(m)$ cells. Conversely the level cut for $n$ sites differs from $\tau_A$ by $O(1/m)$ by the upper Hessian bound and the same cell count, including if the band meets the minimum. The proof of that section applies unchanged, with error $O(1)$ in the raw potential sum from the selection. It gives the asserted score approximation by the global limit at $E=1$. The same cells yield
$$
                       G_i/n=\nabla V_A(z_i)+O(1/m).             \tag{4}
$$
Indeed the boundary discrepancy has area $O(1/m)$ and integrating a unit vector costs at most that much on it. At distance $r\gg1/m$ from the evaluation point the replacement by cell centers including the deformations costs $O(1/(mr))$, integrable by annuli. The bounded number of closest cells contribute $O(1/m^2)$. Without omissions the analogous statement holds with $V_1$.

We will also need strict force signs at distances smaller than the error in (4). On the *undeformed* selected grid the vertical force is at most $O(1)$ for $h\le N/2$, by reflection in the horizontal middle line. For each reflected pair the sum of the vertical components is nonpositive there, by monotonicity of $y/\sqrt{x^2+y^2}$ in $y$ with the zero convention. The incomplete orbit costs $O(1)$. For a B site the upward shifts of A decrease this component by at least $c_2m\Delta$ with $c_2>0$. Indeed a positive proportion of the entire grid consists of A sites at horizontal distance at least $m/10$ from the test site, each giving a decrease $\gg\Delta/m$ by differentiation. The horizontal shifts cost $O(m\sigma)$, since the sum of inverse distances on this grid is $O(m)$. Since $\sigma=O(g^2)$ and $mg\to\infty$, we obtain, with an absolute $c_3>0$,
$$
          G_{iy}\le-c_3mg\quad\text{on B for } h\le N/2,\qquad
          G_{iy}\ge c_3mg\quad\text{on A for } h\ge N/2.          \tag{5}
$$
The second assertion reverses the comparison. At any site with $x\ne m/2$,
$$
            \operatorname{sign} G_{ix}=\operatorname{sign}(x-m/2),
                    \qquad |G_{ix}|\gg m.                        \tag{6}
$$
For this apply the reflection comparison horizontally. The undeformed force has magnitude in the required direction at least $c_4m|x-m/2|-O(1)$, by integrating from the middle and using a positive fraction of sites at vertical distance at least $m/10$. Any self term is counted with the same monotone zero convention. The changes cost $O(mg)$ and the nonzero abscissa differences are at least $1/2$. These arguments also apply without omissions.

## 3. Horizontal signs in the tangent cone

Use $U,V$ for the horizontal and vertical velocities at a site. Unit contact projections must be nonnegative, and at a wall the corresponding velocity must be inward or tangent. Write $P=U+sV,\ Q=-U+sV$. These are nondecreasing on same-type upward diagonals going right and left respectively. We prove the following for the lower rows $h\le N/2$. Inverting gives the corresponding assertions for $h>N/2$. The argument works with either convention for the middle row, applying the lower conclusions to that row only when it uses the lower convention.

* On lower A we have $P=0,\ U\ge0$.
* On B the first site $x=h+1$ has $V\ge0$. Along the B part of the row we have $U\ge0$ on the left of any omissions, $U\le0$ on the right. On a complete row (including a half row with no omissions) $U=0$ everywhere, and all lower A velocities vanish.
* On a split row any site with $U>0$ is strictly to the left of $m/2$, and any with $U<0$ strictly to its right.

Here a split row is one having omissions. By the potential ordering, the omissions form an interval containing every site with strictly smaller $|x-m/2|$ than an omitted site. This proves the last assertion from the first two. In particular a nonzero $U$ requires that the row be split.

We supply the propagation proof. Sections 2–3 of FrontDepth at $\eta=0$ give zero horizontal velocities on all full rows of the two outer bands $|h-N/2|>.002m$, and both step endpoints are stationary there. On those bands $P,Q\le0$ on A and $P,Q\ge0$ on B. In particular the A tip at the bottom $x=0$ is stationary. Along $x=h$ we have $P=0$ all the way up by the straight diagonal to the top, including the middle, since its endpoints have $P=0$ at the start and $P\le0$ at the end. All lower A have $P,Q\le0$ by the same paths to the top as in FrontDepth (they avoid the omission box). The lower B tip has $P,Q\ge0$ from paths to the bottom, also in the middle band. The lines down and left or down and right from $x=h+1$ stay on B and pass to the left of the box while in its height range.

We need a bound at the right end of each half row. The sites on the wall $x=m$ of type B on full rows up to $h=N/2+1$ are stationary. Here are details using $L=\lfloor.27m\rfloor,\ H=N-L,\ D=\lfloor.22m\rfloor$ as in FrontDepth. Up to $h=.1m$ use item 3 of its §3, with $2D-H-h>0$ throughout. From $.1m$ to $N/2+1$ take the diagonal up and left to $H$, which ends at $m-H+h\ge H+m-N$ and stays in B clear of the box. Thus $Q\le0$. Both downward diagonal bounds give $P,Q\ge0$, using the right wall reflection for $Q$ when necessary. Since $U\le0$ on that wall, $P\le Q$ forces zero. Hence at $x=m-1/2$ on a lower half row, $P\le0$ by the diagonal up and right, and $Q\ge0$ from below, giving $U\le0$.

At the A tip on any lower row $P=0$ and $Q\le0$, so $U_A\ge0,\ V_A\le0$. At the step
$$
                   c(U_A-U_B)\le\Delta(V_A-V_B)\le0.
$$
This gives $U_B\ge U_A\ge0$. Horizontal comparisons on B now give the claimed signs on both segments and $U=0$ there on a complete row. In the latter case the A tip is stationary.

To handle the rest of A, first consider the complete lower rows up to $L$. From the stationary bottom tip we get all A sites stationary by induction through half steps. On a half row every A has a lower left A neighbor, so $P\ge0$ and $U\ge0$ there. The stationary tip and horizontal comparisons force $U=0$ on all of A. On a full row $U=0$ already and every A has a stationary lower diagonal neighbor in A, including $x=0$ by the other sign. This gives the induction. For $L<h\le N/2$ and $x\ge h-L$ in A, rightward transport from row $L$ gives $P=0$ so $U\ge0$. At $x<h-L$ instead use leftward transport from $x+h-L\le 2(h-L)<L$ to get $Q=0$. On full rows here $U\ge0$ by the left wall. On a half row the leftmost A has $P\ge0$ by the preceding full row at $x=0$, which is stationary by the full-row argument (also at $L$). Thus $U\ge0$ on the half row as well by horizontal comparison on A. Together with $Q=0,\ P\le0$ this forces both components zero at $x<h-L$. This proves all the assertions.

## 4. A missing diagonal and the direction of the force

For any B site in the lower rows with $x\le m/2$, the path down and left gives $P\ge0$. It stays in B and all its sites are present since the reference potential strictly increases along the path. For $x\ge m/2$ the path down and right gives $Q\ge0$, with a reflection at the right wall if necessary. After reflection it stays to the right of $m-N/2$ and hence clear of all omissions. In particular if $U=0$ then $V\ge0$.

If $U>0$, the site is on the left and $V\ge-U/s$. Follow the other path down and right. It stays in B and cannot reach the right wall before the bottom. If it is intact then $Q\ge0$, so $V\ge U/s$. Otherwise a missing site on this ray has reference potential no greater than the starting value. By strict convexity the directional derivative at the start is negative, giving
$$
             (V_A)_x(z)/m-(V_A)_y(z)/N<0 .
$$
Both derivatives here are nonpositive. By (3), strong convexity and $m/N\to s$, the gap between $|(V_A)_x|$ and $|(V_A)_y|/s$ is $\gg\sqrt q/m$. In (4) this dominates the error. Thus in the missing case
$$
                       |G_{ix}|>|G_{iy}|/s
                          \quad\text{with gap }\gg n\sqrt q/m.    \tag{7}
$$
If $U<0$, work on the right with signs interchanged. The path down and left has no reflection and stays in B since $x-h\ge1$. With a missing site use the same convexity argument for the direction $(-1/m,-1/N)$, yielding (7). If the path is intact then $V\ge |U|/s$. Thus for either sign of $U$, (5)–(7) imply
$$
                 G_{ix}U+G_{iy}V\le-c_5 mg (|U|+|V|)             \tag{8}
$$
on lower B, for an absolute $c_5>0$. In the only delicate case $V<0$, its magnitude is at most $|U|/s$ and (7) applies.

On lower A a nonzero velocity requires a split row, hence $|h-N/2|=o(m)$ and $x\le N/2$. Here (4) gives $G_{ix}\le-c_6 n$ and $|G_{iy}|=o(n)$ by the uniform Hessian bounds and reflection symmetry. We have $V=-U/s,\ U\ge0$, proving (8) also here. Central inversion, interchanging A and B, proves (8) on the remaining rows. The ranking symmetry is used for the force estimates, and no exact symmetry of the retained configuration is required.

## 5. Sharpness and the local value

By summing (8), every nonzero velocity in the linearized cone strictly decreases the sum of distances. This proves sharpness by normalized secants, or by the sharpness theorem of [Paper II](../polytopes/SeparationPolytopes.tex). The estimate persists with half the constant for sufficiently small feasible displacements at fixed grid size. Scaling back to the unit square does not change the force vectors.

Use a sufficiently small closed ball as $\mathcal U$. For fixed $X$, by FrontDepth the smallest displacement needed to gain $u$ in separation is $\Theta_X(u^{1/4})$. Sharpness gives the lower bound of that order on the loss. The explicit nearby openings and Lipschitz continuity give the upper bound. The local value is semialgebraic, so division by $u^{1/4}$ has a finite strictly positive limit. This proves (2). $\square$

A selection of sites by the potential **after** deformation need not preserve the reflection cancellations in §2. Here the selection on the centered reference grid has both the global approximation and the strict local property. Neither property excludes distant competitors with a better score. The local curves have not been counted in $K(n)$ or $J(n)$.

## 6. A positive proportion of the integers in the resonance range

There is also a counting statement in which one fixes the tolerance in the score instead of sending the relative error in the front loss to zero.

**Corollary.** Given $\lambda>0$, for every sufficiently large $n$ there are at least $c_\lambda\sqrt n$ distinct interior spacings having sharp local maxima satisfying (2) and
$$
                         0\le F_n(t)-S(X)\le\lambda n^{3/2}.
$$

Indeed, all the local arguments apply if $0<g\le g_0,\ mg\to\infty$ and $1-\delta_0\le A\le1$, for sufficiently small absolute $g_0,\delta_0$. We detail the uniformity. The omitted box has normalized radius at most $C(\sqrt{\delta_0}+m^{-1/2})$ by the same count. Choose $\delta_0$ to place this box strictly inside (1) of FrontDepth and to ensure that at the lower A sites of a split row the bound $|G_{iy}|/n\le C(\sqrt{\delta_0}+m^{-1/2})$ leaves a strict margin against $|G_{ix}|/n\ge c_6>0$. The estimates of §2 have uniform constants by WeightedSurface. In (5) choose $g_0$ sufficiently small that $O(mg^2)$ costs at most half the guaranteed vertical gain, and in (6) make $O(mg)$ smaller than half the bound at horizontal distance $1/2$. The path arguments of §§3–4 then apply verbatim, and (2) follows.

The score comparison here uses only the weighted upper bound and quadrature, giving
$$
                    F_n(t)-S(X)\le C n(1+mg).
$$
In detail, (5) of [OuterResonance](OuterResonance.md) bounds $F_n(t)$ by $\mathcal B_n(\ell)+O(n)$. In its §4 quadrature the missing strip has rescaled thickness $g/m$, at cost $O(mg)$ in the raw potential sum. Changing $m$ to $\ell$ in the main terms and moving to the actual deformed sites also cost $O(mg)$ by Lipschitz continuity. The selection error in §2 is $O(1)$ in that sum and the quadratic discrepancy costs $O(n)$ in the score, by the cell argument there. This proves the comparison without taking the scaling limit.

Choose a fixed $b>0$ with $2b<g_0$ small enough for the desired score error, and take integers $m$ with
$$
       1-3\delta_0/4<\alpha n/m^2<1-\delta_0/2,\qquad b<m-sN<2b
$$
for some integer $N$. The translated convergent grid for $1/s$ gives at least one such integer in each block of a fixed length depending on $b$ in this interval. Then $1-\delta_0<A<1$ for large $n$. The spacings are distinct since $0<\sigma<.01$, and they are interior by the explicit openings. This proves the corollary. $\square$
