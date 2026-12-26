# Reflected paths and an estimate independent of the defect count

For the comparison $\mathcal B_n(\ell)$ of [OuterResonance](OuterResonance.md) write
$$
 d=1+\left((\mathcal B_n(\ell)-S(X))/n\right)_+,\qquad
 a=\alpha n/\ell^2,\qquad \alpha=\sqrt3/2,\qquad Q=[-1/2,1/2]^2.
$$
As there, $X$ is **any** configuration of $n$ points in $Q$ with minimum distance at least $1/\ell$. Take $1-\delta\le a\le1$ with a sufficiently small absolute $\delta>0$. The weight $f_a$ is bounded below by a fixed positive constant at distance at least $.02$ from the center. The displacement estimates will use coordinates at separation one, in a square of side $\ell$.

**Theorem 1.** There exist absolute $B,C$ with the following property. Suppose $m,k$ are positive integers, $m$ sufficiently large,
$$
       0\le m-\ell\le1/m,\qquad |g|\le m^{-1/2},\qquad g=m-\alpha k.
$$
If
$$
                    d\le \sqrt m/\log^B m,                         \tag{1}
$$
then
$$
    m-\ell=o(1/m),\qquad g\ge-o(1/m),\qquad
                 m-\ell\le C\,(g_+ +1/m)^2.                      \tag{2}
$$
The little-oh estimates are uniform. In particular if $g<0$, condition (1) is impossible for large $m$, by $|4m^2-3k^2|\ge1$.

**Theorem 2.** Put $b_n=n^{1/4}/\log^B n$. For every sufficiently large integer $n$ and each integer $1\le r\le c b_n$ there are $r$ distinct integers $m\asymp\sqrt n$ at which
$$
  F_n(1/m)-F_n\!\left(\frac1{m-C_1 r^2/m^2}\right)\ge c_1 n b_n . \tag{3}
$$
The spacing intervals are disjoint and interior to the feasible range. Here $c,c_1,C_1>0$ are absolute. In particular a fixed number of intervals of width $O_r(n^{-2})$ can each have loss $\gg n^{5/4}/\log^B n$.

Theorem 1 removes the power of $d$ from the width in the row estimate of OuterResonance, up to the threshold (1). The idea is to measure the angular changes on most long rows by **signed** diagonal changes even when some rows and diagonals are broken. We will use a fan of paths with a logarithmic number of changes of direction, and integrate a determinant on the rows that survive. The reduction to a lattice with a small set of exceptions is quantitative. A sum of squared errors on its own would give a weaker exponent.

No assertion about jumps is made in (3). The result controls all competitors with high score at the right ends. It leaves open how a maximizer could lose score as the spacing increases inside each of these intervals.

The later [turning argument](TurningPaths.md) raises the threshold on $d$ in this row estimate to $m^{1-\epsilon}$ for any fixed $0<\epsilon<1$. It uses the indexing, signed cancellations and determinant calculation below.

## 1. Lattice labels in the exterior

Work with the generic perturbation, saturation, projection and reflection of [OuterResonance §1](OuterResonance.md) and [LatticePhases §5](LatticePhases.md). Denote the slightly enlarged side by $\ell'$ with $\ell\le\ell'\le\ell+O(m^{-4})$. We use the lower left corner as origin. The two physical periods are $2\ell'$ in the coordinate directions. Centers of the reflected holes, in coordinates divided by $\ell'$, are
$$
                 (1/2,1/2)+\mathbb Z^2 .
$$
Work in a fixed bounded number of periods containing $[-5,5]^2$ in these coordinates. We only need lattice coordinates at distance at least $.10$ from these centers. The arguments for local estimates use fixed enlargements with distance still at least $.02$.

Let $b_T$ be the maximum absolute departure of an edge length from one on a reflected triangle. By [WeightedSurface](WeightedSurface.md), (5) of OuterResonance and the reflected fan construction,
$$
                \sum_T b_T\le C d                                      \tag{4}
$$
over the enlarged region. The total number of exceptional unit neighborhoods including the corners is $O(d)$, and only $O(d)$ sites were added there. Include those neighborhoods in the exclusions below. All reflected triangles have uniform diameter and area bounds, with the areas bounded away from zero. Write $\mathcal F$ for the rotation and value modulo triangular lattice isometries of the affine maps $F_T$ taking triangles to unit lattice triangles, as in LatticePhases. Let $\nu$ place mass $b_T$ at each centroid. Its local approximation bound (4) there holds everywhere, with absolute constants. The local bound uses only shape bounds on the triangulation, even where the total distortion is large.

Put
$$
                 D=d\,\log^A(2+m)
$$
with $A$ from Theorem 2 of LatticePhases. Cover the exterior at distance at least $.07$ from the centers by finitely many overlapping squares of radii comparable to $m$, sufficiently small that their 40-fold enlargements have the clearance required for (4). We may use a connected cover with overlaps containing disks of radii comparable to $m$ along a spanning tree. By that theorem each square has an isometry giving integral of squared discrepancy $O(D^2)$. These can be aligned on overlaps by (3) of LatticePhases. Thus one isometry works on the entire region, with total squared error $O(D^2)$. The argument also applies to each translate by a period and each reflection needed below, keeping the same bounded system.

Compare on disks with translates by $2\ell'$ and with the two coordinate reflections, using LatticePhases §6. The missing interior of each hole is immaterial for these comparisons. More explicitly, the periodicity gives two lattice vectors within $O(D/m)$ of the rotated period vectors. At a reflection the classes reflect except on area $O(d)$, so the linear part of the isometry identifies the mirror directions with lattice mirror directions up to $O(D/m^2)$. Correct the rotation by this amount, and the translation by $O(D/m)$ to align the two mirrors. Interchange axes if needed to make the unit rows horizontal. The resulting lattice in the original axes (after the interchange) is
$$
      Z_{ij}=(i/2,\alpha j),\qquad i+j\equiv e\pmod2,\quad e\in\{0,1\}.
$$
Its period vectors approximating the two physical periods must be $(2m,0)$ and $(0,2\alpha k)$, by the hypotheses on $\ell,m,k$ and discreteness. The squared discrepancy integral relative to these lattice coordinates is still $O(D^2)$.

### 1.1 A sum of angle errors

We record an improvement for the rotation component alone. Off area $O(D^2)$ we have
$$
                  \int \operatorname{dist}(U_T,U_0\mathcal R)
                                \le C D\log m,                     \tag{5}
$$
where $U_T$ is the polar rotation of $F_T$, $U_0$ the fixed comparison rotation and the distance means the minimum over lattice rotations (which commute with $U_0$). The exceptional area can be covered by unit squares with total count $O(D^2)$.

Indeed tile each original covering square down to scale between one and two by successive subdivisions into four. For a tile of radius $s$ take the approximation with root mean square bound
$$
          e_S=C\log^A(2+m)\,\nu(40S)/s .
$$
At each scale $\sum_S s e_S\le C D$ by bounded overlap. Exclude tiles with $e_S$ above a small fixed constant. Each has $s\le C D$, and at scale $s$ their total area is $O(sD)$. Summing the geometric series proves the exceptional area assertion, also for fixed unit enlargements. On every retained chain compare the rotations of child and parent modulo the lattice rotations. The error is at most $C(e_S+e_{\rm parent})/s$ by the isometry comparison on the child. Its integral over the children is $O(D)$ at each scale. At the smallest scale the integral discrepancy of the actual polar rotations from those chosen on the tiles is $O(D)$ by the mean square bounds. On the top scale the correction to the common fixed rotation has integral $O(D)$ by the overlap comparison. This proves (5).

### 1.2 Good vertices and rows

Let $\eta=m^{-1/2}$. Use $B\ge A+6$ in (1). We can mark at most
$$
          N_b=O(D^2+D\log m/\eta+d)=O(m/\log^5 m)                 \tag{6}
$$
bad lattice vertices in the required exterior. At every remaining vertex there is a projected reflected site
$$
              Z_{ij}+u_{ij}, \qquad u=(U,V),
$$
within a small fixed distance, say $1/50$, of the label. These choices respect period translations and reflections wherever the sites in question are used. For the nearest lattice edges with both endpoints good, put $w=\Delta u$, the difference of displacement vectors. Then
$$
                |w|\le C\eta,\qquad
       \sum_{\rm good\ edges}|w|^2\le C\eta D\log m=O(1/\log^5 m).
                                                                    \tag{7}
$$
Here and below we can include a fixed number of reflected copies.

To see this, exclude fixed enlargements of the exceptional unit neighborhoods, the tiles discarded in (5), and the triangles with $b_T>\eta$ or angular discrepancy larger than $\eta$. We can also exclude all triangles on which the discrepancy of the value modulo translations after the near rotation is chosen exceeds a small fixed threshold anywhere. Indeed for the remaining triangles the difference from the comparison after aligning the rotation has derivative $O(\eta)$, so a violation costs a fixed positive amount in the squared integral. Area and diameter bounds, (4), (5) and the squared integral give (6). On the remaining triangles choose the lattice translations realizing the small error. The maps taking vertices to lattice points are then uniformly close to the identity in the original coordinates and agree on common edges, by uniqueness of nearby lattice points. On any fixed disk, say of radius four, free of the exclusions the continuous map covers the concentric disk of radius two by the boundary winding number. Thus a lattice vertex away from the exclusions has the stated preimage. Uniqueness follows from the fixed lower bound for separation in the reflected triangulation. This also gives agreement under the period shifts and reflections, since the physical and lattice periods differ by $O(D/m)$ and the closeness threshold can be chosen small enough. Enlarge exclusions by a fixed amount and symmetrize the markings in the periods and mirrors. On each remaining edge the displacement difference is bounded by $C(b_T+\operatorname{dist}(U_T,U_0\mathcal R))$ on an incident triangle by the affine comparison. Summing, using bounded multiplicity, and multiplying by the supremum bound gives (7).

All good diagonal steps $(\pm1,\pm1)$ have physical length at least one. So do good horizontal steps $(2,0)$, except for steps crossing a vertical mirror between two images of the same deep point, or steps on a horizontal mirror. Indeed away from the mirrors this is the original separation. A diagonal incident with a projected site at a mirror has only that endpoint on the mirror and projection increases the normal separation. The only horizontal row between successive horizontal mirrors that could be changed by projection in height is on a mirror itself, by the closeness to the labels. The artificial horizontal steps occur on rows of the opposite parity to $e$, once per vertical mirror. Corner neighborhoods were excluded. Thus for an oriented good edge of the stated physical length, with unit reference vector $v$, we have
$$
                          v\cdot w\ge -|w|^2/2.                    \tag{8}
$$

Call a row complete if $j\equiv e\bmod2$ and all its labels in a horizontal period are good, staying in our exterior. For this terminology exclude rows on horizontal mirrors. On a complete row let $E_j$ be the sum of $|w|^2$ on its horizontal edges in one period. Then
$$
                  \max_i |U_{ij}|\le C(E_j+m^{-4})                \tag{9}
$$
in our fixed system, by (8) and the endpoint values $0,\ell'-m$ at successive mirrors. In fact $\ell'-m\le O(m^{-4})$, and if negative its magnitude is at most $E_j/2$. On any fixed interval of heights allowing complete rows there are only $O(N_b+1)$ unavailable rows of the required parity. In particular some complete row has $E_j=o(1/m)$ by (7), proving the first estimate of (2).

## 2. Reaching a mirror with cancellation of horizontal displacements

Use the strip
$$
                 k/10\le j\le k/8 .
$$
For all but $o(m)$ of its rows of parity $e$, the rows are complete and
$$
        |U_{ij}|=o(1/m),\qquad
        -o(1/m)\le V_{ij}\le\ell'-\alpha k+o(1/m)                  \tag{10}
$$
at **every** vertex. The first assertion follows from (7), (9) and Markov's inequality. We prove the other two simultaneously. In this section estimates with little-oh can, for example, use a fixed constant times $1/(m\log m)$ for errors in displacement.

For the upper bound on $V$ take a path going up from $(i,j)$ to $(i,2k-j)$. For the lower bound take one going down to $(i,-j)$. We use diagonal steps except possibly one horizontal step. Denote the vertical sign by $\epsilon=+1,-1$, the mirror height in index units by $j_*=k,0$, and the distance to it by $T=|j_*-j|$. Require that the path avoid all bad vertices and change horizontal direction only on complete rows. When there is a horizontal step both its endpoints must also be on such a row. Summing (8) on the diagonal segments gives
$$
 \epsilon\alpha(V_{\rm end}-V_{\rm start})
    \ge -C\left(\sum_{\rm path}|w|^2+
          \sum_{\rm cuts}|U|+|\Delta_{\rm horizontal} V|\right).    \tag{11}
$$
Include the endpoints and the ends of every segment among the cuts. The horizontal term is zero when absent. The reflected endpoint satisfies
$V_{\rm end}=2(j_*/k)(\ell'-\alpha k)-V_{\rm start}$.
Thus it suffices to make the right side of (11) at least $-o(1/m)$.

### 2.1 The path family

Here and in the bounds on indices round interval limits inward. Start with blocks of $2,4,8,\ldots,2^v$ diagonal steps, choosing a horizontal sign independently and uniformly for each block. Use the largest $v$ for which the total $h$ is at most $k/1000$. The endpoints of this part are uniformly distributed on an arithmetic progression of spacing four with $\asymp m$ choices. More generally at depth $l$ from the start, $0\le l\le h$, the probability of hitting any particular abscissa is $O(1/(l+1))$. Indeed the completed blocks give a uniformly distributed binary expansion and the current block translates it by one of two offsets. For the last $h$ steps use the reverse of the first part reflected in the mirror $j_*$. The middle part must return to the same abscissa after $2L$ diagonal steps, $L=T-h$.

Choose independently two integers $a_1,a_2$ of the parity of $L$ in $[k/100,k/90]$, each uniformly. Put $\delta_1=0$ for $L$ even and $1$ for $L$ odd. The lengths and horizontal signs of the middle diagonal blocks are
$$
\begin{array}{c|cccc}
 \text{length}& L-a_1 & a_1+a_2 & a_1+\delta_1 & L-a_1-a_2-\delta_1\\
 \text{sign}  & b &-b& b &-b .
\end{array}
$$
Here $b=\pm1$ is fixed before the random choices. All lengths are positive and even. Their signed sum is $2b\delta_1$. If $\delta_1=1$ take one horizontal step of sign $-b$ immediately after the first block. This is a displacement of $-2b$ in index units. The three internal cuts are at signed heights $-a_1,a_2,a_1+a_2+\delta_1$ relative to the mirror, with sign measured in direction $\epsilon$. These rows all have the right parity. They avoid the mirror itself and stay in strips with no hole. For any one of them the probability of any particular height is $O(1/m)$. The abscissa distribution in the middle part conditional on $a_1,a_2$ is a translate of the distribution after the first $h$ steps, including for both ends of the optional horizontal step.

For the downward path either $b$ works. For the upward path choose $b$ so the line from the initial point of horizontal sign $b$ would have abscissa at $j=k/2$ farthest from $1/2$ modulo one in coordinates $x=i/(2m)$, $y=j/k$. Indeed the two choices give abscissae separated on the circle by
$$
              (k-2j)/(2m)\ \in\ (.42,.47)
$$
for large $m$. The chosen one has horizontal distance $>.21$ from the center there. The first $h$ steps give a perturbation at most $2h/(2m)$. The final long segment is subject to the same estimate in the reflected cell by its endpoint. A line of slope $|dx/dy|=k/(2m)$ then has normal distance greater than $.16$ from the centers. The other segments are far from the half levels in height. This proves the required clearance for both paths. All coordinates remain in the fixed bounded region of §1.

### 2.2 Simultaneous bounds for the starting row

For an explicit averaging argument let $n_l$ count bad vertices at height $l$ in the bounded region, and $z_l$ the sum of the good edge errors $|w|^2$ incident with this row. Count only the exterior used here. Thus $\sum n_l=O(m/\log^5 m)$ and $\sum z_l=O(1/\log^5 m)$. At cuts the charge of an unavailable row is counted separately as a failure. At heights eligible for cuts let $q_l$ be its indicator, and $u_l=C(E_l+m^{-4})$ on available rows, zero on unavailable rows. Their sums are $O(m/\log^5 m)$ and $O(1/\log^5 m)$ respectively. The initial and final cuts are included in the short blocks. Off eligible heights the cut charges are zero.

On the short blocks, the failure probability from bad vertices and the expected sum of good edge errors are at most
$$
              C\sum_{t=0}^{h}\frac{n_{j+\epsilon t}}{t+1},
              \qquad
              C\sum_{t=0}^{h}\frac{z_{j+\epsilon t}}{t+1}
$$
plus the corresponding contributions of the reflected block. The cut charges for unavailability and for $|U|$ are at most
$$
                 \sum_{t\in\mathcal C}q_{j+\epsilon t},
                  \qquad
                 \sum_{t\in\mathcal C}u_{j+\epsilon t},
$$
again including the reflections, where $\mathcal C$ is the set of $O(\log m)$ block endpoints including zero. These bounds are uniform in the initial $i$. Summing over the starting rows costs at most $O(\log m)$ times the four totals just given, by translation or reflection.

For the middle part the corresponding failure bound is $O(\sum(n_l+q_l)/m)$ for each starting row. The expected cost from good edges and available cuts is $O(\sum(z_l+u_l)/m)$. These follow from the point probabilities and the height bounds for the three random cuts. The optional horizontal step hits any particular edge with probability at most $C/m^2$. Its expected absolute vertical change on good edges is at most $C(\sum z_l)^{1/2}/m$ by Cauchy–Schwarz. Consequently the total failure bound over starting rows is $o(m)$ and the total expected cost bound is $O(1/\log^{5/2} m)$. These are sums of **bounds uniform in the starting abscissa**, with no union bound over those abscissae.

For all but $o(m)$ starting rows, for both signs, the failure probability is at most $1/4$ and the expected cost on success (with zero used on failures) is at most $1/(m\log m)$. For each starting vertex on each such row a successful path exists with cost at most $2/(m\log m)$. Different vertices can use different paths. This proves (10) by (11). Since there are such rows, $g\ge-o(1/m)$.


## 3. From signed diagonal changes to a row of small bending

Set $G=g_++1/m$. Keep consecutive chains of rows satisfying (10) and complete, with index step two. Break a chain whenever an intervening row contains a bad vertex. Discard singleton chains. The remaining closed strips, including their intermediate rows, will be called slabs. They still contain $\gg m$ rows of parity $e$ since only $o(m)$ breaks were necessary. There are no bad vertices in the slabs.

On all slab vertices,
$$
                       |U|+|V|\le C G .                            \tag{12}
$$
For an intermediate row, each of the two diagonal projections $(\pm1/2,\alpha)\cdot u$ is bounded between the corresponding projections one step below and one step above, up to $O(1/m)$ by (7)–(8). The two projections determine $u$. This proves (12).

### 3.1 Summing the absolute projected changes

On each nearest edge use the projection $v\cdot w$ of (8), orienting diagonal edges upward and horizontal edges to the right. On all slabs together and on one horizontal period,
$$
                      \sum |v\cdot w|\le C mG .                    \tag{13}
$$

First use every horizontal row in the slabs. Its signed sum is $2(\ell'-m)$ by periodicity. For the negative parts on ordinary edges use (7)–(8). On the artificial edges across sparse mirrors use (12), costing $O(G)$ per row. The absolute sum is the signed sum plus twice the sum of the negative parts. This gives the required bound for horizontal edges, using $\ell'-m\le O(m^{-4})$.

For each of the two diagonal directions separately, follow every diagonal from the bottom of the first slab to the top of the last one, including the gaps. Start one per label of a horizontal period. These paths have bounded length in normalized coordinates and there are $m$ of them per direction. Their endpoints have the bound (12), also in the translated periods. In a gap, if a path has a bad vertex, replace the sum of projections in that gap by the projection of the difference between its two endpoint displacements. This costs at most $C G$ in negative part, and the number of replacements is $O(N_b)$ because for a fixed direction each bad vertex can be met only boundedly many times. If the gap has no bad vertex on this path, use (8) as on the slabs. The total negative parts therefore cost $O(N_b G)+o(1)$ by (7). The **signed** sum, including replacements, telescopes and is $O(mG)$ in absolute value by (12). This proves (13) since the original slab terms all survived. Treating each slab separately at this step could cost a factor equal to the number of slabs.

### 3.2 The determinant identity

Interpolate $u=(U,V)$ linearly on the original unit equilateral triangles of the slabs. Write $\int$ for integration on their union in $[0,2m]$ in the horizontal coordinate. Then
$$
             \int |\operatorname{sym}\nabla u|\le C mG,\qquad
             \sup |\nabla u|\le C G .                             \tag{14}
$$
Indeed the three projected changes are the values of the symmetric form on the three unit edge directions, determining it with bounded inverse. The second bound follows from (12). For triangles split at a vertical end of the period we can use neighboring translates or count modulo the period.

We have
$$
 \int V_x^2=\int V_x(U_y+V_x)-\int U_x V_y+\int\det\nabla u .
$$
The first two terms are bounded in absolute value by $C mG^2$ by (14). On each slab rectangle the last integral is the oriented boundary integral of $U\,dV$, by cancellation over its triangles. The vertical sides combine to $2(\ell'-m)$ times a difference of two values of $V$ at one vertical side, hence cost $O(G^2)$ per slab. On the two horizontal sides integrate by parts. The endpoint terms cost $O(G^2)$ and the remaining integrals are bounded by $CG$ times the horizontal variations of $U$. The latter variations sum to $O(mG)$ over all these sides by (13). With at most $O(m)$ slabs this gives
$$
                         \int V_x^2\le C mG^2.                     \tag{15}
$$
There is no factor for the number of cuts on the right.

Each horizontal step of a complete row in the slabs is the side of a triangle in the slabs. On that triangle $V_x$ equals the vertical increment of the step. Triangle areas are constant and the multiplicity is bounded. Thus some complete row from $0$ to $m$ has
$$
                          \sum_{\rm steps}(\Delta V)^2\le C G^2 .
$$
It has $m$ steps, all of physical length at least one and of positive horizontal increment by (7). Summing their horizontal projections gives
$$
       \ell'\ge\sum_{\rm steps}\sqrt{1-(\Delta V)^2}\ge m-C G^2 .
$$
Absorbing $\ell'-\ell=O(m^{-4})$ proves Theorem 1. $\square$

## 4. Consequences for $F_n$

As in [OuterResonance §5](OuterResonance.md), divide the range $1-3\delta/4\le\alpha n/m^2\le1-\delta/4$ into $r$ consecutive blocks in $m$. The translated grid argument only requires that their lengths tend to infinity. It gives a different integer $m$ in each with
$$
           k=\lfloor m/\alpha\rfloor,\qquad
           0<m-\alpha k\le C_0 r/m .
$$
The undeformed lattice with the $n$ highest potentials selected gives
$$
                    F_n(1/m)\ge\mathcal B_n(m)-C_2 n(1+r)
$$
by (13) of OuterResonance. For the indicated range of $r$ the missing height at the top is $O(r/m^2)$ in the unit square, the counting discrepancy is $O(m)$ and the integral discrepancy of the spread density is $O(1/m)$. These are the estimates used there, so the constants remain uniform.

Choose $C_1>C(1+C_0)^2$ in (3), and set $\ell=m-C_1r^2/m^2$. For all sufficiently large $n$ we have $m-\ell\le1/m$ and $g\le m^{-1/2}$. By Theorem 1 every competitor must have $d>\sqrt m/\log^B m\gg b_n$. As in OuterResonance §5,
$\mathcal B_n(\ell)\le\mathcal B_n(m)+O(n)$
by monotonicity of the continuum optimum and the square-root continuity of the wall term. Choose $c$ sufficiently small to absorb $C_2(1+r)$ in the lower bound on $d-1$. This proves (3). The intervals are disjoint because their reciprocal endpoints are within $1/m$ of different integers. They are interior by the triangular lattice count with $\alpha n/\ell^2$ bounded away from one. $\square$

**Scope.** Equation (15) bounds spatial derivatives of the interpolated displacement in a single packing. In particular it does not bound the integral of $-F_n'$ on the intervals of (3). The proof does not require continuation of a configuration through the interval or a common choice of holes on different maximizing branches.
