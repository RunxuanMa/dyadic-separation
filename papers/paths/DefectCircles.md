# The first-order packing threshold with a sublinear capacity deficit

Let $N(L)$ be the largest number of unit-separated points in a closed square of side $L$. Write
$$
 s=\sqrt3,\qquad \alpha=s/2,\qquad
 \mathcal P(L)=L^2/\alpha+(1+1/s)L .
$$
The nearest integers to $2L,2L/s$ are denoted by $M,k$. Put
$$
      m=M/2,\qquad a=\alpha k,\qquad
      n_0=\left\lceil\frac{(M+1)(k+1)}2\right\rceil,\qquad
      L_0=\max\left(m,\frac{Mk}{\sqrt{M^2+k^2}}\right).
$$
The reference grid consists of the labels $(i/2,\alpha j)$ in $[0,m]\times[0,a]$ of even $i+j$. Scaling the two coordinates to a common side $L_0$ makes it feasible and gives $n_0$ sites. It will be important that $M$ may be odd, so a row need not reach both vertical walls.

**Theorem 1.** Let $L\to\infty$, $1\le H=o(L)$, and suppose there is a unit-separated packing with $n\ge\mathcal P(L)-H$. Then
$$
 \begin{gathered}
 |L-m|+|L-a|=O(H/L),\\
 \boxed{\qquad L\ge L_0-o(H/L),\qquad n\le n_0+o(H).\qquad}         \tag{1}
 \end{gathered}
$$
All errors are uniform in the sequential sense. In particular the side estimate holds for bounded $H$ with any bounded number of vacancies. For bounded $H$ the count $n\le n_0$ is already known exactly from Paper IV. The second line for unbounded $H$ pins down both leading terms, including the cost of a mismatch of either sign.

The application to counting individual integers is in [CapacityLaw](CapacityLaw.md). The proof below uses the geometric results of [SquareSurface](../square/SquareSurface.md), [LatticePhases](LatticePhases.md), [PhaseRigidity](PhaseRigidity.md) and [ExteriorCoordinates](ExteriorCoordinates.md). We explain the additional device first.

## 1. A boundary selection lemma

Work periodically on a two-dimensional flat rectangular torus of periods comparable to $L$, in the presence of the two axial reflections. We also use a fixed stretch of the coordinates by a positive diagonal matrix. Constants below may depend on the stretch. Let $A\to\infty$ sufficiently slowly, with $AH/L\to0$. Start with disks of total radii at most $C L/A$, each of radius at least a fixed large constant $r_{\min}$. The union includes the exceptional regions. Use a reflection-invariant list, repeating disks if necessary. All statements about circles in stretched coordinates refer to disks in those coordinates.

On the complement of these initial disks suppose a vector field $W$ satisfies
$$
     \int |\operatorname{sym}DW|\le C H,\qquad
                    \int |DW|^2\le C A H^2/L.                      \tag{2}
$$
Suppose $W$ is locally Lipschitz everywhere with periodic derivative. It may have additive periods. Also give a collection of bounded cells with bounded overlap and $O(1)$ cells meeting each unit disk. Mark one point of each cell. Use nonnegative numbers $e_i,b_i$ on the cells satisfying
$$
            \sum e_i\le C H,\qquad \sum b_i^2\le C A H^2/L.        \tag{3}
$$
The bounds in (2)–(3) can be required on the complement of smaller initial disks, enlarging them by a fixed amount to accommodate the cells. In the application $r_{\min}$ can be made larger than any fixed buffer.

**Lemma 2.** There is a disjoint, reflection-invariant family of disks covering all the initial disks, of total radii $o(L)$, with
$$
 \begin{split}
   \sum_D R_D\int_{\partial D} (|\operatorname{sym}DW|+|DW|^2)&=o(H),\\
   \sum_{\text{cells within }C_0\text{ of any circle}}(e_i+b_i)&=o(H)
 \end{split}                                                       \tag{4}
$$
for any fixed $C_0$. One can require the circles and their fixed buffers to miss the original exceptional regions. Here $R_D$ is the radius of $D$. In particular
$$
                \sum_D\left|\int_D\operatorname{div} W\right|
                 +\sum_D\left|\int_D\det DW\right|=o(H).           \tag{5}
$$

**Proof.** Merge intersecting closed disks, using the sum of their radii and the center of mass with weights the radii. For two disks this covers both by the triangle inequality. For a connected component one may merge along any spanning tree since processed disks continue to contain the original ones. The final center and radius of that component are independent of the tree. Use consistent nearby lifts on the torus, possible since total radii are $o(L)$. Merge all components simultaneously, repeating if new intersections occur. This respects the reflections. Between mergers increase every radius at speed equal to its radius, with stationary centers. On the time interval $[0,T]$, $T=(\log A)/2$, the total radii are $O(e^t L/A)=o(L)$, and the least radius is at least $r_{\min} e^t$. There are finitely many mergers.

The area swept out by the circles between mergers is disjoint up to null sets over the entire evolution. Integrating the first quantity in (4) in $t$ therefore costs $O(H)$ by (2). For a marked point $x$ the function
$$
                \max_D \big(R_D-\operatorname{dist}(x,c_D)\big)
$$
with $c_D$ the disk center is increasing with derivative at least $r_{\min}e^t$ between mergers and has only upward jumps. Within a fixed distance of a circle its absolute value is bounded by that distance by disjointness. Consequently the integral of $e^t$ over its times in the buffer is bounded by a constant. After the first half of the time interval the buffer also misses the initial disks, since each such point has acquired depth at least $r_{\min}(e^t-1)$.

At any time $O(e^t L/A)$ cells are in the buffer, by the radii and the local count bound. Thus, integrating only on $[T/2,T]$,
$$
 \begin{aligned}
   \int \sum_{\rm buffer} e_i\,dt&=O(H),\\
   \int \sum_{\rm buffer} b_i\,dt
   &\le C(L/A)^{1/2}
         \left(T\int e^t\sum_{\rm buffer} b_i^2\,dt\right)^{1/2}
     =O(H\sqrt T).
 \end{aligned}
$$
Averaging gives a time satisfying (4). We can avoid mergers and exceptional times for circle integration.

For a disk, with outward normal $\nu$ and unit tangent $\tau$,
$$
   \int_D\operatorname{div}W=\int_{\partial D} W\cdot\nu
                  = R_D\int_{\partial D}\tau\cdot DW\,\tau .
$$
The last identity follows by integrating the tangential derivative of $W\cdot\tau$. Also $\int_D\det DW=\int_{\partial D} W_1\,dW_2$ with positive orientation. Subtract the boundary mean of $W_1$ and use the circle Poincaré inequality to bound its absolute value by $R_D\int_{\partial D}|DW|^2$. The identities for Lipschitz maps follow by restriction to almost every radius or by smoothing. This proves (5). $\square$

For a positive definite diagonal matrix $S$, use physical points $x=S^{1/2}y$ and the transformed field $S^{1/2}W(S^{1/2}y)$. Its divergence is $S:DW$ in the new variables. Condition (2) is preserved up to constants since the derivative is changed by a congruence. Lemma 2 thus supplies, **for each fixed $S$**, ellipses for which $\sum_D|\int_D S:DW|=o(H)$ in physical coordinates. The choices may depend on $S$. Reflections still preserve the system.

## 2. The field and the estimates outside the starting disks

Complete the packing to a maximal one, and use the generic perturbation of the walls in LatticePhases §5. Write $L'$ for the new side, with $L\le L'\le L+O(L^{-3})$, and $n'\ge n$ for the completed population. Use coordinates from the new lower left corner. The first line of (1) follows from PhaseRigidity §8. The nearest integers do not change. In particular $M,k\asymp L$, and
$$
                   (m+3a)/4 = Mk/\sqrt{M^2+k^2}+O(H^2/L^3)       \tag{6}
$$
by Taylor expansion at $a=m$. The oriented count and strip estimates of SquareSurface with this deficit give the following bounds, as detailed in LatticePhases §5.

* Inner Delaunay triangles of the truncated Voronoi diagram have $\sum_T\eta_T=O(H)$, where $\eta_T$ is the maximum length excess over one.
* After an interchange of axes the horizontal walls are dense and vertical walls sparse. Outside $O(H)$ exceptional unit regions, each horizontal wall chain has shallow vertices, and the vertical wall chains alternate between shallow and deep vertices. Depth errors from $0,1/2$ respectively and tangential step errors from $1,\alpha$ on the respective walls have total absolute sum $O(H)$. These statements apply to the actual wall chains before projection.
* Project shallow sites to the walls as in SurfaceMatching §1. Reflect the square and repeat with periods $2L'$ in each direction. The resulting triangulation has bounded shapes, areas bounded below, and total absolute length error $O(H)$ per period. Off the exceptional regions the original inner triangles persist after projection. The gaps at vertical mirrors are filled by the triangles with two reflected deep vertices and a shallow one on the mirror. Their bases are horizontal. At horizontal mirrors the two projected meshes meet along the row of shallow sites. These local descriptions follow from the strict empty-circle tests of SurfaceMatching §1. One may put a fixed buffer around all local errors above any fixed small threshold, at cost $O(H)$ in the total radii.

Use [ExteriorCoordinates §§2–6](ExteriorCoordinates.md) on the whole reflected torus, with no central hole, and distortion bound $C H$. We recall exactly the version needed here. The two label periods are $(2m,0),(0,2a)$ and the identified parity lattice is $\Lambda_e=\{(i/2,\alpha j):i+j\equiv e\bmod2\}$ for some $e=0,1$. The proof there uses integral $m$ to specify the horizontal period and the mirrors. It applies also to $m=M/2$ with $M$ odd. Indeed $(M,0)$ is a lattice translation, and the mirror $x\mapsto 2m-x$ acts by $i\mapsto2M-i$ preserving parity. The period and axial identifications for arbitrary $M$ are exactly those in LatticePhases §6. On a mirror the alternating chain may then start with the other parity. No full-width horizontal row is assumed below.

There is a real Lipschitz map $P$ from physical coordinates to label coordinates with these periods and mirror identifications, agreeing off disks of total radii $O(L/A)$ with the actual affine maps on the projected reflected triangles. Use
$$
                 W(x)=P(x)-x,\qquad \lambda_0= A H/L .
$$
Globally $|DW|\le C\lambda_0$. On the retained triangles
$$
                      \sum_T |DW|_T^2\le C A H^2/L .              \tag{7}
$$
Here $|DW|_T$ denotes the matrix norm on an affine triangle. To specify uniformity, take the parameter $K$ of ExteriorCoordinates §3 equal to a fixed constant times $A$. The covering there costs $O(H/\lambda_0)$, the derivative bound is $O(\lambda_0)$ and its (7) gives (7) here. The real lift uses a fixed good fraction of pairs and requires just a sufficiently large $K$ and sufficiently small $KH/L$. Equivalently choose $A$ tending to infinity by diagonalization over fixed $K$ using these estimates with absolute multiplicative constants. The existence of period lifts is important even on the discarded disks. Add fixed neighborhoods of the exceptional triangles, wall stars and all four corners to the disks, with reflected copies. The extra $O(H)$ radii are absorbed. Include fixed enlargements so that all buffers and minimum starting radii of Lemma 2 are available.

On a retained triangle with maximum absolute length error $b_T$ in the projected triangulation, polar decomposition gives
$$
              |\operatorname{sym}DW|\le C(b_T+|DW|^2).
$$
In fact a rotation contributes only its squared angle error to the symmetric part. Therefore (2) holds. In (3) take for $e_i$ the local sums of the original and projected length and wall errors, and for $b_i$ the local sum of the norms of $DW$ on retained triangles. Use unit boxes with fixed buffers or the triangles themselves. The lower area bound, bounded diameters and (7) give (3). We can include fixed neighborhoods of both the unprojected and projected triangles meeting a cell. All uses of Lemma 2 below refer to this field and these bounds. In particular $W$ need not be small at a label near a removed region.

We record a consequence on the physical square $[0,L']^2$. Write $\Omega$ for its portion outside a selected family of final disks or ellipses. Fix a wall and keep the steps of its good chain in $\Omega$, testing inclusion by the midpoint of the projected wall step along the wall. For either orientation, if $y_j$ is the positive tangential increment and $y_*=1$ on dense walls or $\alpha$ on sparse walls, then
$$
                       \sum_{\rm kept}(y_j-y_*)=o(H).             \tag{8}
$$
The sum is signed. The tangent displacement between the ends of each step under $W$ is $y_*-y_j$, since projection keeps tangential coordinates and labels follow the indicated chains. Thus each consecutive portion telescopes. At each cut the endpoint value may be taken at the intersection of the circle or ellipse with the wall, at cost $o(H)$ in total, by integrating $DW$ over bounded segments in the buffers in (4). In fact each cut is within bounded distance of the chain endpoints, and each unit cell near a cut is used a bounded number of times since the disks are disjoint and have radii bounded below. Intersections too close to leave a whole step between them may be joined directly by the same estimate.

Every disk meeting a mirror is centered on it by disjointness and reflection symmetry, and corners are covered by disks centered on the corners. Across a removed interval the difference of the two tangent values is bounded by the integral of $|DW|$ on the corresponding semicircle. At a corner use the quarter circle to the perpendicular wall, where the component in question is constant by the mirror identification. Its value is zero or one of $m-L',a-L'$, hence $O(H/L)$. The arc costs sum to $o(H)$ by (4), since each unit cell sees bounded total length of the arcs. To justify the last bound, for disks of radii larger than a fixed large constant meeting a unit cell at their boundary, one can place a disk of fixed small radius in each, at bounded distance from the cell, and then use disjointness. The length in each cell for one circle is bounded, and fixed stretches change only the constants. This proves (8). Also (8) is unchanged on replacing the midpoint convention by any criterion differing only within a fixed buffer of the final boundaries, by (4).

## 3. The two strain bounds

Let $e_\pm=(1/2,\pm\alpha)$ and $e_1=(1,0)$. For an elementary label edge of direction $v$ in a retained triangle, the physical edge is $(I+DW)^{-1}v$. If its length is at least one, expansion gives
$$
                        v\cdot DW v\le C |DW|^2 .                  \tag{9}
$$
In particular this holds for **both** $e_\pm$ on every such triangle. Projection increases the normal component of edges incident at a single shallow vertex in the direction away from its wall, and the two diagonals in an artificial triangle come from such edges. Corners and all irregular fans are in the initial exceptions. Thus for any selection of final disks
$$
                \int_\Omega (e_\pm\cdot DW e_\pm)\le o(H)
$$
by (7).

In the horizontal direction the following argument is needed even though the number of edges touching walls is only $O(L)$. Away from mirrors (9) holds. On a dense mirror the two ends of a projected horizontal edge may have had different shallow depths. Its loss in squared length is bounded by the square of the sum of the two depths. To ensure a square sum $o(H)$, include in the initial disks every wall error exceeding a threshold $\tau\to0$ chosen slowly enough that $H/\tau=O(L/A)$. Use e.g. $\tau=\sqrt{AH/L}$. Their fixed enlargements are allowed by the radii estimate. Then the sum of squares of retained wall errors is $O(\tau H)=o(H)$.

For a step of a vertical wall chain let $b$ be the depth of its deep end after the shallow end is projected, and $y$ the tangential step. The diagonal condition gives
$$
                 b^2+y^2\ge1,\qquad
    b-\tfrac12+s(y-\alpha)\ge-(b-\tfrac12)^2-(y-\alpha)^2.
$$
The corresponding half of an artificial triangle in the square has area $by/2$ and the horizontal derivative of the first coordinate of $P$ is $1/(2b)$. Consequently its contribution to $\int (DW)_{11}$ is
$$
                   -\tfrac y2(b-\tfrac12)
        \le \tfrac{s\alpha}2(y-\alpha)
                    +O((b-\tfrac12)^2+(y-\alpha)^2).
$$
Each step gives one half triangle. Their signed first-order sum is $o(H)$ by (8). For boundary cuts replacing a partial triangle by the whole one or by zero costs $o(H)$ in total by (4). Thus
$$
                          \int_\Omega (DW)_{11}\le o(H).           \tag{10}
$$
In particular no row parity assumption enters the horizontal bound.

For $S_0=e_+e_+^t+e_-e_-^t=\operatorname{diag}(1/2,3/2)$ choose the ellipses of Lemma 2 for $S_0$. The estimate inside the ellipses applies on the whole reflected torus. By reflection the integral of $S_0:DW$ on its removed part is four times the integral in the original square. We conclude
$$
 L'\big[(m-L')/2+3(a-L')/2\big]
       =\int_{[0,L']^2}S_0:DW\le o(H) ,
$$
where the exact equality is integration between mirrors. Next do the same for $S=e_1e_1^t+\epsilon S_0$, for arbitrary fixed $\epsilon>0$. Use (10) and (9) outside those ellipses. Since $L'(|m-L'|+|a-L'|)=O(H)$, letting $\epsilon$ tend to zero after the side limit gives
$$
                   L'(m-L')\le o(H).
$$
Together with (6) and $L'-L=O(L^{-3})$ this proves the side estimate of (1).

## 4. Counting sites even when defects are present

For bounded $H$ use [SurfaceMatching](../square/SurfaceMatching.md) directly. Hence take $H\to\infty$ for the remaining argument. Use round disks from Lemma 2, on the physical torus. We claim
$$
                2+2\mathcal P(L')-2n'
                \ \ge\ \frac4s\int_\Omega(1-\det DP)-o(H).        \tag{11}
$$
Here the left side counts real sites. The right side involves a derivative only on the retained region. We verify (11) using the oriented charges to control everything in the discarded disks, including their possible intersections with the walls.

### 4.1 Charges on the two parts

Use the exact identity [WallFlux (8)](../square/WallFlux.md), with the second coefficient set of SquareSurface §1. The edge weight is $G(e)=(1-2x_e/L')\,g(e)$ at the edge midpoint of abscissa $x_e$. The wall rates $\lambda_W$ are $1$ horizontally and $1/s$ vertically. The identity for $2+2\mathcal P(L')-2n'$ has the following contributions:
$$
 \begin{array}{ll}
 \text{triangle }T&
        4|T|/s-1-\sum_{e\subset\partial T}G(e),\\
 \text{wall step }e&
        \lambda_W y+2y(b_1+b_2)/s-1+G(e),\\
 \text{corners}& \text{nonnegative}.
 \end{array}                                                       \tag{12}
$$
Here $b_1,b_2$ are the original depths, and the directions are those in WallFlux. At the vertical walls replacing the midpoint coefficient by the exact wall coefficient costs $O(1)$ in total.

Divide the inner triangles by centroid and wall steps by the midpoint convention of §2. The total contribution of the discarded terms is at least $-o(H)$. Indeed in each triangle replace the coefficient of $g$ by its value at the centroid. The sum of the absolute errors for **any subset** is $O(1+H^2/L')=o(H)$ by SquareSurface §4. In detail its affine coefficient gives a term bounded by $C|\xi_T-1|^2/L'$ on an equilateral comparison, plus $O(\eta_T/L')$ for the shape error, with $\xi_T$ the sixth power of a unit edge direction. The strip estimate in SquareSurface §3 with $D_1=O(\sqrt{L'}+H)$ gives $\sum|\xi_T-1|^2=O(L'+H^2)$. On the discarded part use the local triangle and wall inequalities of SquareSurface §§1,4 with this frozen coefficient. The payment for a large obtuse triangle is made either from the adjacent triangle at its longest edge or from the corresponding wall step. Such a payment cannot cross the chosen boundary, since the paying pair involves an edge of length at least $8/5$ and the fixed buffers meet only regular triangles and regular steps. This proves the asserted lower bound on the discarded contribution.

In the retained terms of (12) keep the midpoint coefficients. All edge weights cancel except on cuts, by oriented incidence. For an edge on a cut,
$$
     |G(e)|\le C\big(|DW|_T+\text{nearby projection errors}\big)
$$
using a projected incident triangle, since $g$ is smooth and vanishes on the six ideal directions of unit length. The sum of these costs is $o(H)$ by (4). The same holds if a fixed number of adjacent layers of cells along the cut are reclassified. The remaining wall terms $\lambda_W(y-y_*)$ sum to $o(H)$ by (8).

### 4.2 Area comparison on the retained terms

After these cancellations, a retained triangle contributes $4/s$ times its area minus the corresponding ideal area $s/4$, with the factor $4/s$ applied to the difference. A retained wall step contributes $4/s$ times the difference of the trapezoid area $y(b_1+b_2)/2$ and the ideal trapezoid area. Indeed the ideal area is zero on the dense walls and $\alpha/4$ on the sparse walls, and in both cases
$$
       \lambda_W y_*+\frac4s\,(\text{ideal trapezoid area})=1 .
$$

Project the shallow sites. The **sum** of the actual areas of the retained triangles and trapezoids changes by $o(H)$. To see this, give their boundaries consistent orientations. On each shared edge the swept areas cancel with opposite signs, including between an inner triangle and a wall trapezoid. Orthogonal projection of a shallow site does not change the foot on its wall, so the outer edges of the trapezoids on the wall are unchanged. At every remaining cut edge the swept area is bounded by a constant times the depths of incident moved sites, since the edge lengths are bounded. These terms sum to $o(H)$ by (4). This argument is also the signed polygon area formula of WallFlux (7) applied only to the retained faces. All corners lie in the discarded disks.

Now each resulting inner triangle is mapped by $P$ to an elementary triangle of area $s/4$. Each projected dense-wall trapezoid has zero area. Each projected sparse-wall trapezoid is exactly the half of an artificial triangle used in §3 and is mapped by $P$ to its ideal half of area $\alpha/4$. This follows since the mirror is mapped to the corresponding mirror, and the midpoint of the horizontal base is sent to the midpoint of its label base. These pieces tile the retained region except for the convention on cuts. Replacing the union by $\Omega$ in the integral of $1-\det DP$ costs $o(H)$, since the difference is confined to the fixed buffers and the integrand is $O(|DW|)$ there. This proves (11).

### 4.3 Closing the count

Since $1-\det DP=-\operatorname{div}W-\det DW$, (5) and the two reflections give
$$
 \int_\Omega(1-\det DP)
      =\int_{[0,L']^2}(1-\det DP)+o(H)
      =(L')^2-ma+o(H).
$$
For the last equality $P$ sends the square onto the label rectangle with the prescribed mirrors. Equivalently subtract the affine map with those periods and integrate the determinant on the whole torus, where periodic gradient and periodic Jacobian terms have zero integral. Reflection divides by four. From (11) we obtain
$$
      2n'\le 2+\frac{4ma}{s}+2(1+1/s)L'+o(H)
           =2+\! Mk+ M+k+o(H).
$$
Here $2(1+1/s)L'=M+k+O(H/L)$ by the period estimates. With $H\to\infty$ the bounded corner and parity terms are $o(H)$, so $n\le n_0+o(H)$. This proves Theorem 1. $\square$

## Sources and limits of the argument

The growing disks are a version of the ball construction for concentration of defects. Related methods include E. Sandier, [Lower bounds for the energy of unit vector fields and applications](https://doi.org/10.1006/jfan.1997.3170), 1998, and R. L. Jerrard, [Lower bounds for generalized Ginzburg–Landau functionals](https://doi.org/10.1137/S0036141097300581), 1999. Here the estimates on a selected boundary are for a symmetric gradient, a Jacobian and a discrete wall error. The proof uses no vortex-energy estimate. The circle identity permits the signed integral of the divergence to be small even when the field in a discarded disk has a large displacement. Nothing in the argument assigns a pattern to the sites inside those disks.

The packing estimates are independent of global score maximization. They restrict the populations eligible for a jump close to maximum density. The error $o(H)$ in the site count permits extra sites when $H$ grows, and the side estimate need not detect a change in the spacing on the far finer scale used in [CycleGrids](CycleGrids.md).
