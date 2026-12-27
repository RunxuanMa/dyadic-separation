# A jump exclusion on the side where the full lattice fits

Let $\alpha=\sqrt3/2,\ m=M/2,\ h_*=\alpha k$ for positive integers $M,k$. We use the centered square, the displacement at unit separation and the constants of [SquareLift](SquareLift.md).

**Theorem 1.** Fix $0<c_0\le C_0$. For all sufficiently large $k$ put $n=\lceil(M+1)(k+1)/2\rceil$. At **every** spacing $t=1/L$ with
$$
                c_0\le A=k(L-m)/2\le C_0,\qquad
                         0\le b=k(L-h_*)/2\le C_0,                 \tag{1}
$$
every maximizing configuration admits an instantaneous motion strictly increasing all contacts, respecting the walls. In particular there are no interior genuine jumps here. The same conclusion holds on sequences with $b\to0$ from below.

This result is about optimization, not just feasibility. In particular it does not require that all packings admit the motion. A row with small but repeated transverse changes could in principle give a nonzero total contact work. The proof bounds that work by the part supplied at the **horizontal** walls. The vertical walls have to supply a strictly positive additional amount.

## 1. Work and its possible locations

On a sequence satisfying (1), suppose some maximizer admits no such motion. In (2) of SquareLift write $W=(U,V)$, $s=\sqrt3$, and take $A,b$ convergent to $A_0,b_0$. The only contacts are on the three types of lattice steps. By the linear alternative there is a nonnegative self-stress. Explicitly, at each site $p$, with actual position $X_p$ in the enlarged square, we have
$$
             \sum_q l_{pq}(X_p-X_q)=\sum_\nu w_{p,\nu}\nu
$$
where $l_{pq}=l_{qp}\ge0$ are on contacts, and $w\ge0$ are on active walls of outward normal $\nu$. This also follows by requiring strict signs at all active walls, since no dependence is possible with just wall rows. Scale the loads so that $\sum l=L$, counting contacts once. Write $B_x,B_y$ for the total wall forces on the right and top. Opposite wall forces are equal. If $d=X_q-X_p$ on an oriented contact, testing with position one component at a time gives
$$
       B_x=L^{-1}\sum l d_x^2,\quad B_y=L^{-1}\sum l d_y^2,
       \qquad B_x+B_y=1,\qquad B_x\ge1/4-o(1).                   \tag{2}
$$
Pass to limits $B_x^0,B_y^0$. The last inequality follows from the three directions. At every vertical or horizontal cut avoiding vertices the transmitted total force in its normal direction is $B_x$ or $B_y$, by summation on one side. In particular the sum of the horizontal contact loads meeting any normalized $x$ interval of length $\delta$ is $O(k\delta+1)$ by integrating the vertical cuts. The corresponding bound holds on all contacts using their nonzero horizontal components. For diagonals we also have the bound on any normalized $y$ interval of length $\delta$.

As each original lattice step $e$ and actual contact vector $d=e+\Delta W/k$ are unit vectors,
$$
       \frac1{2k}\sum l|\Delta W|^2=\sum l d\cdot\Delta W
                                  =2 A B_x+2 b B_y .              \tag{3}
$$
A wall contact has the indicated normal component exactly because the corresponding label must be on that wall of the reference rectangle.

### Away from the central horizontal line

We claim that the left side of (3) from every closed region away from $y=0$ is $o(1)$. We always use reference normalized coordinates for locations, or equivalently the actual ones up to $o(1)$.

To check concentration on the dividing curves, take a weak limit of the matrix measures
$$
       \sum l\, d\otimes d\,\mathcal H^1
                       \mathbin{\restriction}[X_p/L,X_q/L].
$$
Their traces have bounded mass and each has mass $O(r+1/k)$ on disks of radius $r$ by the cuts. The limiting trace is the sum of the three nonnegative limiting direction measures, and the matrix on each is its original unit projector by uniform convergence of the directions up to sign. The limit has zero divergence in the open square, by equilibrium tested on smooth functions. Its restriction to a smooth interior curve has only tangent components. Indeed in a small chart with defining function $f$ use a smooth vector test times $f\chi(f/\epsilon)$, with $\chi$ a smooth cutoff equal to one near zero. The gradients are bounded and converge to the normal term supported on the curve. Positive semidefiniteness then removes every projector with nonzero normal component. Points have zero mass. These arguments also apply to the directional work measures, since they are dominated by a fixed multiple of the corresponding trace measures by (2) of SquareLift. In particular at the vertical axis no direction can contribute. At the vertical sides use the vertical cut estimate directly. At a horizontal side only horizontal edges need consideration by the horizontal cuts.

Inside the upper right quarter the limiting field is locally constant off the two curves $x=h(y)$ and $c(x,y)=g(x,y)$ of SquareLift, so work vanishes there by the local uniform convergence. Throughout the quarter $P=U+sV$ tends **locally uniformly** to $A_0+s b_0$. Indeed on the line in direction $(1,s)$ through any point there are arbitrarily close points on either side off both curves. Use uniform convergence at those points and squeeze along a lattice line by (6) of SquareLift with error $O(1/k)$ per step. The line has normalized slope $M/k\to s$ on the mesh. At the straight boundary $x=h(y)$ the only possible tangent contact has the down-right direction. On these contacts $\Delta P=o(1)$ and $d\cdot\Delta W=O(1/k)$ give $\Delta W=o(1)$ by independence of the two directions.

For clarity, the assertion about lines and the remaining curve follow directly from the potential formula of SquareLift. The curve $c=g$ is a strictly increasing real analytic graph in the open quarter, since $\partial_x(c-g)>0$ there and the distance integrals for $c,g$ are analytic in the interior (one may integrate on the four sides). Its tangent can be a lattice direction only at isolated points unless it is a straight line of slope $s$. The graph continues down to the origin by (13) of SquareLift, so such a line would have to be $x=y/s$. But
$$
          c_{xxx}(0,0)=c_{xyy}(0,0)=-2\sqrt2 ,
$$
by differentiating the side integral for $c$. For example the first derivative of order three is
$-3\int_{-1/2}^{1/2} t^2(1/4+t^2)^{-5/2}\,dt$.
The coefficients of $x^3$ and $xy^2$ are thus different. Substitution shows $c(y/s,y)-c(y,y/s)/s$ has a nonzero cubic coefficient. This also proves the assertion used in squeezing $P$. The countable set of exceptional tangencies has no mass.

At the top side, away from the center and corners, $W\to(A_0,b_0)$ uniformly on approach from the right quarter. In fact both upward diagonals ending at a site approaching the top can start in an interior constant region at arbitrarily small fixed limiting distances. This gives
$$
                     s V\ge s b_0+|U-A_0|-o(1)
$$
along any approaching sequence, by (6) of SquareLift and then sending the distance to zero. On the top row $V\le b$ gives both equalities in the limit. Continuing both upward rays from a near-top site to the top row gives the reverse comparisons since their lengths are $o(k)$. This handles the horizontal contacts. Use reflections on the other sides. All these arguments use domination by the direction measures on exceptional sets, not a bound on the number of contact edges on a curve. This proves the claim.

## 2. Force through a shrinking central band

We now bound the horizontal work in the limit by $2b_0 B_y^0$. We use the vertical force decomposition from [BandWork §§3–4](BandWork.md) with the row estimate (5) of SquareLift. In particular the argument must allow a path chosen according to force, instead of a typical column. We give the details of this version.

Orient each contact of nonzero vertical component upwards in **actual** height, and give it flow $l|d_y|$. The flow is acyclic. It decomposes into paths of total mass $B_y$ from bottom to top, by equilibrium, including at the vertical walls. Denote the path measure by $\mathfrak p$. Row number increases by one on diagonal steps and is unchanged on horizontal steps. With $N$ the number of horizontal moves of a path, we have
$$
              \int N\,d\mathfrak p
                =\sum_{\rm horiz}l |d_y|=O(1)                     \tag{4}
$$
since $d_y=\Delta V/k$ there. A horizontal move has $\Delta V>0$ in this orientation. With $H$ the sum of those increases on any specified set of horizontal edges,
$$
      \tfrac12\int H\,d\mathfrak p
          =\frac1{2k}\sum_{\rm specified}l|\Delta W|^2+o(1),        \tag{5}
$$
since $\Delta U=O(1/k)$ on horizontal contacts. Zero vertical component on such a contact gives zero change.

Fix small $\eta>0$. Retain the two closed horizontal intervals
$$
         \eta\le |x|\le 1/2-\eta ,
$$
called the inner intervals. Enlarge them by $\eta/2$ at either end to obtain two outer intervals. By the result of §1 and diagonal extraction we can take two cuts at row heights tending to zero on the upper and lower sides, at distances between $\delta_k$ and $2\delta_k$ from zero, with $\delta_k\to0$ sufficiently slowly and $k\delta_k\to\infty$. We take cuts through rows, retaining the end rows. The following hold.

* Off this band the total work is $o(1)$. Diagonal work inside it is $o(1)$ by the cut bound.
* On the two bounding rows, in the outer intervals $U$ tends uniformly to $A_0\operatorname{sgn}x$ and $V$ tends uniformly to $\pm b_0$ according to the cut. Use (3) and the local uniform convergence in SquareLift first for each fixed small distance to the center line.
* Within the band on either outer interval, with $A'=A\operatorname{sgn}x$ there and $s_j=\max |U-A'|$ on the row portion, one has $\sum(s_j+\operatorname{var}_j U)\le C_\eta$ by (5) of SquareLift.

Denote by $H$ the sum in (5) on the band and inner intervals, using edge midpoints. The discarded horizontal work inside the band is $O(\eta)+o(1)$ by vertical cuts. We will show
$$
                         \limsup\int H\,d\mathfrak p
                                      \le 4 b_0 B_y^0 .            \tag{6}
$$
For a portion of a path staying in one outer interval within the band, the sum of absolute changes of $V$ on the diagonal contacts is bounded by $C_\eta$. Indeed every upward diagonal of horizontal sign $\varepsilon=\pm1$ satisfies
$$
                  s\Delta V\ge -\varepsilon\Delta U-O(1/k),        \tag{7}
$$
with equality up to $O(1/k)$ on contacts. Use $\sum s_j\le C_\eta$ and the fact that each row is visited just once in the progression of diagonal steps. By telescoping $V$, all horizontal increases on such a portion have bounded sum too.

The contribution to the integral in (6) from paths with $N>D$ is $O_\eta(1/D)+o(1)$ for any fixed large $D$. To see this, split into portions in outer intervals that visit an inner interval. A path with several such portions must travel at least a fixed multiple of $\eta k$ horizontal lattice units between the inner visits through the exterior of their outer intervals. Diagonal steps in the entire band contribute $o(k)$ horizontal travel. The number of portions needed is thus at most $1+C_\eta N/k$ for large $k$. Use the preceding bound on each portion and (4).

Fix $D$ and restrict to the remaining paths visiting an inner interval on a horizontal move. They stay in one outer interval through the band. For almost every $x_0$ in an inner interval, whenever the path has such a move within $2/k$ of $x_0$, we have
$$
                           H\le 4b_0+o(1).                         \tag{8}
$$
As usual an extraction is allowed. To prove this, take a limiting finite measure of the horizontal variations of $U$ on the outer intervals projected to $x$ from the band. Omit its atoms. For a sufficiently large fixed $C$, inside $|x-x_0|\le C\delta_k$ the sum over band rows of oscillations of $U$ is $o(1)$ for every remaining $x_0$. This follows by first using closed fixed neighborhoods of $x_0$ in the weak convergence, and then shrinking the neighborhoods. All sites of the path through the band are in this strip. Let $u_j$ be one value of $U$ in each such row portion and put
$$
                    D_*=\frac1s\sum |u_{j+1}-u_j|.
$$
Start near $x_0$ on the lower cut. On each upward lattice step choose the sign so $-\varepsilon(u_{j+1}-u_j)=|u_{j+1}-u_j|$. These steps stay in the strip if $C$ is sufficiently large, and they need not be contacts. Inequality (7), the summed oscillation bound and the bounding row values show $D_*\le 2b_0+o(1)$. On the actual path the diagonal changes instead sum to at least $-D_*-o(1)$. Since the total change is $2b_0+o(1)$ and horizontal increases are nonnegative, this proves (8).

To pass from (8) to force averages, suppose paths with $N\le D$ violating (8) by a fixed positive margin have mass bounded below on a subsequence. On each mark one horizontal move in the inner intervals. In a bin of $x$-width $1/k$ the total marked mass is $O(1/k)$ by (4) locally, using $|d_y|\le C/k$ and the vertical cut bound. The union of marked bins thus has length bounded below. Its limsup has positive length and contains an $x_0$ where the preceding proof applies, a contradiction. The integral of the excess for $N\le D$ tends to zero by the boundedness on such paths. Now send $D$ to infinity. This proves (6).

Combining (3), (5) and (6), then sending $\eta$ to zero, gives
$$
               2 A_0 B_x^0+2 b_0 B_y^0\le 2 b_0 B_y^0 ,
$$
contrary to (2) and $A_0\ge c_0$. This proves the assertion under (1). Absence of a self-stress gives a strict direction by the linear alternative. Small positive times along this direction give strict separation, hence continuity from the right by continuity of the score. $\square$

## 3. Approaching zero vertical allowance from below

Suppose $b<0$ with $b\to0$ and $A$ still bounded above and bounded away from zero. FullCount and the upper estimate in SquareLift through (12) there apply without change. For the lower estimate take the trial field there with $B=0$ and mix in the affine field
$$
              U=2Ax,\qquad Z=2B' y,\qquad B'=-c_0/4
$$
with proportion $B/B'$ where $B=s b$. The horizontal increments in the affine field are positive and both diagonal projection increments are $2A/M+2B'/k>0$ before the factor $1/2$. All wall bounds hold after mixing. This attains the integral for $B=0$ up to $o(k^2)$ in the linear score. The proof in SquareLift now gives convergence in measure and local uniform convergence on constant regions, though the error here need not give its row estimate (5). In the limiting field with $B=0$, every point of $y=0$ away from the middle and the two ends lies in such a constant region, since $c>g$ in a neighborhood on the right and likewise by reflection on the left. Hence §1 alone gives vanishing work, using the cut bounds at the three omitted points. This contradicts (2)–(3) and proves the last assertion. $\square$

### Range

For example when $3k^2-M^2=2$ one has $h_*-m\sim 1/(2\sqrt3 k)$. This note excludes all $L$ with $0\le k(L-h_*)\le C$ for any fixed $C$, including approaches just below $h_*$. The gap between $h_*$ and the minimum possible side is on the scale $1/k$ as well. The proof above does not give a jump exclusion in that entire gap or at arbitrarily larger sides.
