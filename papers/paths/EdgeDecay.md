# A uniform first moment at the edge for a growing deficit

A large total distortion of a crystal could in principle pay for a long contact chain in a thin layer all around the central hole. We prove that, on specified arcs, the **global optimality of the score** keeps the first moment of distortion bounded near the edge even when the total deficit grows as a small power. The reference curve for this result is a smoothed level of the **empirical** potential. Displacing this level by the a priori error in the continuous approximation could lose the entire estimate.

## 1. Statement

Use the centered square and notation of [BoundaryStress](BoundaryStress.md), except that the assumption on $d$ in (1) is relaxed. Fix $a_*\in(1-\delta,1)$ as there, $a=\alpha n/\ell^2\to a_*$, and take global maximizers $X$ on the closed constraint or the strict right trace at $t=1/\ell$. Put
$$
  d=1+\left((\mathcal B_n(\ell)-S(X))/n\right)_+,\qquad
  U(x)=n^{-1}\sum_{i=1}^n|x-x_i|,\qquad \sigma=\min_i U(x_i).
$$
Smooth $U$ by a nonnegative radial smooth mollifier of integral one supported in a ball of radius $1/(10\ell)$, using a fixed profile. With $\widetilde U$ the result set
$$
                K'=\{\widetilde U\le\sigma-C_0/\ell^2\},\qquad
                \Gamma'=\partial K'                               \tag{1}
$$
for a sufficiently large fixed $C_0$. In the physical coordinates of the square $\ell Q$ let $x'$ be signed distance to $\ell\Gamma'$, positive outside. For a triangle take this coordinate and the nearest curve point at its barycenter. The nearest point in the tube considered here is unique. The triangles at heights above ten are those of a Delaunay triangulation of the **original** sites, with arbitrary choices in ties. As there, $\eta_T$ is the longest side minus one.

Use the orientation with horizontal dense walls. Fix an interval $I$ of outward normals of positive length lying within $.02$ radians of a signed unit lattice direction. We can in particular take the full such interval at each of the six directions. In sums with subscript $I$ the nearest point is required to have normal in $I$. Define
$$
        E_I(h)=\ell^{-1}\sum_{I,\ 10<x'_T\le h} x'_T\eta_T .
$$

**Theorem.** There exists $\epsilon_*>0$ such that, if $d\le\ell^{\epsilon_*}$, then
$$
                      E_I(\ell^{1/20})\le C .                       \tag{2}
$$
The constants can depend on $a_*$. The assertion holds uniformly on a compact interval of these fractions, and we can take $\epsilon_*<1/40$. The tube is on the occupied side. There are no original sites on the other side of $\Gamma'$, and only a bounded physical distance is needed on the occupied side for coverage by unit disks of original sites. The extension of the contact results is in [GrowingStress](GrowingStress.md).

The proof first obtains an inequality on each long, almost flat arc. A replacement below a suitable height near $2R$ bounds the old distortion below $R$ by the distortion around the joining height plus a cost for misoriented patches. The latter cost is estimated by integrating angle changes **outwards**. Iterating an inequality with this tail gives (2).

## 2. Choosing the level and restoring population

The deficit and axis order here are those of [WeightedSurface](WeightedSurface.md) and [OuterResonance](OuterResonance.md). For now suppose only $d\le\ell^{1/40}$. The separated sites imply, uniformly on the unit square,
$$
  0\le \widetilde U-U\le C/\ell^2,\qquad
                c I_2\le D^2\widetilde U\le C I_2 .               \tag{3}
$$
Indeed, for a single summand within distance one in physical units use smoothing at scale $1/\ell$, with Hessian bounded by $C\ell$ after smoothing. There are boundedly many such summands at any point. For the others the error is bounded by $C\ell^{-2}$ times inverse distance in unit coordinates, with bounded average by annulus counting. The Hessians have the same inverse distance majorant before multiplication by $\ell^{-2}$. The lower Hessian bound follows by separation in a thin strip about any line as in WeightedSurface §1. In fact $\widetilde U\to V_{a_*}$ in $C^2$ by the same annulus estimate, truncation, and empirical convergence from [PopulationThreshold](../square/PopulationThreshold.md). In a disk of radius $r$ the omitted Hessian contribution is $O(r+1/\ell)$, uniformly at the center. The convergence applies also to right-trace maximizers, since they attain at least $\mathcal B_n-Cnd$, and one can use (6) of BoundaryStress with $Cd$ on the right. In detail, the distance energy discrepancy tends to zero and any empirical limit lies under the continuous cap by the truncated disjoint cells. Its energy is the optimum by the score bounds, so uniqueness in [HoleWidth](HoleWidth.md) applies.

Choose $C_0$ large in (1). Every original site lies outside, by (3). If $U(z)>\sigma+\sqrt2/n$ inside the square, then $z$ is within $1/\ell$ of an original site. Otherwise replace a site of minimal potential by $z$. The score increases since the gain is $n(U(z)-\sigma)$ minus the distance between the two positions. The change is strictly separated from all retained sites, so is admissible for comparison also on the right trace. This and the absence of sites strictly below the minimum give $\sigma\to\tau_{a_*}$. For a larger limiting value the empirical limit would miss an open subset of the occupied region. For a smaller value an open disk inside the limiting hole would require a positive fraction of the population for coverage, again impossible. Thus $\Gamma'$ tends in $C^2$ to $\partial K_{a_*}$, with uniformly positive gradient, uniform positive curvature bounds in unit coordinates and a common tubular radius. In particular for $x'\ge1$ within this tube we have coverage by original sites.

We record the rough estimate on a fixed tube of physical radius $b_0\ell$ for sufficiently small $b_0>0$:
$$
        \operatorname{dist}_{\rm Haus}(\Gamma',\partial K_a)
                     \le C\sqrt d/\ell,\qquad E_I(b_0\ell)\le Cd . \tag{4}
$$
In fact $\ell\|U-V_a\|_\infty\le C\sqrt d$ by (8) of BoundaryStress with this factor, since the mean error is $O(\ell^{-1}+d/\ell^2)$. Also $\sum_i(\tau_a-V_a(x_i))_+\le Cd$. For an upper bound on $\sigma$, all sites satisfy $V_a(x_i)\ge \sigma-C\sqrt d/\ell$. Their disjoint truncated cells have area at least $\alpha/\ell^2$ each and radius at most $1/(\sqrt3\ell)$, so the area of this superlevel inside $Q$ is at least $a-C/\ell$. The area loss per unit increase of level is bounded below by a positive constant near $\tau_a$, by the uniform gradient bounds there. This proves $\sigma\le\tau_a+C'\sqrt d/\ell$. If instead $\tau_a-\sigma=h\gg\sqrt d/\ell$, the band
$$
                   \tau_a-h/2<V_a<\tau_a-h/4
$$
is covered by the original disks and has area at least $ch$. It requires at least $c n h$ sites of potential $V_a\le\tau_a-h/8$, giving $n h^2\le Cd$. These bounds and the gradient comparison give the first estimate in (4). For the second, at distance $x'>C'\sqrt d$ use the weighted defect as in BoundaryStress (7), in a slightly larger tube. Here is the transfer to the triangulation of the original sites. For $x'>5$ within this tube an original site's Voronoi cell lies within one by coverage and convexity of the cell, following a segment out from the site. The triangulation covers the region at heights above ten, since one can surround each such point on a circle of radius three by the original covering sites. Any empty disk through a triangle meeting this region and of radius greater than one would contain a point of the covered region more than one from all sites, by moving from the triangle towards the center of the disk a distance at most two. Thus the triangles have diameter at most two, angle lower bound $\pi/6$ and bounded local counts. A triangle removed on passage to the saturated completion is within bounded distance of an added site, or belongs to a cyclic polygon with a different triangulation. In the latter case the sum of the new $\eta_T$ there is bounded below by a positive constant by compactness, since two equilateral neighbors cannot have a common circumcenter. The former case is controlled by the added-site term of the weighted estimate. This argument allows an empty disk of radius exactly one, which cannot be ruled out by the strict insertion test. Below the comparison distance $C'\sqrt d$ the crude bound on the number of triangles is $O(\ell\sqrt d)$, proving (4).

Use physical coordinates $(x,y)$ normal and tangent centered at a point of $\ell\Gamma'$ with $x$ outwards. Fix a large $R\le\ell^{1/16}$, and put $L=R^3$. In a rectangle of size $O(R)$ normally and $O(L)$ tangentially,
$$
 \begin{split}
    |x-x'|&=O(L^2/\ell),\\
             \ell(U-\sigma)&=A x+O((1+L^2)/\ell),
            \qquad 0<c\le A=|\nabla\widetilde U(\text{center})|\le C .
 \end{split}                                                       \tag{5}
$$
In this formula the potential and gradient are in unit coordinates at the corresponding positions. Any strict change in this patch with net addition of $r$ sites therefore satisfies
$$
                \Delta\sum x\le C_1 |r|+o(1) .                    \tag{6}
$$
A strict change deletes and inserts sites, requiring distances greater than one in physical lengths for pairs involving inserted sites only. To justify (6), there are $O(RL)$ sites involved. Restore the population on a disjoint arc of fixed positive length in unit coordinates. If $r>0$ remove $r$ original sites at physical distances between one and five from $\ell\Gamma'$. These exist in number at least $c\ell$ by coverage at distance three and separated centers of tests there. If $r<0$ insert $-r$ sites at distance three inwards, spaced at least three apart, using the absence of originals inside. Each such change costs at most a constant in $\ell(U-\sigma)$. Once the net population change is zero, the actual score increment times $\ell/n$ equals the increment of the sums of $\ell(U-\sigma)$ up to $O((RL)^2/\ell)$ by the exact quadratic identity. The total error of (5) on the changed sites is $O(RL^3/\ell)$. Both errors tend to zero uniformly in the range of $R$. As in BoundaryStress the strict comparison is valid for the right trace by approximating the retained sites. This proves (6).

## 3. How the loss of a patch is measured

For a physical packing in the flat coordinates (5) use the truncated Voronoi cells $C_p$ of [FreeEdge §2](FreeEdge.md) and write $C=\bigcup C_p$. Take a box $\mathcal U$ containing the changed points with a buffer of at least ten on all sides, of normal width $O(R)$ and tangential length $O(L)$ within the range of (5). Put
$$
 \begin{split}
 G &=\int_{\mathcal U\setminus C} x_+
                  +\sum_{p\in\mathcal U}
                    \left(\int_{C_p} x_+-\alpha x_p\right),\\
 M &=|\mathcal U\setminus C|+
                 \sum_{p\in\mathcal U}(|C_p|-\alpha).
 \end{split}
$$
Use the whole cell for each center, ordinary area in these integrals, and take the lower side of the box at $x=-20$. All changes below will be above $x=-1$. Because cells near the boundary of the box are unchanged,
$$
           G_{\rm old}-G_{\rm new}=\alpha\,\Delta\sum x,\qquad
                       M_{\rm old}-M_{\rm new}=\alpha r.           \tag{7}
$$
Use just the local replacement here, before restoring population. By (3) of FreeEdge, the terms of $M$ are nonnegative and at a center with $x_p\ge2$ the summand in $G$ lies between
$(x_p-r_0)(|C_p|-\alpha)$ and $(x_p+r_0)(|C_p|-\alpha)$, where $r_0=1/\sqrt3$. Contributions with $x_p$ or $x$ less than any fixed positive constant are bounded in absolute value by a constant times $L$. Consequently (6)–(7) imply
$$
                            G_{\rm old}\le C(L+G_{\rm new})        \tag{8}
$$
with the convention that one can add a fixed constant times $L$ to $G_{\rm new}$ to make the right side nonnegative. Indeed in $G_{\rm old}-C_1 M_{\rm old}$ take all contributions above height $2C_1+4$ with at least half their old $G$ weight, and in $G_{\rm new}+C_1 M_{\rm new}$ the same comparison is an upper bound by twice the $G$ weight. This handles both signs of $r$ without a small-count assumption on a particular patch.

The old loss controls
$$
    \sum_{\substack{20<x_T\le 4R\\ T\text{ in the buffered interior of }\mathcal U}}
                    x_T\eta_T\le C(G_{\rm old}+C'L).              \tag{9}
$$
The height upper cutoff can of course be reduced. Here is the local fact needed for (9). In a region of complete triangles with covering radius at most one, $\eta_T$ of any incident triangle at $p$ is bounded by $C(|C_p|-\alpha)$. In the cap calculation of [TwoVacancies §2](TwoVacancies.md), small area excess forces exactly six near-unit neighbors around $p$. Indeed in a limit of zero excess the angles of the disjoint caps of positive size must all be maximal and fill the circle. Local counts are bounded and any further site within distance $2r_0$ is impossible in such a limit by separation from the six neighbors. Hence for small enough area excess there are exactly six caps with half-angles close to $\pi/6$. Their angle deficiencies are bounded linearly by the area excess by the cap formula, so their lengths and mutual angle gaps differ from the regular values by the same order. They form the whole incident Delaunay star, since the six bisectors already bound a cell of radius $r_0+o(1)$ and the remaining sites have distance bounded away from $2r_0$. All incident triangle lengths have the required bound. For larger area excess use the diameter bound two. At the heights in (9) these assertions apply to the original triangles by (5) and coverage. Charging to incident sites with bounded multiplicity proves (9).

Conversely, in any unit square with complete triangular lattice matching to error $\gamma\ll1$ on its fixed enlargement, the absolute cell contributions centered there and the uncovered term there in $G$ are bounded by $C(1+|x|)\gamma$ if $x>10$. This is the local hexagon estimate in FreeEdge §2. In a bad square use $C(1+|x|)$ instead. We will also use this estimate in an unchanged part of the old packing directly with the sum of $\eta_T$ on a fixed enlargement in place of $\gamma$. This follows from the small-error development on a bounded patch or the same crude estimate for larger errors.

## 4. Attaching a patch with variable accuracy

In the rectangle of (5) use $|y|\le L/2$ and select one joining height $H$ in $[2R,2R+s]$, $s=10^{-6}R$. We will delete all sites with $x<H$ in this interval of $y$ (within the patch, down to $x=-10$), leaving the old sites above the join. For $R\ge R_0$ sufficiently large we will obtain a strict replacement satisfying
$$
 G_{\rm new}\le C\left(L+R^2+
    R\sum_{\mathcal A}\eta_T+
                  R^2 N_{\rm ang}\right).                          \tag{10}
$$
Here $\mathcal U$ can be taken to end at $H+20$ with a twenty-unit buffer in $y$, and the set $\mathcal A$ consists of all old triangles meeting
$$
           1.5R<x<3R,\qquad |y|<L/2+R.
$$
The number $N_{\rm ang}$ is defined below in terms of the orientation on squares of radius comparable with $s$. Constants may depend on the fixed ratio $s/R$. No derivative of the old point positions is used.

Divide the interval of $y$ into bins with lengths between $s$ and $2s$, and write $y_i$ for their centers. Let $E_i$ be the sum of $\eta_T$ on triangles meeting $Q_{20000s}(2R,y_i)$. Call a bin bad for size if $1+E_i>c_2 R$, with $c_2$ a sufficiently small positive constant. The sum of the $E_i$ is at most a fixed multiple of $\sum_{\mathcal A}\eta_T$. On all other bins choose the fits $A_i$ of [TwoLines](TwoLines.md) with inner square $Q_{20s}(2R,y_i)$. If its rotation, taking the value nearest zero modulo $\pi/3$, has magnitude greater than $.06$ in these coordinates, call the bin bad for angle. Their number is $N_{\rm ang}$. Bad bins of either kind will be treated by cutting with an empty buffer, costing $O(R^2)$ per bin. This cost for size-bad bins is bounded by the first and third terms of (10), on increasing $R_0$ as necessary. All constants below can be set before taking $c_2$ small, with $R_0$ then taken sufficiently large.

Consider a connected sequence of good bins. Choose the rotations near zero, and translate successive maps by lattice vectors to align them on overlaps. By the common fit and [LatticePhases (3)](LatticePhases.md), neighboring rotations differ by at most $C(E_i+E_{i+1})/R^2$ and the aligned maps differ by $C(E_i+E_{i+1})/R$ throughout the strip $-10<x<H+10$ over both bins. Indeed this holds first on a common square of radius comparable with $s$ and then by affine extension. Interpolate between successive maps with coefficients linear in $y$ between their centers and constant at the ends of the sequence, evaluating each map at $(x,y)$. Denote the result by $P$. With
$$
             B(y)=\sum_{i\ \rm in\ sequence}
                         (1+E_i)\exp(-|y-y_i|/(100R))
$$
we have, in bin $i$ with rotation $U_i$,
$$
 |P-A_i|\le C B/R,\quad |DP-U_i|\le C B/R^2,\quad
 |B'|\le B/(100R),\quad
 \int B(y)\,dy\le 200R\sum_i(1+E_i).                              \tag{11}
$$
Derivative estimates hold almost everywhere. We have $B\le C c_2 R$, since the centers are separated by $s$. In any patch of fixed radius we can use the same rotation for the differential bound after adjusting $C$.

Place new points at the solutions of
$$
       Q(x,y)=P(x,y)+C_3 B(y)(4R-x)R^{-2}(1,0)\ \in\Lambda .       \tag{12}
$$
Choose $C_3$ sufficiently large compared to the constants of the matching and (11), and then $c_2$ sufficiently small. For two candidate points at distance at most $1.2$ the label difference is nonzero and has length below $\sqrt3$, so is a unit vector. Indeed (11)–(12) give a perturbation of a fixed rotation with derivative error less than $.01$ on the segment. Orient the step toward increasing $x$. Its first physical component is at least $.4$ times its length by the lattice directions and the bound $.06$ on the rotation. The added term has strictly negative increment of magnitude at least $.3 C_3 B/R^2$ times the length by (11). It is in the horizontal direction, and strictly shortens the image of the step relative to its physical length, even allowing the derivative error of $P$. Thus these distances are strictly greater than one. All lattice labels are locally covered by (12) away from the ends with the ordinary fixed buffer. Indeed on a bounded ball the map differs from a rigid isometry, after translation at the center, by $O(B/R^2)$ with derivative of the error of the same order. Inversion on a smaller ball follows by contraction. The roots on bounded balls match a triangular lattice to $O(B/R^2)$ in the bulk of the strip.

We specify the top join. The exceptional unit squares in TwoLines with fixed buffers cost at most $C E_i R$ per bin. For uniform $H$ in the indicated interval, the expected number of them within twenty of the line is at most $C E_i$. Fix one $H$ with this bound on the **sum** over good bins, counting every exception in their fitted squares. Outside the affected unit neighborhoods, each old point within four of the join and each root there have matching labels, up to distance $C(1+C_3)B/R$ in physical positions. More precisely use the nearest lattice label under $P$ for the old site, with error $C B/R$ by (11) and the matching theorem. All labels are present locally on the old side with a fixed buffer by the two-way estimate of TwoLines. The inversion just proved gives the assertion about the roots. These labels agree on the overlaps where compared, by the aligned maps and uniqueness, with errors taken smaller than $.01$.

Insert the roots for $0\le x<H+1$ in the good sequences, with these exceptions.

* Leave a gap of four tangent units at the ends of each sequence and at the two ends of the patch. Omit roots within distance ten of the exceptional squares at the join.
* For roots within two of the join omit those whose corresponding old label is already retained. Use the local matching within three units. The old sites at $x\ge H$ are all retained.

At a good join, i.e. away from the affected neighborhoods and ends, there is exactly one choice per label near the join. Indeed the old partner of a root above $H+1$ is already retained, and if either site is within two of the join its partner exists with the stated small error. In particular each inserted root in the joining region satisfies $x\le H+C(1+C_3)B/R$. For a vector of length at most $1.2$ from new to old the labels are different and again must differ by a unit vector, by (11)–(12) and the small matching error. Its physical first component must be positive and at least $.4$ times its length. A component at most $-.4$ times its length is impossible by the height condition, since the length is at least $.9$ by comparison with the labels. The label difference is the rotated physical vector minus a positive horizontal quantity at least $C_3 B/R$, up to $O(B/R)$ with constant independent of $C_3$. The label is strictly shorter than the physical vector. This proves the remaining strict separations at the join. The omissions prevent any interactions requiring a comparison with an unmatched old site. The $y$ end buffers keep the distances from the untouched points outside the patch strictly above one. Near the lower cut there were no original points with $x<-1$ by (5).

In each bad bin instead insert any unit triangular lattice dilated by $1+R^{-3}$ in $0\le x\le H-4$, leaving the same four-unit buffers at both tangential ends of the bin. This completes the change. In computing $G_{\rm new}$, all costs at bounded $x$ are $O(L)$. At height above ten in a good bin, outside the bounded joining strip and the end buffers, the per-square cost for $x$ below the join is $O((1+x)B/R^2)$ by (11)–(12) and the cell estimate in §3. In the joining strip the cost is $O(B)$ per good square by the $O(B/R)$ matching and the single choice per label. The exceptional and adjacent squares cost at most $CR$ each. Their count at the join is at most $C\sum E_i$. In unchanged neighborhoods above the join use the old local errors from $\mathcal A$. These costs are bounded by the first three terms of (10) by integration of (11). The interior of the dilated lattice costs $O(L)$ in total by the same cell estimate. Its end and joining buffers cost $O(R^2)$ per bad bin by their area $O(R)$ and height $O(R)$. The sequence ends and the ends of the whole patch cost at most $C R^2(1+\#\{\text{bad bins}\})$, including the unchanged end strips in the box. This proves (10).

## 5. Angular cost and iteration

Write $E(h)=E_I(h)$, extended constantly beyond $b_0\ell$ in (4). We prove, for all sufficiently large fixed $R_0$ and $R_0\le R\le\ell^{1/16}$,
$$
                 E(R)\le C+C\int_{(R,\infty)}\frac Rr\,dE(r).
                                                                    \tag{13}
$$
Apply §§2–4 in boxes whose centers are spaced by $L/2$ in physical arclength along the indicated arc of $\ell\Gamma'$. Omit end portions of length $3L$ so the enlarged boxes still project within the arc. All positions with normal in $I$, away from end portions of length $O(L)$ and with $30<x'\le R$, are then within the interior used in (9) for some box by (5) and the normal coordinate bounds. Enlargements to $\mathcal A$ have bounded overlap. The omitted portion costs at most $C L R^2/\ell=O(1)$ in $E(R)$ by local counts, and bounded heights also cost $O(1)$. The $L+R^2$ term of (10) costs $O(1)$ in the normalized sum. The $\mathcal A$ term costs at most
$$
                      C\int_{(R,4R]}(R/r)\,dE(r).
$$
It remains to pay for the angle-bad bins.

Measure the orientation distance modulo $\pi/3$ of the Delaunay triangles to the prescribed crystal axes by the piecewise constant function $w$. Any one of a triangle's edges can be used. On the central square of radius $s$ in each angle-bad bin the integral of $w$ is at least $c_3 s^2$. Indeed the normal of the frame is within $.02$ of a crystal direction and the fitted lattice is more than $.06$ from the frame. By the class estimate on that square, except on an arbitrarily small fraction of its area the rotation is close to the fitted one. The difference between the polar rotation test and the edge test costs at most $C\eta_T$ on each triangle, hence at most $C E_i$ in the integral. Take $c_2$ sufficiently small. The squares have bounded overlap. Write $I'$ for the portion of the arc at physical arclength at least $L$ from its two ends. By our omission of the end boxes the cost in (10) of the angle-bad bins, summed and divided by $\ell$, is at most a constant times
$$
                \ell^{-1}\int_{I',\ 1.5R<x'<3R} w .
$$
Follow the normals outwards to distance between $b_0\ell/3$ and $b_0\ell/2$. At their far ends the arclength average of $w$ over the full boundary, also averaged over this distance, is $O(d/\ell)$. To see the rate, cover the fixed outer tube by finitely many buffered squares. The root mean square class error to the global comparison there is $O(d/\ell)$ by [ExteriorCoordinates §2](ExteriorCoordinates.md) and PhaseRigidity, using (4) and the weight bounded below there. This gives the angle estimate directly, since the angle component is included in the class distance. The passage from polar to edge angles costs $O(d/\ell^2)$ in the average. The change from the completed to the original triangulation on this fixed tube affects only $O(d)$ area in physical units by the preceding transfer. The period hypothesis of ExteriorCoordinates holds with the nearest periods as in [ResonantTurns §1](ResonantTurns.md), using [PhaseRigidity §8](PhaseRigidity.md).

Along the normals the jumps of $w$ are bounded by $C(\eta_T+\eta_{T'})$ on each common side. Each triangle is encountered on normals with a set of footpoints of arclength at most $C$ by the tubular Jacobian bounds. Therefore the last displayed integral with its normalization is at most
$$
            C R d/\ell+C(R/\ell)
                          \sum_{I,\ R<x'_T<b_0\ell}\eta_T+O(1).
$$
Here triangles hit by these normals have footpoints over $I$, since the normals over $I'$ have a physical arclength margin of at least $L$ at the ends and projection of a single triangle changes arclength by only a bounded amount. This proves (13) by (8)–(10), since $Rd/\ell$ is bounded.

Here is the absorption of the exterior tail. At dyadic scales write
$$
 E_j=E(2^j),\quad T_j=\sum_{k\ge j}2^{j-k}(E_{k+1}-E_k),
                         \qquad M_j=E_j+T_j .
$$
We have $M_{j+1}-M_j=T_{j+1}/2$ by direct subtraction. Equation (13) gives $M_j\le C_4+C_5 T_j$ with $C_5\ge1$ on the tested range. Hence
$$
        M_j\le (1-1/(2C_5)) M_{j+1}+C_4/(2C_5)
$$
whenever scale $j+1$ is tested. By (4) all $M_j$ are $O(d)$. Between $\lceil(\log_2\ell)/20\rceil$ and $\lfloor(\log_2\ell)/16\rfloor$ there are at least $(\log_2\ell)/80-2$ steps. Taking
$$
       0<\epsilon_*<
        \min\big(1/40,\ -\log_2(1-1/(2C_5))/80\big)
$$
proves (2) by iteration. All geometric choices were uniform on compact intervals of the limiting area fraction with the stated assumptions. $\square$

The small power here comes from an inequality at all the intermediate scales. Summability for each fixed scale separately would not give control of orientation changes on the way to the crystal in the exterior.
