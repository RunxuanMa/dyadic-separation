# A straight chain at a free boundary of a triangular crystal

A contact chain along the edge of a central hole would affect the limiting balance of forces. This note proves a local replacement theorem to test for such chains. It uses unit distances and a **linear** reward, as obtained by magnifying the edge of a potential level set. The application to the original square is in [BoundaryStress](BoundaryStress.md).

Take coordinates $(x,y)$, with $x$ measured normally into the occupied region. Write
$$
              s=\sqrt3,\qquad \alpha=s/2,\qquad r_0=1/s .
$$
Use a random locally finite configuration $Z$ whose law is invariant under all translations in $y$. Throughout, integrated quantities for this law have the following convention. For a stationary sum or integral we take its expectation **per unit length in $y$**, restricting the centers of summation or the variable of integration to $0\le y<1$. Write $\langle\,\cdot\,\rangle$ for this operation. Integrated charges can be transferred between cells and their centers, or between neighboring faces, without changing this expectation. For bounded transfers and bounded $x$ support this follows by taking a long interval and dividing by its length. Nonnegative transfers follow by integration of the translation-invariant intensity, or by truncation, and absolutely integrable ones by subtraction.

## 1. Hypotheses and result

Suppose almost surely that

1. $Z\subset\{x\ge0\}$ has separation at least one. No finite replacement, even changing the number, can strictly increase the sum of the $x$ coordinates changed, if all distances involving the newly added sites are **strictly** greater than one. In particular every point of $x>0$ is within one of $Z$.
2. In $x>10$ use its Delaunay triangulation. Write $\theta_T$ for the angle of one of the three edges modulo $\pi/3$, $\eta_T=\max_{e\subset T}(|e|-1)$ and $(x_T,y_T)$ for its center of mass. We have
$$
               \left\langle\sum_{x_T>10} x_T\eta_T\right\rangle
                                                       <\infty. \tag{1}
$$
Far from the edge these are ordinary Delaunay triangles with circumradius at most one, angles at least $\pi/6$ and diameter at most two. Equivalently one may first extend to a saturated set on the other side. In a cyclic face choose any stationary triangulation, for example by lexicographic order. A change of diagonal there affects only patches with a fixed positive amount of distortion.
3. The bulk lattice has orientation $\theta_0$ with $|\theta_0|<.01$ relative to the $x$ axis. More precisely the angle in the triangle at $(R,0)$ converges in probability modulo $\pi/3$ to $\theta_0$ as $R\to\infty$, with either choice on edges. No direction of a nonzero vector in this triangular lattice is parallel to the $y$ axis.

**Theorem.** With probability one $Z$ contains no two-sided infinite chain
$$
                       \{(h,b+j): j\in\mathbb Z\}.                 \tag{2}
$$

There are two parts to the proof. At an equilibrium for finite replacements the mean loss at the free edge, in the convention below, is at most zero. A chain would cost more than $.03$ in that convention. A constant term due to the second moment of an individual hexagon is kept throughout.

## 2. A formula for mean loss

At a site $p$ let $C_p$ be the Voronoi cell intersected with the disk of radius $r_0$ about $p$. Write $x_p$ for its first coordinate, $C=\bigcup C_p$ and use $x_+=\max(x,0)$. The following version of [TwoVacancies (2)](TwoVacancies.md) will be useful:
$$
             |C_p|\ge\alpha,\qquad
  \left|\int_{C_p}(z-p)\,dz\right|\le r_0(|C_p|-\alpha).            \tag{3}
$$
Here is a verification of the constant. The caps cut from the disk have disjoint interiors. Overlap would give three unit-separated sites in a disk of radius less than $r_0$, impossible by summing squared distances from their centroid. At unit disk scale the cap half-angle $t$ is at most $a=\pi/6$. The loss in area is $t-\sin t\cos t$ and the magnitude of its moment is $(2/3)\sin^3t$. Assign the circle the area density $(a-\sin a\cos a)/(2a)$ and vector density $e(\phi)/12$, with $e(\phi)=(\cos\phi,\sin\phi)$. The latter integrates over a cap arc to a vector of length $\sin t/6$ in the cap direction. The vector error on an uncovered arc is bounded by its assigned area. On a cap the required inequality is
$$
              0\le\sin t/6-(2/3)\sin^3t
                       \le \sin t\cos t-t\sin a\cos a/a .
$$
For the upper bound the difference between right and middle vanishes at both endpoints, starts with positive derivative since $5/6>3\sqrt3/(2\pi)$ and has second derivative $\sin t(1/6+4-4\cos t-6\sin^2t)$, changing from positive to negative just once. Sum these comparisons, using the zero integral of the vector density and the regular hexagon for the area. Rescaling proves (3).

Take a smooth cutoff $\chi$ equal to one on $(-\infty,1]$ and zero on $[2,\infty)$, with values in $[0,1]$, and write $\chi_R(x)=\chi(x/R)$. Define
$$
 \begin{split}
 L(Z)&=\lim_{R\to\infty}\left(\int_0^\infty x\chi_R(x)\,dx
                        -\alpha\left\langle\sum_p x_p\chi_R(x_p)\right\rangle\right),\\
 G(Z)&=\left\langle\int_{\mathbb R^2\setminus C} x_+\,dz
             +\sum_p\left(\int_{C_p} x_+\,dz-\alpha x_p\right)\right\rangle .
 \end{split}
$$
Then
$$
                        L(Z)=G(Z)-5/144 .                          \tag{4}
$$
These formulas also apply without hypothesis 1 on replacements if the separation and half-plane conditions hold, the estimates at infinity below hold and there is local integrability. In particular we will make changes in a strip of bounded width.

To prove (4), in the far region the uncovered area in a triangle is at most $C_1\eta_T$. Indeed the triangle is within $C_1\eta_T$ of an equilateral one up to rigid motion, and one can enlarge the three radii by $C_1\eta_T$ for coverage. At a site the absolute area difference from $\alpha$ is bounded by a constant times the sum of the errors in a fixed neighborhood. This follows from the six triangles of a complete small-error star and the bisector equations, and a fixed positive error covers all other cases. The same reasoning gives a bound for the change of its second moments from those of a regular hexagon, whose normalized second moment in any one direction is $5/72$ by division into six triangles. Thus (1) and (3) give absolute convergence of the terms in $G$, and (3) gives nonnegativity of the site terms for $x_p\ge r_0$.

Decompose the difference defining $L$ into uncovered area and integrals on the cells. In the transition band of the cutoff expand $x\chi_R(x)$ to second order at each center. Replacing the constant and first-order terms by those for $G$ costs $o(1)$ by the integrable tails and (3). Third derivatives are $O(R^{-2})$, giving total remainder $O(R^{-1})$. The quadratic term gives
$$
              (5/144)\int_R^{2R}(x\chi_R(x))''\,dx+o(1)
                          =-5/144+o(1).
$$
Indeed one may replace the cell second moments by $(5/72)|C_p|$ and then integrate the second derivative over the cells instead, by the preceding bounds and the third derivative estimate. This proves (4). For a triangular lattice of uniform phase restricted to $x\ge0$, direct averaging of the sum in $L$ gives zero.

## 3. The price of a chain

Assume there is such a chain with positive probability. We may condition on its existence and then on the smallest $h$ in (2), which is intrinsic and invariant. The value is attained since any chain within bounded $h$ uses a site in a fixed bounded rectangle. These conditionings preserve stationarity, for almost every $h$ in the disintegration. It suffices first to impose invariance at rational translations and then use continuity of translations of locally finite point measures. The moment condition survives. For the bulk orientation one can use the following observation, also useful later. From (1), on almost every fixed horizontal ray in $x>12$ the sum of the errors of all triangles crossed is finite. This follows by stationarity, since each triangle contributes over a set of $y$ of length at most two. The angle changes across successive triangles are bounded by $C_2(\eta_T+\eta_{T'})$ modulo $\pi/3$ by comparison with the common edge. Thus the orientation has a limit along the ray, necessarily $\theta_0$ by hypothesis 3. This almost sure fact survives the conditionings. The same reasoning deals with any edge choices, using all incident triangles.

The outer points $Z_o=\{p:x_p\ge h\}$ consist of the chain and sites with $x_p\ge h+\alpha$. The inner points have $x_p\le h-\alpha$, by taking the nearest chain site. The outer set covers $x\ge h$ with unit disks. Up to $h+\alpha$ use the chain itself, and beyond that the inner sites cannot help. Triangulate this half-plane with the chain as its boundary. To see the radius bound, reflect the outer sites across the chain line. The reflected set has separation at least one and covering radius at most one. Every chain edge is Delaunay by the strictly empty disk on its diameter. On restricting a Delaunay triangulation, these edges bound the required triangulation. Except in a bounded strip it is the same triangulation as in (1).

We claim that
$$
 \gamma=\lim_{R\to\infty}\left(
    \left\langle\sum_{Z_o}\chi_R(x_p)\right\rangle
      -\frac1\alpha\int_h^\infty\chi_R(x)\,dx\right)\le .23 .      \tag{5}
$$
Write $d_T=2|T|/\alpha-1$. Summing the triangle angles divided by $\pi$ with weights $\chi_R$ at the vertices counts an interior site twice and a chain site once. Replacing this triangle average by its area average has total error $o(1)$, using $O(R^{-1}\eta_T+R^{-2})$ in the transition band as in [WeightedSurface (2)](WeightedSurface.md). This gives $2\gamma=1-\langle\sum d_T\rangle$. The sum is integrable by (1). Use the directed weights $g$ of [WeightedSurface (5)](WeightedSurface.md), for which $|\sum_{\partial T} g(e)|\le d_T$. Summing the clockwise edge sums against $\chi_R(x_T)$ and passing to the limit gives
$$
        \left\langle\sum d_T\right\rangle\ \ge\
          |(V_g(\pi/2)-V_g(\theta_0))\cdot (0,1)|.
$$
Indeed using exact edge averages of $\chi_R$ in place of the frozen value cancels interior edges and gives the chain term. In the difference replace $g(e)$ by $V_g(\theta_T)\cdot e$ with error $O(\eta_T/R)$ per triangle in the transition band. Green's formula there gives the opposite bulk term, using boundedness and convergence of the angles, since the integral of $\chi_R'$ is $-1$. Equivalently subtract the constant edge form $V_g(\theta_0)\cdot e$ at the outset so that this bulk term vanishes. The angle distance modulo $\pi/3$ is at least $\pi/6-.01$. By the verified angular bound the supremum of the right side is at least $.598(1-.06/\pi)>.54$, which proves (5). This is the only use of the [finite certificate](WeightedCertificate.md).

Put $c=1/4$, $d=h+c$. On every outer site other than the chain, $x_p-d\ge\alpha-c>r_0$. Its contribution $x_p-d$ is at most the integral of $(x-d)_+$ over its cell divided by $\alpha$, by (3). Using the cutoff introduces the same quadratic correction as in (4), with limiting size $5/144$ on the right of the upper bound. Precisely,
$$
 \begin{split}
  \alpha\left\langle\sum_{Z_o}x_p\chi_R(x_p)\right\rangle
       &\le d\int_h^\infty\chi_R+\alpha d\gamma-\alpha c\\
       &\qquad+\int_d^\infty(x-d)\chi_R(x)\,dx+5/144+o(1).
 \end{split}                                                       \tag{6}
$$
Here subtract $c$ once per unit length on the chain. For the remaining sites use the cell calculation for $(x-d)\chi_R$, with nonnegative uncut cell errors as just shown. The integral over the cells is bounded above by the integral over the half-plane on the second line.

If $h<\alpha$ there is no inner contribution. For $h\ge\alpha$ it is bounded by
$$
 \alpha\left\langle\sum_{Z\setminus Z_o} x_p\right\rangle
                  \le (h-\alpha+r_0)^2/2+.095 .                  \tag{7}
$$
Use the cell integrals of $x_+$ again. For $x_p<r_0$, just the disk of radius $1/2$ in the cell gives at least $(\pi/4)x_p$. There are at most $(1+r_0)/(\pi/4)$ such sites per unit length by disjoint disks. Their total possible error is at most $(\alpha-\pi/4)r_0(1+r_0)/(\pi/4)<.095$.

From (6) the lower bound on $L$, before subtracting (7), is
$$
        h^2/2-c^2/2-.23\alpha(h+c)+\alpha c-5/144 .
$$
On $h<\alpha$ minimize at $.23\alpha$. On $h\ge\alpha$ subtract (7) and minimize at $\alpha$, since $\alpha-r_0>.23\alpha$. Both minima exceed $.03$ (one can use $1.73205<s<1.73206$ and $3.14159<\pi<3.14160$). Thus
$$
                                 L(Z)>.03 .                        \tag{8}
$$

## 4. An interior estimate for joining patches

Here and below constants written as $C_j$ or $C$ are independent of scale. On a square of side $r\gg1$ and its fixed enlargement suppose all triangles are present and $\sum\eta_T\le E$, for sufficiently small $E$. Then, in a smaller concentric square, the sites are matched to a triangular lattice with error at most
$$
                                C E/r .                           \tag{9}
$$
This includes all lattice sites with the usual fixed buffer at the sides of the smaller square. The assertion is local. There is no error proportional to the total diameter of the region being filled.

Here is a proof. Small errors give six triangles at every interior star. Develop into unit equilateral triangles by extending across edges. The development is single valued in the square, since passage around an interior star preserves the coordinates. One can work directly with paths inside a buffered open square, using that loops avoiding the vertices are generated by the small vertex loops. The affine gradients differ across an edge by at most a constant times the two errors and are within $C\eta_T$ of rotations. On a smaller square they are therefore all within $CE$ of one rotation. Integrate on segments to see that the development is bi-Lipschitz there and that its image contains a comparable square with a fixed relative margin.

Use the inverse map from the lattice, on such a square. Its gradients are within $C\eta_T$ of rotations and satisfy the same neighbor estimates. In particular there is a rotation $R_1$ with
$$
                       \int |DF-R_1|^2\le C E^2 .
$$
For detail, divide the square into rows and columns of width between one and two. Let $r_j,c_i$ sum the errors in fixed enlargements of each row and column. Their totals are $O(E)$. In tile $(i,j)$ compare the gradient to gradients in all other tiles by first walking along its row and then along the target column. The deviation from the mean is $O(r_j+E/r)$, and also $O(c_i+E/r)$ by traversing in the other order. Multiply and integrate. A nearby rotation for the mean exists within $O(E/r)$ by the integral bound and the pointwise distance to rotations.

After removing this rotation the metric identity gives $\int|\operatorname{sym}\nabla u|\le CE$ for the displacement. The three-anchor argument of [DiagonalChannels §3.1](DiagonalChannels.md) gives an infinitesimal rigid motion with $L^1$ error at most $CrE$. Its rotation coefficient is $O(E/r)$ by Poincaré and the preceding squared bound. Replacing it by a true rigid motion costs at most $O(r E^2)$ in $L^1$. Thus, in suitable rigid coordinates with displacement still denoted by $u$,
$$
       \sum |u|\le CrE,\qquad \sum |\Delta u|^2\le CE^2,\qquad
       \sum_e |e\cdot\Delta_e u|\le CE .                           \tag{10}
$$
Here sums run over lattice vertices or edges in a smaller buffered square and $e$ is a unit step. The integral estimates give the lattice ones by norm equivalence on elementary triangles. For the last estimate use the squared bound and the length errors in the edge identity
$$
            2e\cdot\Delta_e u=|e+\Delta_e u|^2-1-|\Delta_e u|^2 .
$$

Multiplying by a cutoff with differences $O(1/r)$ preserves the last bound. It follows on an inner square that $\sum |u|^2\le CE^2$. Indeed for a compactly supported field, each of its three scalar projections is bounded by the sum of the corresponding absolute projected differences on the line of that direction. At least two projections have magnitude at least $|u|/2$. Bound $|u|^2$ by four times the sum of the three products of pairs of line bounds, then sum over line intersections.

For two nested squares in this last region with boundary distance $l\ge20$, put $M$ equal to the supremum of $|u|$ on the larger one. We may use a new cutoff on any patch of diameter comparable to $l$ around a point in the smaller one. Its sum of absolute projected differences is at most $CE$ by (10) and the squared bound for $u$, since the cutoff term is at most $C l^{-1}\sum_{\rm patch}|u|$. The sum of squared **vector** differences on an inner patch is then at most $CEM$. For example interpolate the cutoff field on elementary triangles. Its symmetric gradient has $L^1$ norm at most $CE$ by the three projections, and supremum at most $CM$. For a compactly supported field the squared gradient integral is at most twice the squared symmetric gradient integral, by integrating the determinant or by Fourier transformation.

Let $a_0$ be the displacement magnitude at the chosen point. Some unit direction has projection at least $a_0/2$. Along its forward ray the projection decreases in total by at most $CEM$ inside the patch, since each negative step is bounded in magnitude by $|\Delta_e u|^2/2$. If $a_0$ is larger than a sufficiently large constant times $EM$, then for the first $c_1 l$ steps the projection stays above $a_0/3$. At each of these sites one of the two directions turned by $60^\circ$ has projection at least $a_0/6$, since their sum is the original direction. Along the new ray it stays at least $a_0/12$ for $c_1 l$ steps. Take $c_1$ small to stay in the patch. For a common turn on at least half the starting sites these rays are disjoint, giving $a_0\le CE/l$ by the sum of squares. Bounded $l$ can also be handled directly. We have proved
$$
                \sup_{\rm smaller}|u|\le CE/l+CEM .
$$
Apply the inequality successively with enlargements of widths $c_2r\,2^{-j}$ until the bounded scale. Take $CE<1/4$ in the coefficient of $M$, and use the crude $O(E)$ bound at the end. This gives (9).

## 5. Finding a boundary along which to attach the lattice

We now prove $L(Z)\le0$ under hypotheses 1–3. We give details because at a fixed straight cutoff even a few bad sites could prevent attachment, and cutting independent strips along their entire sides could cost more than (8).

Fix $\delta>0$ sufficiently small, to be sent to zero. We will attach at height $x=H(y)$ with $H$ bounded, $H\ge0$, and Lipschitz constant at most $\lambda=10^{-3}$. When $H$ is larger than a fixed $D_0$, we require the following on the disk of radius $.1H$ centered at $(H(y),y)$, enlarging by two units to count incident triangles:
$$
              \sum\eta_T\le\delta,\qquad
          \operatorname{dist}_{\pi/3}(\theta_T,0)<.04 .             \tag{11}
$$
We can obtain stationary joint laws with $H\to\infty$ in probability at $y=0$. Here stationarity concerns translations along $y$.

To prove this first condition on ergodic components for these translations. We use the usual ergodic decomposition for an invariant probability on a standard Borel space, applied to locally finite point measures. Equivalently one can condition on the invariant sigma-field. Integrability (1), the ray limits proved in §3 and the prohibition on finite changes hold almost surely in the components used. We work in one such component and may choose the fixed $D_0$ depending on it and on $\delta$. The loss and the moment functional are linear in the law, so the assertion follows after integrating the result for the components.

For each dyadic $r\ge D_0$ divide the $y$ axis into bins of length $r$, using an independent phase uniform modulo $r$ at each scale. Declare a bin bad if the strip
$$
       .6r<x<2.5r,\qquad \operatorname{dist}(y,\mathrm{bin})<r
$$
with fixed unit buffers has total triangle error greater than $\delta$, or some triangle there has angle distance from 0 at least $.04$. The probability for a bin is summable over these scales. In fact the expected sum of errors there is bounded by a constant times
$$
                    \left\langle\sum_{r/2<x_T<3r}x_T\eta_T\right\rangle .
$$
If the errors sum to at most $\delta$ and some angle fails, all angles in the rectangle away from the unit buffers differ from $\theta_0$ by at least $.01$ for $\delta$ small, by walking across adjacent triangles. Use the connected enlargement, counting all triangles that intersect it. On a typical horizontal ray the angle at $x=r$ differs from its limit by at most a constant times the total errors met from $r$ onwards. The expectation of this bound is $O(1/r)$ by (1). This proves summability, also for the probability that a given location belongs to a bad bin enlarged on both sides by $10r/\lambda$.

For clarity one may take the phases without any additional ergodicity condition. The union of these enlarged bad bins is contained in a union defined without phases. In this latter union allow **any** shifted bin with a bad test, and enlarge by the same amount. The coverage probability still obeys a tail bound tending to zero with $D_0$. For a bin whose enlargement contains zero, test the total errors and angles on the one larger rectangle over $|y|\le (20/\lambda)r$ instead. The argument above works with this fixed larger constant. Thus with $D_0$ large the complement of this phase-independent union has positive probability at zero. By ergodicity it has points unbounded in both directions almost surely. Use open enlargements. Every connected component is bounded, and the union is locally made from finitely many scales by summability on each bounded interval.

Start at a large dyadic height $R$. Mark the centers of bad bins at scales $r\ge R/2$. Repeatedly mark the center of any bad bin at scale $r$ within $4r/\lambda$ of a marked center. Take the union of the finite generations as the marked set $B$ and put
$$
                  H(y)=\min(R,\lambda\,\operatorname{dist}(y,B)),
$$
using $R$ if $B$ is empty. If $r\le H(y)<2r$ with $r\ge D_0$, its bin cannot be bad. It would have been marked either initially or by the distance rule and then $H(y)\le\lambda r$. Thus (11) holds. Every mark is connected to an initial mark inside the phase-independent union by the intervals just used. Any compact interval meets marks for only finitely many starting scales $R$, since the relevant components are bounded and the initial scales escape. To see this also when the compact interval crosses several components, enclose it by two points of the complement, one on each side. It follows that $H\to\infty$ locally almost surely with one choice of the phases throughout. All the constructions commute in law with translations along $y$.

## 6. Exact insertion along the graph

Increase $D_0$ as necessary. The following construction uses constants independent of the choice of $\delta$ once it is small. Near each $(H(y),y)$ with $H(y)>D_0$, (9) gives a direct isometry $A_y$ taking the old sites to within $C\delta/H(y)$ of the standard triangular lattice $\Lambda$ of horizontal unit period. This holds on a disk of radius $c_3 H(y)$ for a fixed $c_3>0$. Its rotation angle is taken in $(-.06,.06)$ by (11), so its only ambiguity in labeling is a translation by $\Lambda$. Indeed at the scale of individual triangles the choice of rotation class and vertex label fixes the adjacent labels. On two such disks about $y,y'$ with $|y-y'|\le c_4 H(y)$, $c_4$ sufficiently small, the labels agree up to one translation on an overlap of radius at least $c_3 H(y)/2$ about the first center, decreasing $c_3$ if needed. For instance compare neighboring vectors in the two labelings. They must agree since they are unit lattice vectors differing by less than $1/2$, and the overlapping interior triangulation is connected. Thus the two rotations differ by $O(\delta/H(y)^2)$, by comparison on three well-separated sites. The two affine maps after alignment differ by $O(\delta/H(y))$ out to distance $3H(y)$.

The choices can be made measurably and covariantly under translations along $y$. For instance on a slightly smaller disk take all old sites there with their developed lattice labels and make the least squares fit by a direct isometry. A starting label can be chosen by lexicographic order and the orientation by the above interval. The fit is unique modulo lattice translations, since the covariance between the two centered clouds has nonzero rotation correlation by the original fit and the sites fill a disk up to bounded mesh. Its difference from that fit satisfies the same bounds by the mean square comparison on this disk.

For $H(y)>2D_0$, average $A_v(x,y)$ in $v$ using a smooth nonnegative kernel of integral one supported on $|v-y|<c_4 H(y)/4$, obtained by dilation of a fixed kernel. Use translation lifts agreeing on the common labels. This defines $P$ modulo $\Lambda$ for $-5<x<H(y)+5$. Locally one can use fixed coherent lifts for all maps involved, by agreement on the common disk, and the result modulo $\Lambda$ is independent of the lifts. Write $h'=H(y)$ and $R_y$ for the rotation of $A_y$. Then
$$
          |P-A_y|\le C\delta/h',\qquad
               |DP-R_y|\le C\delta/(h')^2                        \tag{12}
$$
in the aligned lifts, the derivative bound holding almost everywhere. Indeed the kernel derivatives have $L^1$ norm $O(1/h')$ and zero integral. On a neighborhood of radius three we can use the same $R_y$ throughout by the preceding comparisons. In particular the map is locally bi-Lipschitz there. Near the graph each old site has a unique nearby lattice label for $P$, with error at most $C\delta/h'$, and in such neighborhoods the labels fill the lattice, with fixed buffers as in (9).

Use the modified coordinate
$$
     Q(x,y)=P(x,y)+B\delta\frac{2H(y)-x}{H(y)^2}(1,0)
                                                         \pmod{\Lambda}. \tag{13}
$$
Here $B$ is a sufficiently large fixed constant. We place new sites where $Q=0$ in this quotient. We spell out the selection.

* On $H>3D_0$ keep the old sites with $x\ge H(y)$, deleting the others. On $H\le3D_0$ keep all old sites.
* In the open components $H>3D_0$ leave a tangential buffer of length two at each end with no new sites. Otherwise insert the roots with $0\le x<H(y)+1$. Within two units of the graph, do not insert a root if the same local label is already kept. Here one can compare with old points within three units, using a common lift of the maps in (12).

We justify the packing tests and the coverage near the graph. For the moment work away from the end buffers. Each root within two of the graph has a matching old site at distance $O(B\delta/h')$, and conversely, if the corresponding old site is within two of the graph its root exists on the extended domain. This follows from (12)–(13) and the full labels in (9). Explicitly, both maps on a unit ball differ from a fixed isometry by a small amount with derivative error less than $1/10$. Invert the map near its central value by the contraction mapping theorem. For the old sites use the same argument for the development on the triangulated patch, or the matching in (9). An old site that is deleted and close to the graph has its replacement on the allowed side $x<H(y)+1$. A root with $x\ge H(y)+1$ close to the graph already has its old site on the retained side. This proves there is exactly one choice per label in the joining strip, subject only to the lower cutoff at zero and the stated buffers.

For two new sites within distance $1.2$, the difference of their labels must be a unit lattice vector. Indeed on this ball $Q$ has derivative close to the same rotation, so the difference cannot be zero or have length at least $\sqrt3$. Orient the step toward increasing $x$. Its unit direction has first component at least $.4$ by the rotation bound. On this segment the scalar added in (13) has $x$ derivative $-B\delta/H^2$ and $y$ derivative bounded in absolute value by $4\lambda B\delta/H^2$. Thus the label difference is the rotated physical vector minus a positive horizontal quantity at least $.3B\delta/(h')^2$, up to $O(\delta/(h')^2)$ by (12). Since the horizontal component of the rotated vector is at least $.35$ times its length, this strictly shortens it for the chosen $B$. Hence the physical distance is greater than one.

For a new site and a retained old site within $1.2$, both are near the graph and have distinct labels. The same length alternatives apply by comparison with the isometry. For the vector from new to old the label difference is the rotated physical vector minus a horizontal quantity at least $.8B\delta/h'$, up to $O(\delta/h')$. A negative first component of the physical vector is impossible. It would be at most $-.4$ times its length, whereas the old point has $x\ge H(y)$ and the new point has $x\le H(y)+O(B\delta/h')$ by its deleted partner or by being below the joining strip. Use the small Lipschitz constant of $H$ and the lower bound on distance from distinct labels. Thus again the physical length is strictly larger than one. The end buffers prevent interactions with retained points below the graph in inactive regions. Removing new points in the buffers cannot invalidate the strict tests. All other pairs involving a new site are separated by more than one. Denote this stationary packing by $Z_R'$.

## 7. The loss of the replacement

Hypothesis 1 implies $L(Z)\le L(Z_R')$ for each fixed $R$. Indeed truncate the changes to a long interval in $y$, omitting new points within two of its ends. This is a finite strict replacement. The end cost is $O((R+1)^2)$ since all changes are at heights at most $R+1$. Take expectations and divide by the length, then take the length to infinity. The difference of the two losses is exactly the corresponding difference of rewards times $\alpha$ with the opposite sign, since the two configurations coincide above $R+1$.

We verify
$$
                       \limsup_{R\to\infty} L(Z_R')\le C\delta .   \tag{14}
$$
Use (4) for the new packing. At heights $x>10$ the old terms in $G$ in unchanged neighborhoods still present above the graph have expectation tending to zero. This is dominated convergence for the absolutely integrable old contributions, since $H$ tends to infinity locally. Where $H\le 4D_0$ use a crude bounded cost for all changes with their fixed buffers, with bound depending on $D_0$. This covers all end effects and their expectation tends to zero for fixed $D_0$.

Where $H>4D_0$ and $10<x<H(y)-4$, the sites are locally a complete triangular lattice with error $O(B\delta/H(y)^2)$ on unit patches by (12)–(13). In the strip $|x-H(y)|\le4$ the error is $O(B\delta/H(y))$, by the complete old labeling and the single choices in §6. Here local completeness on a fixed ball means that, allowing an extra buffer of two, all neighboring sites are present and are within that error of one rigid image of the lattice. In the lower part it follows by the same local inversion of $Q$ on balls, and in the joining strip by the overlap comparison. Consequently the absolute cell terms and uncovered area charged to each unit square are bounded by a constant times $1+x$ times the respective error. Indeed the near-regular hexagons have area and moment errors bounded linearly by it and the enlarged disks as in §2 give the area estimate. Summing through the $O(H(y))$ bulk rows and the bounded number of joining rows gives $O(B\delta)$ per unit length. Fixed changes of buffer are immaterial since $H$ is Lipschitz.

Near $x=0$ every subsequential local limit is a triangular lattice with orientation $\theta_0$ cut at zero. To see the angle assertion at the variable height, use the almost sure horizontal ray limit along $y=0$ and $H(0)\to\infty$. The gradients of the developed patch used to fit $A_0$ need not agree with each individual triangle to vanishing error just by (11). Instead use that on the row of fixed width about $y=0$, from $x=H(0)$ onwards, the sum of the triangle errors tends almost surely to zero by (1) and stationarity. In particular the triangle there has limiting orientation $\theta_0$, and the fit agrees with its unit edges to $O(\delta/H(0))$ by (9). Equation (12) carries that rotation to the sites at bounded $x$. Extend the root construction locally over $x=0$ before discarding the negative sites, taking a larger fixed buffer in (13) if desired. The phase law of the limiting full lattice is invariant under all translations in $y$. It is uniform because there is no nonzero lattice vector in this direction. For instance its nonconstant Fourier coefficients vanish since the corresponding dual vectors have nonzero $y$ component. There is almost surely no site on the cutting line. Uniform separation gives local compactness and bounded counts, so these arguments identify every subsequential limit.

The contribution to $G$ at bounded heights thus converges to that for the uniform-phase cut lattice. This can also be seen directly by continuity of the truncated cells on bounded sets, using smooth cutoffs in $x$ and stationarity for unit lengths in $y$. For that lattice all terms beyond $x=10$ vanish and $G=5/144$ by (4). Combining the estimates proves (14) with an absolute constant, absorbing the fixed $B$. First take $R\to\infty$ for each $\delta$, then $\delta\downarrow0$. We get $L(Z)\le0$, in contradiction to (8). This proves the theorem. $\square$

The argument allows arbitrary rearrangements at the free boundary in the original state. It uses a first moment of defects on the occupied side. Discarding the entire layer before testing a force limit would lose the possible tangential part of that limit.
