# Two vacancies in a crystal under a nonzero force

This note gives a local restriction on **global** maximizers of the distance sum. It also applies to maximizers on the right trace. The restriction is sensitive to which direction increases the score. It uses an explicit construction in a triangular lattice of unit step, denoted by $\Lambda$.

* A prescribed pair of adjacent vacant labels can make all the other labels of a triangle of side $L=2^j$ strictly separated, even from the unchanged exterior. The guaranteed extra distance is $2^{-30L}$.
* Inside a region of very accurate lattice matching with nonzero force, two arbitrary vacant labels must be far apart. At accuracy $m^{-c}$ and $n\asymp m^2$, a patch of radius of order $\log m$ is sufficient for the argument.
* More generally a finite alteration of the lattice with a net deficit of at least two cannot be the entire local limit of maximizers at such a point. The alteration may contain off-lattice sites. A first moment estimate for cells gives a version in which the diameter of the altered region grows.

The statements below specify the needed buffer. In particular the third conclusion does not classify one-vacancy packings or assume strong solidity of the hexagonal packing. For that problem compare [Goel, Part II](https://hexagonmath.org/pdf/2611.01143v1), including a near-lattice theorem for one vacancy, and the independent restrictions in [VacancyDegrees](../square/VacancyDegrees.md) for square-summable displacements.

## 1. A strictly movable triangular patch

Let $T_0$ be a closed unit elementary triangle with two vertices $A,B$ distinguished. For $j\ge0$ let $T_{j+1}$ be the union of $T_j$ and its reflections in its three side lines. This is the equilateral triangle of twice the side, with the same centroid and opposite orientation. Its lattice edges have the original directions.

**Lemma 1.** For $T=T_j$ of side $L=2^j$, delete $A,B$ and change the positions of the other lattice vertices in $T$, keeping all vertices outside $T$ fixed. The sum of the lengths of the changes can be made less than $1/10$, with every distance involving a changed point at least
$$
                         1+\delta_j,\qquad \delta_j\ge 2^{-30L}.       \tag{1}
$$
In fact the same changes work if further labels in $T$ are deleted, using only the remaining changed points. The unchanged exterior need only be present within a distance of two from $T$.

*Proof.* For $T_0$ move the third vertex by $1/20$ normally towards $AB$. Two horizontal contacts, taking $AB$ horizontal, gain squared length $1/400$, and both other surviving unit contacts have positive linear gain. Take $\delta_0=2^{-12}$. Subsequent steps use
$$
                    \delta_{j+1}=\frac{\delta_j^2}{2^{16} L^2}
                      \qquad(L=2^j).
$$
On a new reflected triangle excluding its base, measure height $i=1,\ldots,L$ in row steps from its base and signed horizontal coordinate $x$ along the base relative to the midpoint in physical length units. Translate the point normally **towards** the base by
$$
                  h(i,x)=\delta_j\left(\frac18-\frac{i}{16L}
                                             +\frac{x}{128L}\right).
$$
Here $|x|\le L/2$, so $\delta_j/20<h<\delta_j/4$. A pair on one row at distance one gains squared length $\delta_j^2/(128L)^2$. An ascending diagonal within the new triangle gains normal component at least $\delta_j/(20L)$, since $|\Delta x|=1/2$. Each lower diagonal neighbor of a new vertex belongs to its triangle, possibly on the old base. A unit neighbor outside the enlarged triangle is therefore on the same row or a higher one, and the separation increases by the stated amount or more. Different open wings have no unit edges between them. Indeed their positive-height vertices lie in different outer triangles of the subdivision, and a unit edge of the elementary triangulation cannot cross a subdivision line to the other wing. A former unit edge to a changed old site retains a gain at least $3\delta_j/4$, by the old bound and the size of the new move. An edge to a missing site imposes no condition. These estimates give the new distance bound, using $\sqrt{1+x}\ge1+x/3$ for $0\le x\le1$.

The initial move costs $1/20$. At step $j+1$ there are at most $3L^2$ new sites each moved by at most $\delta_j/4$, giving total over all steps less than $1/10$ including the initial move, by the recurrence. Thus every originally nonunit pair has distance at least $\sqrt3-1/10$ throughout. Finally
$$
       \frac{-\log_2\delta_j}{2^j}
       =12+\sum_{l=0}^{j-1}\frac{16+2l}{2^{l+1}}\le30 .
$$
This proves (1). $\square$

The use of growing triangles is important for the dependence on $L$. One can also vacate an edge of a neighboring elementary triangle by a single small displacement into the old edge. Successive squaring of the clearance for each individual site would give a much smaller bound.

## 2. First moments of deficient patches

For any unit-separated set in the plane intersect each Voronoi cell at $p$ with the disk of radius $1/\sqrt3$ about $p$, calling the result $C_p$. Let $\alpha=\sqrt3/2$.

**Lemma 2.** There is an absolute $c_0$ such that
$$
        |C_p|\ge\alpha,\qquad
        \left|\int_{C_p}(z-p)\,dz\right|
                                 \le c_0 (|C_p|-\alpha).          \tag{2}
$$

*Proof.* Take $p=0$ and $s=1/\sqrt3$. The removed caps are disjoint in their interiors. Indeed three points of mutual distances at least one cannot lie in a disk of radius less than $s$, by summing squared distances from their centroid. A cap overlap in the open disk would give such a disk centered at a point of the overlap. For a neighbor at distance $d<2s$ write $\theta=\arccos(d/(2s))\le\theta_0=\pi/6$ and let $e$ point towards it. The cap has angle $2\theta$, area $A(\theta)=s^2(\theta-\sin\theta\cos\theta)$, and first moment $(2s^3/3)\sin^3\theta\,e$ by slicing. Assign the whole circle constant area cost per angle $a_0=A(\theta_0)/(2\theta_0)$. The area excess over the regular hexagon is
$$
   a_0\,|\text{uncovered angles}|+
               \sum_{\rm caps}\big(2a_0\theta-A(\theta)\big).
$$
The summands are nonnegative and bounded below by a positive multiple of $\theta(\theta_0-\theta)$. This follows from strict increase of $A(\theta)/\theta$ with positive derivative at $\theta_0$, by differentiation and its zero limit at zero.

For the moment assign constant vector density $(s^3/12)e(\phi)$ on the circle, with $e(\phi)$ the radial unit vector. Its full integral is zero. Its integral on the cap arc is $(s^3/6)\sin\theta\,e$, equal to the cap moment at $\theta_0$. The difference has magnitude at most $C\theta(\theta_0-\theta)$ by the sine formula. On the uncovered angles the density is bounded. This proves (2). $\square$

Here is the patch consequence with no assumption on the positions inside. Center coordinates at zero and put $D=\Lambda\cap\overline B(0,r)$, $r\ge1$. Take a finite set $A_0\subset\overline B(0,r+1)$ and suppose $A_0\cup(\Lambda\setminus D)$ has separation at least $1-\eta$ as a labelled set with no coincident sites, $0\le\eta\le1/10$. Let $d=|D|-|A_0|$, where bars on finite sets denote cardinality. Then
$$
       d\ge-C\eta(r+1)^2,\qquad
       \left|\sum_{p\in A_0}p-\sum_{p\in D}p\right|
                   \le C(r+1)\big(d+C\eta(r+1)^2\big).             \tag{3}
$$

For the proof take the union $\Omega$ of the closed regular lattice Voronoi hexagons centered at $D'=\Lambda\cap\overline B(0,r+6)$. Use the truncated cells of the modified set, with truncation radius $(1-\eta)/\sqrt3$, for $A_0$ and $D'\setminus D$. They are contained in $\Omega$. For centers at distance at most $r+4$ this follows by distance to the boundary. Farther out all six regular neighbors remain, so the cells are inside the ordinary hexagon. These cells have disjoint interiors. The sum of the area gaps of the cells above $\alpha(1-\eta)^2$, plus the uncovered area, is exactly
$$
              \alpha\big(|D'|-(1-\eta)^2(|D'|-d)\big)
                             =\alpha d+O(\eta(r+1)^2),
$$
using elementary disk counting for both sets. This proves the first bound. Compare first moments of $\Omega$ using the regular hexagons and the truncated cells. The centered moment errors are bounded by the same sum of area gaps up to an absolute factor by (2) and scaling. Each uncentered area error costs $O(r+1)$ times its area. Changing the common cell area back to $\alpha$ costs $O(\eta(r+1)^3)$ in total moment. Cancel the labels of $D'\setminus D$ to get (3).


## 3. A local test at an actual global optimum

Measure distance in a square of side $\ell$ where the required separation is one. Let $Y$ be a maximizer, either on the closed constraints or on the closure of the strictly separated sets of the same population. The latter is used only when nonempty. Take the origin at a point of the square and define
$$
        b=\frac1n\sum_{p\in Y,\ p\ne0}\frac{-p}{|p|}.
$$
The distance sum is multiplied by $\ell$ in these coordinates, with no change to optimality.

**Theorem 3.** There are absolute constants $C_1,C_2,C_3$ for the following test. Write $R=r+1$, $r\ge1$, and use a triangular lattice of any position and orientation. Assume
$$
 \overline B(0,C_1 R)\subset\operatorname{int}(\text{square}),
 \qquad |b|\sqrt n>C_2 R^3,\qquad
                    0\le\eta\le 2^{-C_3 R}.                     \tag{4}
$$
Use $D$ and $A_0$ as in (3), with $A_0\subset Y$. For each label $p\in\Lambda\setminus D$ within distance $C_1 R$ of zero suppose there is a distinct site of $Y\setminus A_0$ within $\eta$ of $p$. Assume all sites of $Y\setminus A_0$ in the disk of radius $C_1R-2$ are accounted for by these labels. Then
$$
                            0\le |D|-|A_0|\le1 .                  \tag{5}
$$
This permits arbitrary rearrangements inside the core $A_0$.

*Proof.* First, replacing the exterior labeled sites by the exact lattice for the purpose of (3) costs at most $\eta$ in separation from $A_0$. All other pairs used there already have separation at least one. Thus $d=|D|-|A_0|$ is nonnegative by integrality for $C_3$ sufficiently large. If $d\ge2$, (3) bounds the absolute moment discrepancy by $C_4 dR$ for an absolute $C_4$. Set $w=b/|b|$ and choose a large constant $K>10(C_4+5)$.

Choose an elementary triangle $T_0$ containing $-KRw$. In Lemma 1 enlarge it to the first dyadic side $L\ge10KR$. Its centroid is within one of $-KRw$, its inradius is $L/(2\sqrt3)$, and $L<20KR$. Thus $T=T_j$ contains $D$ and $A_0$, and has a fixed large buffer to spare. Choose $C_1=50K$ and $C_3$ large enough that $2^{-C_3 R}<2^{-30L}/2$ and that the moment errors below are small. Take the two distinguished missing labels of $T_0$, and another $d-2$ labels within $2R$ of $-KRw$ in $T$. There are enough labels there by translating $D$ by a lattice vector approximating $-KRw$ to within one. Each chosen missing label $p$ has
$$
                             w\cdot p\le -(K-2)R.
$$

Replace $A_0$ and the sites labelled by $(\Lambda\cap T)\setminus D$ by the arrangement of Lemma 1 omitting exactly these $d$ labels. Counts agree. The new sites have **strict** clearance from one another and all retained sites. Indeed the latter are within $\eta$ of exterior labels wherever a constraint could matter. The sites stay inside the square. The new configuration is admissible also for the trace version. In that case retain the unmodified sites from approximating strict configurations and use the same new positions, taking the limit.

The old sum of positions in the patch differs from the sum over $\Lambda\cap T$ by at most $C_4dR+O(\eta L^2)$, by (3) and the position error on the remaining labels. The new one differs from the sum over the retained labels by less than $1/10$. Therefore the change in the vector sum, projected on $w$, exceeds $dR$. Here all constants can be chosen in the order $C_4,K,C_1,C_3$, then $C_2$.

It remains to bound the error in the linear score calculation. Both lists have $M=O_K(R^2)$ sites with norms $O_K(R)$. Against the unchanged sites replace distance from $x$ to $p$ by
$|p|+x\cdot(-p/|p|)$
when $p\ne0$. For $|p|>2|x|$ the error is $O(|x|^2/|p|)$ by the Hessian bound. The sum of reciprocals over sites with $|p|\ge1$ is $O(\sqrt n)$ by unit separation, since the $j$th distance is at least $c\sqrt j$ for all sufficiently large $j$. For sites within $O_K(R)$ use the direct Lipschitz error $O_K(R)$, including a possible site at zero. Restoring the omitted $M$ vectors in $n b$ and counting all internal interactions cost $O_K(M^2 R)$. In total the score change in the large square is at least
$$
                       n |b|dR-C_K(\sqrt n\,R^4+R^5).
$$
This is positive by (4) for $C_2$ large enough, since $|b|\le1$. This contradicts optimality and proves (5). $\square$

The hypothesis involving $b$ is directly observable. For instance, along a sequence with the empirical measures in the unit square converging weakly to a bounded density $\rho$ and origins tending to an interior point $x$, these vectors converge to $\nabla V_\rho(x)$ where $V_\rho(x)=\int |x-y|\rho(y)\,dy$. Truncate near $x$, use weak convergence on the continuous part, and then shrink the truncation disk. Its limiting mass is zero. For the densities of [WeightedSurface](WeightedSurface.md) on compact subsets away from the center the limiting gradient is nonzero.

### Corollaries

1. Suppose the pointed local limit in large-square units is a unit triangular lattice with a finite alteration, the wall distances tend to infinity, and $\liminf |b|>0$. Then its net deficit is zero or one. Indeed enclose the alteration in a fixed disk with no boundary labels, and apply Theorem 3 on its fixed enlargement, matching all nearby labels by local convergence. The radius for the outer matching can be chosen away from labels, or matching can be taken on a slightly larger disk. The zero case gives the original lattice by the area argument in [BoundaryReduction](../square/BoundaryReduction.md). This statement does not cover tails of displacements converging slowly to zero at infinity.
2. Suppose a disk of radius $C_1R$ is matched to the lattice with error at most $\eta$ as in (4), with arbitrary vacant labels. This means an injective partial assignment with all actual sites out to radius $C_1R-2$ accounted for. Assume there are at least two occupied labels in $B(-8Rw,3R)$, $w=b/|b|$. Then at most one label in $D$ can be missing, **even if there are more vacancies in the annulus**. Indeed start with two missing labels in $D$ and choose the distinguished triangle containing $-8Rw$. Choose two occupied labels in $B(-8Rw,3R)$ including every occupied one of its distinguished pair. Restore the two missing labels in $D$ and omit these two chosen labels instead. All other vacancies can remain vacant. The new omitted set contains the distinguished pair as required by Lemma 1. Use the same size of enlarged triangle as in the proof. Direct comparison of the sums of the labels and the two displacement errors now gives projected gain at least $10R-2r-1/10-O(\eta L^2)>R$. The score estimate above again contradicts optimality.

   A sufficient condition for the two occupied labels is that the empirical potential $n^{-1}\sum_{p\in Y}|x-p|$ everywhere in $B(-8Rw,2R)$ exceeds its value at one existing site by more than the diameter of the square divided by $n$. Indeed otherwise empty space there could be used for that site. More explicitly, if fewer than two of the labels in the larger disk were occupied, at most one site could be within distance one of points of the smaller disk, since $R\ge2$. There is a strictly free position in it. The score gain from the single replacement is exactly $n$ times the potential difference minus the length of the move. This also works on the trace. In particular the required supply of occupied labels holds in a region with a fixed potential surplus in the unit square and $n\asymp\ell^2$. It must be considered when a patch approaches the free boundary of the central hole.

3. At accuracy $\eta\le m^{-c}$ with $c>0$ and $n\asymp m^2$, if $|b|$ is bounded below, the tests apply at every scale $2\le R\le c'\log m$ with $c'>0$ sufficiently small in terms of $c$. Thus vacancies in such a matched region with a potential surplus have mutual distances $\gg_c\log m$ away from its edges. The assertion concerns actual occupied positions, not sites added for a Delaunay completion.

## 4. What the test does not imply

Arbitrary defects have not been reduced to the matched case. A single vacancy can lie in a region where strict insertion is obstructed, and two distant vacancies may require accuracy better than the available boundary estimates. In particular [TurningPaths](TurningPaths.md) bounds the **sum of the radii** of disks excluded from the good lattice, not the errors throughout a prescribed logarithmic annulus about every vacancy. No claim of a true jump is made by counting these defects.

[ExponentialTails](ExponentialTails.md) proves exponential decay for square-summable lattice displacements outside a finite defect. Its doubling proof and the finite construction of §1 give matching orders in the exponent, without matching constants.

The independent integer check [vacancies.py](../../scripts/weighted_flux/vacancies.py) tests the reflected triangles and the separation margins for a sequence of finite side lengths. The uniform statements in §§1–3 use the analytic arguments above.
