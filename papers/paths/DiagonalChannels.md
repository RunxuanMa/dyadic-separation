# A rational slope selected by the central hole

Here we treat near coincidences on the other side of the integer rows in [OuterResonance](OuterResonance.md). For even integers $M,k$ put
$$
 s=\sqrt3,\qquad \alpha=s/2,\qquad
 m=M/2,\qquad g=\alpha k-m,\qquad 0<g\le C_0/m .
$$
We would like to fit a lattice rectangle of width $m$ and height $m+g$ into a square of side slightly larger than $m$. The original array has sites $(i/2,\alpha j)$ of one parity $i+j\bmod2$, with $0\le i\le M$ and $0\le j\le k$. It has more than $n$ sites in our application. A hole in its center changes the first order tradeoff between width and height.

Set $z_0=1/s$. Fix large coprime positive integers $p,q$ with
$$
              3p^2-q^2=2,\qquad \Delta_0=p-q z_0 .
$$
For instance take $q+sp=(1+s)(2+s)^l$ with $l$ sufficiently large. The parameters $p,q$ stay fixed as $m\to\infty$. Write
$$
 z=k/M,\qquad \Delta=p-qz,\qquad
 L_0=m+\frac{s q}{p+s q}\,g.                                      \tag{1}
$$
We take $a_m=\alpha n/m^2$ in a closed interval $I_q$ of positive length inside the density range of [WeightedSurface](WeightedSurface.md), bounded away from one. The interval is chosen so the hole $K_a=Q\setminus H_a$ for the continuous optimizer satisfies
$$
       \overline B(0,.53\Delta_0)\ \subset K_a\ \subset
                          B(0,.58\Delta_0)                        \tag{2}
$$
for all $a$ in a neighborhood of $I_q$. Indeed as $a\uparrow1$ the Hessian of $V_a$ converges uniformly to the Hessian of $V_1$ by truncating the inverse-distance bound and using $\|\rho_a-1\|_1\to0$. The limiting Hessian at zero is a positive scalar matrix. The radial bounds and Taylor expansion show that all radii of the hole are $(1+o(1))\sqrt{(1-a)/\pi}$. We may take, for example, the interval defined by $.55\le\sqrt{(1-a)/\pi}/\Delta_0\le .56$.

Use the comparison $\mathcal B_n(\ell)$ and loss variable $d(X,\ell)$ from OuterResonance. Sites for the score are always scaled back to the unit square.

**Theorem.** The following statements hold for the same $n,M,k$ as above.

1. Let $u>0$ be the small solution of
$$
 v=\alpha-\sqrt{1-(1/2+u)^2},\qquad 2qu+2pv=g,
 \qquad L_*=m+2qu=\alpha k-2pv .                                  \tag{3}
$$
There is an explicit feasible set for side $L_*$ with score $\mathcal B_n(L_*)+O( n)$, and
$$
                 L_0-L_*=\frac{8pq}{3(p+s q)}u^2+O(u^3).
                                                                    \tag{4}
$$
2. For **every** sequence of sets of separation at least $1/\ell$ with $|\ell-m|=O(1/m)$ and $d(X,\ell)=O(1)$,
$$
                         \ell\ge L_0-O(m^{-2}).                   \tag{5}
$$
The constants can depend on $q,C_0$ and the fixed bounds in the hypotheses. No lattice matching is assumed.
3. For each fixed $r$ and every sufficiently large $n$ there are $r$ distinct choices of $m$ as above with a common bound $C_0=C_0(q,r)$. Given any fixed $A>0$, with a sufficiently large $C=C(q,r,A)$, each interval
$$
                [1/L_*,\ 1/(L_0-C/m^2)]
$$
is interior to the feasible range, has width $O(m^{-4})$, and has a loss at least $An$. The intervals are disjoint.

Thus the leading critical width for bounded normalized loss is given by the rational number $p/q$, through (1). In the displacement construction $p$ horizontal periods nearly agree with $q$ diagonal traversals. In the converse it is essential to choose a **pair** of paths that can use a common horizontal bridge away from the walls. We do not infer a discontinuity from (5).

## 1. A family of gaps in the diagonal orbit

In normalized coordinates $x=i/M,y=j/k$ the up-right diagonal has slope $dx/dy=z$. Centers of the reflected holes are $(1/2,1/2)+\mathbb Z^2$. The projected half-width of a hole on the coordinate $x-zy$ is at most $.58\Delta_0\sqrt{1+z^2}<.68\Delta_0$ for large $m$. We have
$$
                       q\Delta_0=\frac{2q}{3(p+q/s)}<.58 .
$$
For $0<j<q$, the fraction $jp/q$ is at least $1/q$ away from each neighboring integer. Thus at $z_0$ the ceiling of $jz_0$ agrees with that of $jp/q$, and
$\lceil jz_0\rceil-jz_0\ge 1/q>1.72\Delta_0$.

It follows that the segment starting at
$$
                 (x_0,0),\qquad x_0=1/2-z_0/2+.8\Delta_0,
$$
and proceeding along $(z_0,1)$ for $q$ vertical periods avoids all the disks of radius $.58\Delta_0$ by a fixed margin. In fact at the $q$ successive half levels the offsets from the center modulo one are $.8\Delta_0+jz_0$, $0\le j<q$. The same is true of the descending segment along $(z_0,-1)$. The horizontal bridge at either end has length $\Delta_0$ and joins the endpoint to the starting abscissa plus $p$. It stays away from vertical mirror lines. All these statements hold in an open neighborhood of the starting point and for $z$ near $z_0$ (use length $p-qz$ for the bridge). We may take a smaller nonempty open set with both bridges also away from horizontal mirrors, and the diagonals avoiding mirror corners. Only finitely many line conditions have to be avoided. In coordinates with physical period one the reference grid differs by $O(m^{-2})$ from these coordinates, which is harmless for the fixed margins.

## 2. An exact displacement with two families of steps

Use $x,y$ as above on the lifted rectangular grid. For $1/2\le y<3/2$ put
$$
 N(x,y)=\sum_{b=0}^{q-1}
        \left\lfloor x-\tfrac12-\tfrac{\Delta}2-z(y-\tfrac12+b)\right\rfloor ,
 \qquad N(x,y+1)=N(x,y)-p .
$$
Then $N(x+1,y)=N(x,y)+q$. The jump from just below $y=1/2$ to the new formula is, away from the steps,
$$
    \lfloor x-\tfrac12-\Delta/2\rfloor-
    \lfloor x-\tfrac12+\Delta/2\rfloor .
$$
It is supported on the interval of length $\Delta$ centered at $1/2$ modulo one. In fact the two **formulas**, continued into a neighborhood of this horizontal line, agree off this interval translated by $z(y-1/2)$. All changes of formula that could affect a nearest-neighbor comparison there are strictly inside the hole with a fixed margin by (2). The same applies to its translates and reflections.

Put $b_0=pM-qk$, an even integer, and use the parity $i+j$ opposite to that of $(M-k+b_0)/2$. The floor arguments never equal integers on this parity class, including under reflection, since $M,k$ are even. On the exterior of the deleted intervals the reversal of the $q$ terms gives
$$
 N(-x,-y)+N(x,y)=2p-2q-pq,\qquad
 D(x,y)=N(x,y)-(p-q-pq/2).
$$
Thus $D$ is odd under central inversion there. To check the constant, for $1/2<y<3/2$ pair term $b$ with $q-1-b$ at $(1-x,2-y)$. The two arguments sum to $-p$. Apply the two period rules and extend across the horizontal lines where the formulas agree.

Take $D_+=D(x,y),D_-=D(x,-y)$ and form the physical sites
$$
          (i/2+u(D_++D_-),\ \alpha j+v(D_+-D_-)).                 \tag{6}
$$
Use only sites outside the closed disk of radius $.52\Delta_0$ about the center in the normalized square. At $i=0$ and $i=M$ the first coordinate is respectively zero and $m+2qu$. At $j=0$ and $j=k$ the second is respectively zero and $\alpha k-2pv$. Other coordinates stay within the walls since $D_\pm$ are bounded on the square and $u,v=O(1/m)$.

On an up-right step $(i,j)\mapsto(i+1,j+1)$, $D_+$ stays constant and $D_-$ increases by zero or one. The phases of the $q$ terms are uniformly separated since $z\to z_0$ and $q$ is fixed. Thus the new vector is $(1/2,\alpha)$ or $(1/2+u,\alpha-v)$, both of length one. The down-right step interchanges the roles of the two functions. On a horizontal step $(2,0)$ neither function decreases. The formula changes discussed above do not affect any of these comparisons. All remaining pairs have a fixed margin. Equation (3) has a unique small positive solution by strict increase near zero. Expanding $v=u/s+4u^2/(3s)+O(u^3)$ gives (4).

To select $n$ sites use the $n$ highest potentials $V_{\alpha n/L_*^2}$ on the undeformed rectangular reference sites in $Q$, then apply (6) and rescale. None of the selected sites are inside the excluded disk by the strict margin in (2) and the $O(m)$ boundary count. We spell out the score estimate. The mesh spacings differ from $1/L_*,\alpha/L_*$ by $O(m^{-3})$ in the unit square. There are $O(m^2)$ sites and the count in any convex sublevel set differs from $L_*^2/\alpha$ times area by $O(m)$, using centered cells of area $\alpha/L_*^2+O(m^{-4})$. The two trapezoidal sums of [OuterResonance §4](OuterResonance.md) have the same endpoint corrections, with an $O(1)$ change in the area term from the mesh sizes. The $O(m)$ site adjustments from $H_a$ take place at levels within $O(1/m)$ of $\tau_a$. Spreading the selected empirical measure over those cells gives density discrepancy $O(1/m)$ in integral norm, including the $O(m^{-2})$ normalization error on the cells. Thus the same potential estimate there gives a quadratic energy error $O(m^{-2})$. This proves the claimed score to $O(n)$ on the reference set. Each move in (6) including the change of scaling is $O(m^{-2})$ in the unit square and the total change in score is $O(n)$. This proves the first part.

## 3. Developing coordinates near a finite system of paths

We give details because the square has a macroscopic hole. We cannot infer a global lattice bijection from the unweighted near-saturation theorem.

Suppose we have a sequence as in part 2. Apply [OuterResonance §1](OuterResonance.md), rescale to separation one and choose the axis order given there. As before the generic wall perturbation of size $O(\ell^{-4})$ is absorbed. Complete up to saturation, project shallow sites to the walls and reflect as in [SurfaceMatching §1](../square/SurfaceMatching.md). On any fixed number of square periods with a fixed positive normalized clearance from the disks in §1, the resulting triangulation has
$$
                  \sum_T b(T)=O(1),\qquad
       b(T)=\max_{e\subset T}\big||e|-1\big|.                      \tag{7}
$$
This follows from (5) of OuterResonance since $f_a$ is bounded below there. Use the local fan construction away from exceptional neighborhoods, and the uniform diameter, lower area and bounded population of the remaining neighborhoods from SurfaceMatching. Count also each exception, each mirror corner, and the local wall errors in the measure on the left of (7). This still gives bounded total mass. The reflection can be made using a periodic Delaunay triangulation. Away from exceptions all triangles are forced by the strict empty-circle check and are reflection invariant.

Pass to a subsequence with the error measures converging weakly in coordinates divided by $\ell$, on compact subsets of the exterior in question. We may work in fixed slightly enlarged compact regions because all the paths of §1 have positive clearance. Choose a starting point in the open set of §1 so that every segment of both paths and the bridge, including their repetitions and reflected copies needed in two traversals, has zero limiting error mass. For each direction at most countably many parallel lines have positive mass. The same choice keeps all mirror crossings away from corners and from limiting atoms. The two sloping segments and the bridge in the torus of periods two form a connected graph when we include the second traverse. Indeed the translations $(p,q)$ and $(p,-q)$ agree modulo two. Lift a connected finite collection of the traversals including copies joining the required endpoints. The collection crosses vertical and horizontal mirrors, and its projected image visits both parities of mirrors in each direction for large $q$. We work with finitely many translates in the plane, identifying their coincident parts only after the estimates below.

A sufficiently narrow fixed tubular neighborhood of this system has total error less than any prescribed small constant for all sufficiently large members of the subsequence. This follows by continuity from above on closed neighborhoods and (7), with neighborhoods inside the clearance region. Here fixed widths in the normalized coordinates correspond to positive multiples of $\ell$ in the large square. In a smaller tube there are no exceptions, all vertices are six-valent and triangles are close to unit equilateral. Cover the segments by finitely many overlapping squares inside the tube, including squares centered at mirror crossings. Use smaller concentric squares still covering the segments, with successive overlaps containing disks of radius comparable to $\ell$. The implicit constants in this proof may depend on this fixed cover.

Develop locally into the unit triangular lattice by orientation preserving maps $P$, affine on each triangle. Each map may be defined on a slightly enlarged square with a buffer as in OuterResonance §2. Adjacent gradients differ by at most $C(b(T)+b(T'))$ and each differs from a rotation by $O(b(T))$. Thus on a square all gradients are uniformly close to a common rotation by the smallness of the total error. These maps are bi-Lipschitz there. They can be aligned along any finite chain of overlapping squares by agreeing on one triangle in each overlap. We need finer control than the small uniform constant.

### 3.1 Approximation on a square

On each of these squares of side comparable to $\ell$ there is an orientation preserving isometry $A(z)=Rz+c$ with
$$
 \int |P-A|\le C\ell,\qquad
 |\{|\nabla P-R|>t\}|\le C/t                                     \tag{8}
$$
on a smaller concentric square. To prove this first find a rotation $R_0$ with $\int |\nabla P-R_0|^2\le C$. Partition into unit-width horizontal and vertical bands as in OuterResonance §3. The sums of errors in fixed enlargements $r_j,c_i$ have bounded totals. At a typical point in band intersection $(i,j)$ compare the gradient to all others by moving along a row and then a column, and average. The difference from the mean gradient is bounded by $C(r_j+1/\ell)$, and also by $C(c_i+1/\ell)$ by reversing the order. Integrating their product gives a bounded squared integral. The mean is within $C/\ell$ of a rotation by the distance estimate on each triangle. This proves the claim. For $W(z)=R_0^t P(z)-z$ it follows that
$$
                \int|\operatorname{sym}\nabla W|\le C
$$
by the metric identity used in (8) of OuterResonance.

For use with this last bound, on a square $S$ of side $L$ a Lipschitz field $W$ has an affine approximation $B(z)=c+\omega Jz$, where $J$ is a right-angle rotation, with
$$
        \int_S|W-B|\le C L\int_S|\operatorname{sym}\nabla W| .
$$
Here is a proof. Scale to the unit square. The double integral of
$|(W(x)-W(y))\cdot(x-y)|$ is at most $C\int|\operatorname{sym}\nabla W|$ by integrating along the segment and changing variables in the endpoint with coefficient at least $1/2$. Take three anchors in fixed small disjoint corner squares so their triangles have uniformly positive area. By averaging, the three pair quantities at the anchors and the three integrals with one argument an anchor have sum at most this same bound with a changed constant. The affine interpolant through their values has symmetric gradient bounded by the three pair quantities up to a constant, since the three edge directions determine a symmetric form uniformly. Remove this symmetric part to obtain $B$. At each $x$ the three vectors from the anchors to $x$ contain two with determinant bounded away from zero, by the area formula. The three projections therefore control $|W(x)-B(x)|$ up to the error already bounded. Integrating proves the estimate.

In our application $|\omega|\le C/\ell$ by comparison to the mean value of $W$, using $\int|\nabla W|^2\le C$ and ordinary Poincaré. Replace $I+\omega J$ by its normalization to a rotation, changing the linear part by $O(\ell^{-2})$. With coordinates relative to the square center this costs $O(\ell)$ in integral norm. This gives the first assertion of (8). For the second, cut off $W-B$ inside the square with cutoff derivative $O(1/\ell)$, and apply (10) of OuterResonance. The additional linear gradient error $O(\ell^{-2})$ on area $O(\ell^2)$ also satisfies the weak bound. This proves (8).

### 3.2 Agreement of the lattice labels

Two affine isometries in (8) on an overlap where developments agree differ by $O(\ell^{-2})$ in their linear parts and $O(\ell^{-1})$ in value over the entire bounded system of periods. Indeed their integral difference on a disk of radius $c\ell$ is at most $C\ell$, and one can scale the disk to unit size and use equivalence of norms on affine maps. Continue first along a spanning tree of overlaps. At a vertical mirror crossing take the reflected square and its image reflection, aligning the image mirror vertically. The local mirror is mapped to an exact lattice mirror by the reflected stars. Comparison of the isometry with its reflection on this square shows that its rotation is within $O(\ell^{-2})$ of the identity, with the choice of sign fixing the positive normal. Every other image mirror has the corresponding axis direction, by discreteness and the overlap estimate. All isometries on the connected collection are now within $O(\ell^{-1})$ in value of a common translation on the region considered.

At the chosen vertical and horizontal mirror crossings, the normal coordinates of this translation agree with those of the respective image axes up to $O(\ell^{-1})$, by comparison with the reflected isometry. Physically the mirror positions are integer multiples of $\ell$. In the lattice they are spaced in multiples of $1/2$ and $\alpha$, respectively. Since $\ell=M/2+O(\ell^{-1})=\alpha k+O(\ell^{-1})$, one translation of the developed origin makes each of these two mirror coordinates equal to its corresponding integer multiple of $M/2$ or $\alpha k$. The resulting lattice is $\{(i/2,\alpha j):i+j\equiv e\bmod 2\}$ for one parity $e$. All local developments now satisfy (8) with $A$ replaced by
$$
                   B_0 z=\operatorname{diag}(M/(2\ell),\alpha k/\ell)z .
$$
In particular all overlaps agree, even those not used in the tree. On a connected overlap the maps differ by an orientation preserving lattice isometry. Its rotation must be trivial by the gradient estimates, and its translation is $O(\ell^{-1})$ by the integral estimate, hence zero. The same applies to overlapping copies modulo a physical period, subtracting the exact lattice period from $B_0$. For a graph connected only after period identifications, one first uses a connected lift along the spanning tree, and applies this last comparison on each closing overlap. Physical periods are $2\ell$ in each direction, with lattice periods $M$ and $2\alpha k$. All maps of the local triangulations respect these identifications. This argument uses no development around the macroscopic hole outside the selected tubes.

The smaller tubes in the reference lattice are covered by the images of these maps. Indeed (8) and the uniform Lipschitz bound give $\sup |P-B_0 z|=o(\ell)$ on a smaller square, by integrating on a disk about any point of large error. The image of a square contains its affine image trimmed by such an error, by the winding number of the boundary. Local inverses agree on smaller overlaps by the same closeness and injectivity. We can thus follow all lattice paths from a sufficiently small fixed open set of perturbed starting points with their full stars, including at identified endpoints.

## 4. Two traversals and one bridge per period

Take any starting vertex $(i,j)$ of the recovered parity in the open set above, in normalized coordinates. In integer labels use $qk$ steps of $(1,1)$, then $b_0/2$ steps of $(2,0)$. Repeat once. Also use the path with $(1,-1)$ in place of $(1,1)$. The net translations per traverse are $(pM,\pm qk)$, and two traversals are periods. Corresponding bridges are identical modulo the periods. This is true for all $\gg\ell^2$ candidate starting vertices. A given triangle is incident to only $O(\ell)$ candidate paths counted with multiplicity, by subtracting the $O(\ell)$ possible index offsets.

We can select a pair of paths such that on all their incident triangles
$$
                \sum b(T)=O(\ell^{-1}),\qquad
                \sum |\nabla P-I|^2=O(\ell^{-2}).                \tag{9}
$$
To see this, the first sum has the required mean bound by (7). For the second, (8) gives at most $C/t$ triangles with $|\nabla P-I|>t$ since their areas are bounded below. Thus the mean number of incident triangles above $1/\ell$ is bounded. Select paths with the first sum and this number bounded by large fixed multiples of the respective mean bounds. Each long segment has a triangle below the threshold, so by gradient comparison along the full incident stars the gradients throughout are bounded by $C_2/\ell$ relative to $I$. Here $C_2$ can be fixed before the next selection, and these restrictions leave at least half the candidates. Integrating the distribution bound gives
$$
                  \sum_T\min(|\nabla P-I|^2,C_2^2/\ell^2)
                                           =O(\ell^{-1}).
$$
Use the multiplicity bound once more on the remaining candidates. This proves (9).

In physical coordinates all edges of the selected paths have length at least one. The bridges stay in the interior of reflected cells. A diagonal step through a reflected sparse-wall star is a physical edge or a reflected one, possibly with the shallow endpoint projected outward. The artificial edge joining a deep point to its reflected copy is horizontal and is never used at a wall. At dense walls the diagonal steps meet the projected boundary at only one endpoint. These projections increase the normal separation, and the paths do not meet corner stars. Consequently for each step with physical vector $b$ and unit reference vector $e$,
$$
                   e\cdot b\ge 1-\tfrac12|b-e|^2 .
$$
The errors sum to $O(\ell^{-2})$ by (9) and the inverse gradient bound.

Take the scalar product of the net up path with $(1/2,\alpha)$, and of the down path with $(1/2,-\alpha)$. On a common bridge the two projections add to the horizontal projection. The endpoints over two traversals differ by physical periods, so adding these estimates and dividing by two gives
$$
    (p+s q)\ell\ \ge\ 2qk+b_0/2-O(\ell^{-2})
            =p M/2+3qk/2-O(\ell^{-2}).
$$
This is (5). The subsequence argument gives a uniform bound for any fixed constants in the hypotheses. Otherwise one could start with a sequence on which $m^2(L_0-\ell)$ tends to positive infinity. The two terms in the last expression reflect the ratio $p/q$ forced by the avoidance of the hole. A family with smaller projected holes can have a different ratio.

## 5. Quantifiers and losses

The range of integers $m$ with $\alpha n/m^2\in I_q$ has length comparable to $\sqrt n$, with a constant depending on $q$. Split it into $r$ disjoint blocks. Apply the translated grid argument of [OuterResonance §5](OuterResonance.md) to $m/s$, now near the upper endpoint of a unit interval. Approximants are $k'/M'$ from $M'+s k'=(2+s)^j$. In each block there is an $m$ with $0<\lceil m/s\rceil-m/s\le C_q r/\sqrt n$. Take $M=2m$ and $k=2\lceil m/s\rceil$. This gives the required sign and bound on $g$. In particular all spacings under consideration are interior by strict feasibility for $a<1$.

For fixed $C$, the loss variable for a global maximizer at $\ell=L_0-C/m^2$ cannot remain below an arbitrary fixed bound $D$ if $C$ is chosen larger than the constant in (5) for that $D$. The constant in the hypothesis $|\ell-m|=O(1/m)$ can be chosen independently of fixed $C$ for sufficiently large $m$. The comparison term at this $\ell$ is at most $\mathcal B_n(L_*)+O(n)$ for $C$ larger than the coefficient bound in (4), by monotonicity of the continuous energy and the square-root continuity estimate for $B_a$ in OuterResonance §5. In fact the possible positive contribution of the change of $B_a$ is $o(n)$ for every fixed $C$. Choose $D$ to dominate the error in the lower bound of §2 and the desired $A$, then choose $C$ as above. This proves part 3.

**Remaining issue.** At the displacement (6) a diagonal can gain transverse length at a crossing with the other family of steps. The exact correction (4) already exhibits a gain of order $m^{-2}$ in the large square, the same order as the error of (5). Controlling that error for all competitors, or showing gaps in the attained optimal scores inside this layer, is necessary before this argument can give true jumps.
