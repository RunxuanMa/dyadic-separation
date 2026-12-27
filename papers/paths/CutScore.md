# The distance sum at the alternating threshold

We determine the leading loss, relative to the weighted surface term, at the second-order threshold in [AlternatingCuts](AlternatingCuts.md). This requires a comparison of **scores** inside the diagonal shadows of the hole. The two projections used for the spacing bound need not determine the displacement there for a general packing. The force from the distance sum determines it for all asymptotically optimal packings.

## 1. The result

Use (1) in AlternatingCuts, in particular fix a sufficiently large record $q+\sqrt3 p=(1+\sqrt3)(2+\sqrt3)^l$, and put
$$
  z=1/\sqrt3,\qquad D=p-qz,\qquad g=\alpha k-m>0,\qquad
  h=\frac{\sqrt3\,g}{p+\sqrt3 q},\qquad L_0=m+qh .
$$
We assume further that
$$
      mg\to\infty,\qquad W(b)\ge D,\qquad W(b)\to D.
$$
In $Q=[0,1]^2$ write $K$ for the continuous hole at the limiting area parameter $1-b_*$, $V_*$ for the corresponding potential, $f=(V_*-\tau_*)_+$ and $B_*=\int_0^1 f(x,0)\,dx$. Use coordinates with origin at the lower left corner unless indicated otherwise.

Define the ideal index $N$ on the exterior of $K$ by [HoleWidth §4](HoleWidth.md) with slope $z$, mismatch $D$, and the chord between the two support points of $K$ in the coordinate $x-zy$. These support points are unique by strong convexity. Either value on a step line gives the same integrals. Use
$$
 \begin{split}
    c&=p-q-pq/2,\qquad P_\xi(r)=(r-c)/2+\xi(-1)^r/4,\quad |\xi|\le1,\\
    A_\xi(x,y)&=P_\xi(N(x,y)),\qquad B_\xi(x,y)=P_\xi(N(x,-y)),\\
    Z_\xi&=(A_\xi+B_\xi,\ z(A_\xi-B_\xi)).
 \end{split}                                                       \tag{1}
$$
In the second index use the reflected holes and continuation of the formulas beyond the basic cell. Define
$$
               C_* = D B_*-\int_{Q\setminus K}\nabla f\cdot Z_0 .
                                                                    \tag{2}
$$
The constant is positive and is unchanged if $Z_0$ is replaced by any $Z_\xi$.

**Theorem.** Let $\ell=L_0+o(g)$ with $\ell\ge L_{\rm alt}$ from (3) of AlternatingCuts. For the original global value and its strict right trace one has
$$
 \frac{\alpha(\mathcal B_n(\ell)-F_n(1/\ell))}{n m h}\ \longrightarrow\ C_*,
 \qquad
 \frac{\alpha(\mathcal B_n(\ell)-F_n((1/\ell)+))}{n m h}\
                                            \longrightarrow\ C_* . \tag{3}
$$
In particular the jump at $1/L_{\rm alt}$ is $o(nmg)$. The entire loss including the right end jump over the range $L_{\rm alt}\le\ell\le L_0+o(g)$ is $o(nmg)$ whenever the upper endpoint is at least $L_{\rm alt}$.

For any sequence attaining the limit in (3), use the exterior labels after the necessary choice of axes. After extraction the displacements divided by $h$ converge in measure to $Z_\xi$ on compact subsets of the interior outside $K$, for a common $\xi$. This applies to both kinds of optimizers. At $L_{\rm alt}$ necessarily $|\xi|=1$. The two signs are exchanged by reflection. The lower bound on the loss, including the characterization of equality up to extraction, applies also to sequences with $\ell=L_0+o(g)$ **below** $L_{\rm alt}$.

These limits do not bound the number of jumps or the total continuous loss in the small interval **past** $1/L_{\rm alt}$ in [AlternatingCuts (18)](AlternatingCuts.md).

## 2. Projected inequalities on the entire exterior

Consider a sequence of feasible configurations with $\ell=L_0+o(g)$ and deficit $d=O(mg)$. The weighted upper estimate allows this restriction for proving a lower bound on the loss in (3). Write $A,B,H$ as in [AlternatingCuts (7)](AlternatingCuts.md), and $Z=(H,z(A-B))$. Thus $Z$ is the displacement divided by $h$. We use the same letters for subsequential limits. The proof there of the mirror lemma and the strong convergence in an exterior of radius $.90D$ uses only the side estimate $\ell=L_0+o(g)$, valid now by hypothesis. In particular (10) there holds with a common $\xi$. We extend the argument to every open exterior with fixed positive clearance from $K$.

On each such buffered region use the initial estimates of §3 there, with the power exclusions and $o(1)$ **unscaled** displacement of [ClearChannels (7)](ClearChannels.md). The sum of disk radii is $o(m)$, and the field set to zero in them has a local $L^2$ bound in the normalized coordinates, after division by $h$. Indeed the squared integral of the lattice comparison error in the physical coordinates is $O(d^2)$ by [ReflectedFans §1](ReflectedFans.md) with [PhaseRigidity](PhaseRigidity.md). On each retained unit triangle the correction to the identity in its actual map to the labeled triangle is $o(1)$ in both value and derivative. The value discrepancy modulo the lattice thus measures the real displacement there, since the small rotation is the unique choice and the displacement is smaller than the injectivity radius. Integrating its square controls the sum of squares at the three vertices by the affine formula and the uniform shape bounds. Retaining fixed extra buffers costs only a fixed enlargement of the disks. Hence the sum of squared vertex displacements is $O(d^2)=O(m^2h^2)$ on the retained part.

Use weak $L^2$ compactness on an exhaustion. The initial and later fillings agree in the regions with strong convergence, up to sets of vanishing area, so these limits agree. For clarity we give the line argument also in distributional form. In the physical unit directions
$$
       e_+=(1/2,\alpha),\qquad e_-=(1/2,-\alpha),\qquad e_0=(1,0)
$$
the three components $Z\cdot e$ are $A,B,H$. On every compact subset of the interior outside the hole,
$$
                  \mu_e=\partial_e(Z\cdot e)\ \ge0 .             \tag{4}
$$
For a smooth compactly supported test $\phi$, sum $\phi\,\Delta_e(Z\cdot e)$ along the mesh lines of the corresponding family, omitting all whole lines meeting an exceptional disk on the buffered system. There are $o(m)$ such lines per family. On the retained lines the negative increments have sum $o(m)$ by [AlternatingCuts (5)](AlternatingCuts.md) and projection. The signed sum divided by $m$ tends to $\alpha^{-1}\langle\mu_e,\phi\rangle$ by summation by parts. In fact the step is $e/m+o(1/m)$ in normalized coordinates and the point density is $mk\sim m^2/\alpha$. The omitted line term after summation by parts is $o(1)$ by the $L^2$ bound since it occupies a vanishing area. This proves (4), with no need to control the sizes of displacements on the boundaries of the exceptional disks. Positive distributions are measures. In particular $\operatorname{div}Z=(2/3)\sum_e\mu_e$ is nonnegative.

These inequalities imply that each projected function is nondecreasing on almost every corresponding line on each segment in the open exterior, using its monotone representative. For example mollify inside rectangles with sides parallel and perpendicular to that direction and pass to almost-everywhere limits. The statements also hold at Lebesgue points joined by such a segment, by the same mollification argument. We will compare to the known fields near the two horizontal mirrors. In doing so a segment can cross a vertical mirror. The diagonal projected inequalities still hold across it by exactly the same argument as for (4), since no diagonal step is artificial there. The slope in normalized coordinates is $dx/dy=\pm z$.

In fact one obtains **strong** local $L^1$ compactness on the entire interior exterior. Here are details avoiding a boundedness assumption at the cut edges. Write $u_m$ for the normalized vector field at mesh sites, filled with zeros. On a fixed interior rectangle with a buffer, restriction to good lines as above bounds the sum of absolute projected differences by $O(m)$. To see this, use the negative bound and a smooth cutoff identically one on the rectangle. The signed sum with cutoff is $O(m)$ by summation by parts and the $L^2$ bound. On bad lines the $L^1$ norm of the fields is $o(1)$ in area units. Thus for each family and any integer translation by $j$ steps along that family of normalized length at most $\delta$ within the buffer,
$$
    m^{-2}\sum |(u_m(x+j e)-u_m(x))\cdot e|\ \le C\delta+o(1),     \tag{5}
$$
writing $x,e$ in mesh coordinates inside the arguments of $u_m$. In particular all one-step projections tend to zero in this mean.

We explain why these projected moduli suffice for vector compactness. The three projections satisfy $H=A+B$. On a smaller rectangle approximate each scalar by its average over $N=\lfloor\delta m\rfloor$ forward shifts in its own direction. By (5) the cost is $O(\delta)+o(1)$ in $L^1$. Denote the three averaging operators by $T_e$. Thus $A$ differs from $T_+(T_0 H-T_- B)$ by $O(\delta)+o(1)$, and $B$ differs from $T_-(T_0 H-T_+ A)$ by the same order. Each double average is over a lattice parallelogram, since any two of the three steps form a basis of the parity lattice. For fixed $\delta$ these averages are precompact in local $L^1$. Indeed translation by $j$ mesh steps in a basis direction changes the average by at most $2|j|/N$ times the $L^1$ bound on the buffered set by deleting and adding rows of the parallelogram. Cellwise constant interpolation gives the corresponding bound for fractional shifts, with an $O(1/N)$ error. The normalized bases are uniformly nondegenerate. Taking $\delta$ to zero proves the asserted compactness. In particular the fields converge in measure to their weak limits along the extraction.

## 3. The force in a shadow

We prove the pointwise comparison
$$
               \nabla V_*\cdot(Z-Z_\xi)\ \le0                     \tag{6}
$$
almost everywhere in the exterior, with equality only for $Z=Z_\xi$ almost everywhere on the equality set. Throughout this section use coordinates $X,Y$ **centered** at the hole. We give the proof in $X>0,\ Y<0$. The same proof applies in all quadrants by reflection. More explicitly reflection in the central vertical axis sends
$$
               H(x,y)\mapsto q-H(1-x,y),\qquad
               Z_2(x,y)\mapsto Z_2(1-x,y)
$$
for the limiting displacement relative to the rectangular mesh. Reflection in the central horizontal axis keeps the first component (at the reflected point) and sends the second to $-p/s-Z_2(x,1-y)$, where $s=\sqrt3$. Both transformations preserve the projected inequalities. They carry the ideal fields to ideal fields, possibly changing $\xi$, by the period and inversion rules of $N$. The differences transform by the ordinary linear reflections and $V_*$ is symmetric.

Put $a=X-zY,\ b'=X+zY$. The top and bottom mirror values of $A$ agree along a line of constant $a$ outside $[-D/2,D/2]$ in this coordinate, and then (4) gives equality to that value. Likewise for $B$ and $b'$. No other hole in the strip can affect our point, since $|a|,|b'|\le(1+z)/2$. In a projected interval meeting the hole, the ideal value is the higher index value on the incoming segment and the lower index value on the outgoing one. Indeed the support chord used in (1) has projection the whole interval, and at each interior projected coordinate its point is inside the hole. It divides the two exterior segments exactly as in [HoleWidth (7)](HoleWidth.md). Thus (4) gives a nonnegative difference from the ideal on the incoming side and a nonpositive difference on the outgoing side.

In this quadrant the down-right ray moves away from the center in both coordinates. By symmetry and strict convexity of the potential its value increases along that ray. Hence $B-B_\xi\le0$. Write
$$
            c_+=\partial_x V_*+z\partial_y V_*,\qquad
            c_-=\partial_x V_*-z\partial_y V_* .
$$
Here $c_->0$ and $c_->c_+$. If the up-right line has a shadow and our site is on the outgoing segment then $z\partial_x V_*+\partial_y V_*>0$ by strict convexity on this line. It follows that $c_+>(1-z^2)\partial_x V_*>0$. The desired conclusion now follows in all cases except possibly the incoming up-right segment.

In that remaining case $0<a<D/2$, $-D/2<b'<D/2$, and $A-A_\xi\ge0$. Move horizontally right to just past $a=D/2$, keeping $b'<D/2$. This is possible since $Y<0$, and the whole segment stays in the exterior by $\partial_x V_*>0$. The new point is on a clear up-right line and has exactly the initial ideal $A$ value, since the interval at the bottom mirror starts at $-D/2$ and has length greater than $2.36D$. The new point's $B$ is at most the initial ideal $B$ value. Indeed the down-right ray is outgoing and the lower mirror's interval ending at $D/2$ contains the entire shadow. Use a small open segment of possible endpoints to avoid exceptional lines. The horizontal inequality for $H$ gives
$$
                 (A-A_\xi)+(B-B_\xi)\le0 .
$$
Therefore $c_+(A-A_\xi)+c_-(B-B_\xi)\le0$, strictly if either difference is nonzero. This proves (6).

## 4. Keeping the coefficient of the interior cost

Let $a_m=\alpha n/\ell^2$. For the potential deficit $L$ in [WeightedSurface §6](WeightedSurface.md) we have $(\mathcal B_n(\ell)-S)/n\ge L$ by [OuterResonance §1](OuterResonance.md). We claim
$$
            \liminf\frac{\alpha L}{mh}
                      \ \ge\ \int_{Q^\circ\setminus K} f\,
                                                    d(\operatorname{div}Z).
                                                                    \tag{7}
$$
Take a smooth nonnegative test $\phi$ compactly supported in the interior outside $K$, strictly below $f$ on its support. By the localization argument of [BendingScore §3](BendingScore.md), $L$ bounds below the sum of $\phi d_T/2$ over any retained interior triangles on this support, up to $o(mh)$. Here $d_T=4|T|/s-1$ in large-square units. To check the hypotheses, the weighted defect is $O(mh)$, $mh\to\infty$ and $h\to0$. Place the vertical wall correction strictly away from the support. The variable-coefficient error there is $O_\phi(1+(mh)^2/m)=o(mh)$ and the counting error divided by $mh$ tends to zero by taking its arbitrarily small coefficient to zero. The uncharged interior triangles retain coefficient one in $2L$. The strict margin permits evaluating $\phi$ on the reference triangles since $f_{a_m}\to f$ uniformly and the position error is $o(1)$ in unit coordinates. No varying cutoff at the boundary of $K$ is used in the discrete estimate.

Select the matched triangles away from the excluded disks, on a buffered support. For each such triangle the affine interpolation of the displacement gives
$$
 \frac{d_T}{2}=\frac h3\big(\Delta_+ A+\Delta_- B+\Delta_0 H\big)
                                      +O\left(\sum_{e\subset T}
                                                  |\Delta_e(hZ)|^2\right).
$$
Indeed the relative area change is the divergence plus the determinant of the displacement gradient in the large square. The divergence is $2/3$ times the sum of its three unit-direction projections, and the determinant is bounded by the squared edge changes. Their sum is $o(mh)$ by (5) of AlternatingCuts. We may evaluate $\phi$ at the base of each step. The error is $O(1/m)$ times the sum of the absolute changes of $hZ$, which is $o(mh)$ by Cauchy–Schwarz and $mh\to\infty$.

For each family keep only the lines in the proof of (4), excluding fixed enlargements of the disks so both triangles of every tested step are available. The omitted terms have total negative part $o(mh)$ by projection. The signed limits from (4), with multiplicity two, now give
$$
              \liminf\frac{\alpha L}{mh}\ge
                        \tfrac23\sum_e\langle\mu_e,\phi\rangle .
$$
Approximation from below by compact tests proves (7).

The ideal field has nonnegative divergence in the open exterior. Its two families have jumps on lines of $x-zy$ and $x+zy$, respectively. In each case a nonnegative jump $w$ contributes $(1-z^2)w\,dy$ to the divergence on that line, as seen by (1). There is no jump along the chord in the exterior. This also gives strict positivity of the integral against $f$ for $\xi=0$, since there are step segments in the open exterior near the bottom mirror. Along the four walls its normal components agree with those of
$$
                     E(x,y)=(qx,-pz y)
$$
except at finitely many points, by the inversion and double periods. For $Z$ the same boundary values hold in the sense needed for integration by parts. Near the horizontal walls this follows from the mirror lemma of AlternatingCuts. Near the vertical walls the two families of rays miss the central hole and all its translates, so their components are pinned by the comparisons to the horizontal mirrors. Away from the finitely many step intersections with the walls the fields agree on sufficiently small neighborhoods there. Both fields are uniformly bounded on these wall strips by AlternatingCuts §3.

For a fixed $\delta>0$ use $f_\delta=(f-\delta)_+$, supported away from $K$. Integrate the difference of the two divergence measures against $f_\delta$, cutting off at the square walls first. The boundary terms from the difference tend to zero by the preceding paragraph, for example using linear cutoffs in strips of vanishing widths and bounded convergence along the walls. Smooth approximation of the Lipschitz test is valid on compact interior subsets by local finiteness of the measures and the $L^2$ bound. Consequently
$$
  \int f_\delta\,d(\operatorname{div} Z)
   = \int f_\delta\,d(\operatorname{div} Z_\xi)
                 +\int_{\{f>\delta\}} -\nabla V_*\cdot(Z-Z_\xi).
$$
The last integrand is nonnegative by (6). For the ideal field alone the wall flux in the limit is $(q-pz)B_*=DB_*$. Letting $\delta\downarrow0$ by monotone convergence yields
$$
 \int f\,d(\operatorname{div} Z)
   = D B_*-\int_{Q\setminus K}\nabla f\cdot Z_\xi
                    +\int_{Q\setminus K}-\nabla V_*\cdot(Z-Z_\xi) .
                                                                    \tag{8}
$$
All divergence integrals here are on $Q^\circ\setminus K$. The last integral is allowed to be infinite in this argument.

The ideal cost is affine in $\xi$ and even. Indeed vertical reflection takes $Z_\xi$ to $Z_{-\xi}$ in the transformation of §3, since $q$ and $2c$ are odd. The divergence integral against $f$ is unchanged. Thus the first two terms on the right in (8) give $C_*$ for every $\xi$. This proves the lower bound on loss. Equality forces the last integral to vanish, hence $Z=Z_\xi$ almost everywhere by (6). The strong local compactness in §2 gives the convergence in measure stated in the theorem.

## 5. Matching the bound and the trace

At $L_{\rm alt}$ take the construction of [AlternatingCuts §2](AlternatingCuts.md) and the high-potential selection on the reference mesh. Use the extremal support point of the finite hole to choose the chord after scaling to the required projection, as in [HoleWidth §4](HoleWidth.md). By uniform convergence of the holes and uniqueness of the limiting support point these cuts converge to those in (1). Everywhere on compact subsets of the exterior off the finitely many step lines, the physical displacements divided by $h$ converge to $Z_\xi$ with $\xi=1$ or $-1$ according to the choice of steps. The vectors are uniformly bounded after division.

Write $\ell=L_{\rm alt}$. At the reference coordinates $(x,y)=(i/(2m),j/k)$ the change to the actual unit-square coordinates is
$$
                 \frac{h}{\ell}\big(Z_\xi-E+o(1)\big)
$$
on these compact subsets, since $\ell-m=qh+O(g^2)$ and $\ell-\alpha k=-pz h+O(g^2)$. On the whole mesh the trapezoidal estimate gives
$$
 \sum f_{a_m}(x,y)=
   \frac{m\alpha k}{\alpha}\int_Q f_{a_m}
             +(1+1/s)\ell B_{a_m}+O(1),\qquad
         m\alpha k=\ell^2-D\ell h+O(mg^2+g^2).
$$
This is the quadrature of [OuterResonance §4](OuterResonance.md), using both actual row and column counts, with the wall coefficients changed by $O(g)$ from their values at side $\ell$. It works for either parity. The count of selected sites differs from that of the strict superlevel by $O(m)$ before correcting the population, and the correction costs $O(1)$ in the raw potential sum by the same level counting. Avoiding the cut buffers costs $O(1)$ further since $W(b)\ge D$, by [HoleWidth (9)](HoleWidth.md) and its proof. The empirical quadratic term costs $O(n)$ by the centered-cell estimate there. All these errors are $o(nmh)$ in the distance sum.

The displacement variation in the raw sum of the potential minus its threshold, multiplied by $\alpha/(mh)$, tends to $\int_{Q\setminus K}\nabla f\cdot(Z_\xi-E)$ by the preceding convergence and the uniform displacement and Lipschitz bounds. One can first omit a fixed small neighborhood of the step lines and the boundary of $K$, then shrink it. The scaled score loss thus tends to
$$
                D\int_Q f-\int_{Q\setminus K}\nabla f\cdot(Z_\xi-E)
                                       = C_* ,
$$
since $\operatorname{div} E=D$ and its wall flux against $f$ is $D B_*$.

Only the horizontal and the four indicated diagonal directions can be contacts of the selected packing. A fixed disk around the center is empty since $b_*>0$ and the selection errors approach the level boundary. The face argument of [Directions §1](../square/Directions.md) excludes a rigid core of this packing for all large $m$. By the component theorem of [Paper II](../polytopes/SeparationPolytopes.pdf) it belongs to the closure of the strictly separated configurations at $1/L_{\rm alt}$. Hence it also bounds the right trace from below. The upper score bound holds over the whole closed feasible set.

Finally $\mathcal B_n(\ell)$ changes by $o(nmh)$ between this endpoint and any $\ell=L_0+o(g)$. The area parameter changes by $o(g/m)$, so use the local Lipschitz bounds of [HoleWidth §2](HoleWidth.md) for the potentials, thresholds and continuous energy. Monotonicity and the lower bound on loss in §4 give (3) and the total loss assertion. At $L_{\rm alt}$, (17) of AlternatingCuts forces $|\xi|=1$. This completes the proof. $\square$
