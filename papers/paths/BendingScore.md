# The score of a bent row at a near coincidence

We determine a scaling limit of the **optimal distance sum** through a family of narrow intervals present at every sufficiently large population. We also obtain the limiting shape of the large rows of every optimizer. Beyond the end of this profile a [second bend](SecondBend.md) costs a fourth root to within constant factors. The estimates include competitors with arbitrary defects.

## 1. Statement

Use $s=\sqrt3,\ \alpha=s/2,\ T=1/(2s)$. All potentials in this note use coordinates in $Q=[0,1]^2$. Put
$$
 h(x,y)=\int_Q|(x,y)-z|\,dz-\int_Q|(1/2,1/2)-z|\,dz,
 \qquad w(x,t)=-h_y(x,st)\quad(0<t<T).
$$
Here $t$ is a row coordinate. The prescribed separation in the unit square is $1/\ell$. Use the bulk plus surface comparison $\mathcal B_n(\ell)$ of [OuterResonance](OuterResonance.md). Define two positive constants
$$
 C_0=\int_0^1 h(x,1/2)\,dx,\qquad
 C_1=2s\int_0^T\int_0^t w(x,t)\,dx\,dt .
$$

Let $m,k$ be integers tending to infinity. For a fixed $\epsilon>0$ suppose
$$
 g=m-\alpha k,\quad mg\longrightarrow\infty,\quad 0<g\le m^{-\epsilon},
 \qquad
 \ell=m-\sigma,\quad E_m=2\sigma/g^2\longrightarrow E,\quad \sigma\ge0,
 \qquad a=\alpha n/\ell^2\longrightarrow1,\quad a\le1 .                 \tag{1}
$$
All limits $E$ in this note are finite. Define
$$
                   D_m=\frac{\alpha(\mathcal B_n(\ell)-F_n(1/\ell))}
                                   {nmg}.
$$

**Theorem 1.** For $0\le E<1$,
$$
                          D_m\ \longrightarrow\ C_0+C_1\sqrt E .       \tag{2}
$$
The same conclusion holds at $E=1$, including approach from above, by [SecondBend §5](SecondBend.md). For every $E\ge0$ the right side of (2) is a lower bound on the lower limit whenever the problem is feasible. The proof works with the score of **any** feasible configuration for the latter bound. For $0<E\le1$ the equality profiles in each half of the square are single advancing fronts of height $\sqrt E$. The two fronts must be on opposite sides if $E>1/4$.

More precisely in the unit-distance coordinates, label the exterior lattice after interchanging the axes as necessary. Divide the displacements by $g$ and use $x=i/(2m)$ and $t=j/(2m)$ for the label $(i/2,\alpha j)$. Up to reflection the limiting displacements on the lower half are
$$
                          (0,\sqrt E\,\mathbf1_{x<t}).
$$
On the upper half reverse the rows, use $t=(k-j)/(2m)$ and subtract the vertical displacement from one. This gives a front of the same form on the left or the right. Convergence is in measure on compact subbands $0<t<T$, after extraction. The omitted area tends to zero. The statement concerns any sequence attaining equality in the limit bound.

**Application to every large $n$.** Given $0<\epsilon<1$, take the integers $m$ in
$$
    (1-2/\log n,\ 1-1/\log n)\ \ni\ \alpha n/m^2,\qquad
             b n^{-\epsilon/2}<m-\alpha k<2b n^{-\epsilon/2}
$$
for a fixed $b>0$. There are $\gg_{\epsilon,b}n^{(1-\epsilon)/2}/\log n$ distinct choices. Indeed split the available integers into consecutive blocks of length $\lceil C_b n^{\epsilon/2}\rceil$ and use the translated convergent grid of OuterResonance §5 in each block. The largest gap is at most a constant times the reciprocal block length. One can use $\epsilon/2$ in (1). All the intervals for bounded $E_m$ at these integers are disjoint and strictly feasible by averaging on slightly dilated triangular lattices. On $0\le E_m\le1$ the convergence in (2) with $E_m$ in place of $E$ is uniform over these choices, by extraction.

In particular, on each such interval,
$$
 \frac{\alpha}{nmg}\left(F_n(1/m)-F_n\!\left(\frac1{m-E_mg^2/2}\right)\right)
                         = C_1\sqrt{E_m}+o(1).                     \tag{3}
$$
Indeed the bulk term changes by $O(nmg^2)$ by the Lipschitz estimate with respect to $a$ in [ResonantTurns §1](ResonantTurns.md), or by taking away the excess over the new cap and redistributing it where there is space, at total integral cost $O(|a-a'|)$. The surface term changes by $O(n\sqrt m g+ng^2)$ by OuterResonance §5. Thus the maximum single right drop in the interior of this profile is $o(nmg)$, by continuity of the limit. This includes the two ends using the right limit at zero in the $E_m$ coordinate and the upper construction just past one in SecondBend. The formula permits the whole change in (3) to be continuous.

## 2. Rows, projections and their limits

Take a subsequence with $\mathcal B_n(\ell)-S(X)=O(nmg)$, measuring scores after division by $\ell$. The universal upper comparison allows this restriction when proving the lower bound on the loss. Thus $d=1+((\mathcal B_n(\ell)-S)/n)_+=O(mg)$, so [TurningPaths](TurningPaths.md) and [RowBending](RowBending.md) apply with a smaller fixed exponent. In particular we may use a generic enlargement of the side by $O(m^{-4})$, project shallow sites to the corresponding mirrors, and work with the lattice labels and a single parity $i+j\equiv e\bmod2$.

Here are the row facts we will need. We include quantitative details for use in SecondBend. On the complement of any fixed central disk the physical projected displacements $g(U,V)$ have $|U|+|V|\le C$ off exceptional disks of total radii $O(m^{1-\gamma})$ in lattice units. The exponent $\gamma>0$ may decrease finitely many times. The first disk can be made arbitrarily small by (1). The constants may depend on it. Fill the exceptional disks with zero displacements in the reference lattice. In the following row assertions restrict attention to any fixed closed band within $0<t<T$ in either half. All estimates also hold on a slightly larger band.

Use the rows running between the two vertical mirrors, called full-width rows. Their original indices have $j\equiv e\bmod2$ and consecutive such rows are at time distance $1/m$. On one row use indices $i=0,\ldots,m$ at $x=i/m$. Write $U_i,V_i$ for the divided displacements, and primes for the next such row. For the upper half use the reflected vertical component $(\ell'-\alpha k)/g-V_i$ where $\ell'$ denotes the slightly enlarged side. Its constant term tends to one. One may fill the exceptional disks anew after reflection.

* All but $o(m)$ of these rows have no exceptions and satisfy $-o(1)\le V_i\le1+o(1)$ at every site. On each such row
  $$
                 \sum_{i=0}^{m-1}(V_{i+1}-V_i)^2\ge E_m-o(1).     \tag{4}
  $$
  Indeed the horizontal steps are positive in projection and their projected lengths are at least $\sqrt{1-g^2(V_{i+1}-V_i)^2}$. Sum between the mirrors and use $m^{-4}=o(g^2)$.
* There are nonnegative errors with
  $$
  \begin{split}
   V'_{i+1}+U'_{i+1}/s&\ge V_i+U_i/s-e,\qquad
   V'_i-U'_i/s\ge V_{i+1}-U_{i+1}/s-e,\\
   V'_i&\ge V_i-e,\qquad
                     \sum e+\sum_{\rm rows}\|U\|_\infty=O(m^{1-\gamma}).
  \end{split}                                                       \tag{5}
  $$
  The second line for the displacements includes the last column. Each occurrence of $e$ has its own cost. The sum of the suprema of the horizontal displacements on intermediate rows also satisfies this bound.
* In the strip, with $D_i=V_{i+1}-V_i$,
  $$
                          \#\{|D_i|>u\}\le C m/u.                   \tag{6}
  $$
  This includes rows with exceptions after filling.

The first assertion is (7) of RowBending and its horizontal comparison. For (5), the errors in (8) there have sum $O(m^{1-\gamma})$ by (4) there with its stated power bound and the total disk radii. In (11)–(14) there the only other costs are $O(1)$ from telescoping a fixed column and $O(m^{-3}/g)$ at the wall. The proof bounds the sum of the variations of the intermediate horizontal components and the endpoint terms $(u_0)_++(-u_{m-1})_+$. Together these bound the sum of their suprema in absolute value. This proves the power bound stated here. Formula (6) is the weak gradient estimate of RowBending §2.

Pass to a subsequence on a countable exhaustion by bands. The full-row vertical displacements, taken constant on cells of sides $1/m$, converge strongly in local $L^1$ to a function $v$ with values in $[0,1]$. In fact use (5) for $V+U/s$ along $(1,1)$ in $(x,t)$ and for $V-U/s$ along $(-1,1)$. Their total variations on all such lines sum to $O(m)$ on a band, by telescoping and boundedness. A translation by $l$ mesh steps along the corresponding direction thus costs $O(l/m)$ in integral norm. Removing $U$ adds $o(1)$, and arbitrary mesh translations are obtained by using also the vertical test in (5). A translation by a fraction of a mesh step in a coordinate is bounded by the cost for that step by cell interpolation. This gives compactness, for instance by approximation by block averages. Fixed-width end strips can be treated by boundedness as their widths go to zero. Intermediate rows have the same limit. Indeed the vertical changes on all single upward diagonals in a band have total absolute sum $o(m^2)$, by the projection tests before (12) in RowBending, the sums of horizontal suprema and telescoping. The estimates also give the same limits for affine interpolation on the elementary triangles.

In distributions,
$$
              \partial_t v\ge|\partial_x v|.
$$
Here the two separate inequalities follow directly from (5). In particular at Lebesgue points
$$
                v(x',t')\ge v(x,t)\quad(t'-t>|x'-x|).              \tag{7}
$$
Convolve on a neighborhood of the joining segment and use monotonicity on it. This order holds also in the original upward direction across the middle of the square when the segment avoids the center. In fact the elementary projection tests still apply there, and the uniform displacement bound on compact sets away from the center gives convergence across the omitted horizontal line by removing a strip of arbitrarily small width. The limiting horizontal component is zero almost everywhere there as well. Use the original upward coordinate for this comparison, so the upper vertical limit is one minus its reversed version.

The argument on different exteriors uses the same parity and positions on their common good sites. Each assigned displacement there is $o(1)$ in physical units. The reflections fix the origins and the match is unique within that error, by separation and the distance between the two parity grids. The axis order is the one selected in the weighted estimate, fixed before the exteriors shrink about the center.

### A time budget for the changes of height

For a nondecreasing Lipschitz function $\psi$ of the height, extended constantly off $[0,1]$, put
$$
       M_\psi(t)=\int_0^1\psi(v(x,t))\,dx ,\qquad M(t)=\int_0^1v(x,t)\,dx .
$$
For any fixed $\mu>0$ the retained rows of RowBending §4 satisfy
$$
 \limsup\frac1m\sum_{\substack{j\ {\rm retained}\\ a_0<t_j<b_0}}
                 \ \sum_i (|\psi(V_{i+1})-\psi(V_i)|-\mu)_+
                       \le M_\psi(b_0)-M_\psi(a_0).                \tag{8}
$$
Here and below we mean the sum over retained rows with times in the indicated interval. We can use any continuity times of $M$, since (7) makes the sections ordered. To see this, choose bounding rows in arbitrarily small exterior time buffers, with convergent mean values there as the buffers shrink and $\sum_i D_i^2=O_{\rm buffer}(1)$. This is possible by convergence in integral and (6). The endpoint functional of RowBending divided by $m$ differs from the mean by $o(1)$ on these rows, by Cauchy–Schwarz. Formula (15) there, telescoped across all rows, proves (8). The proof there uses only monotonicity and an upper Lipschitz bound on the clipped function. Retain all rows except $o(m)$ using the regularity and small horizontal displacements of the two rows being compared. The same rows can be used for any fixed finite list of weights.

Write $p_i=\min(1,\max(0,V_i))$. For retained rows, for any fixed $0<\mu<.01$, use $h_i=(|p_{i+1}-p_i|-\mu)_+$. The loss of squared variation satisfies
$$
  0\le\frac1m\sum_{\rm retained}\left(\sum_i D_i^2-\sum_i h_i^2\right)
                 \le C\mu\log(2/\mu)                             \tag{9}
$$
for large $m$, since clipping to $[0,1]$ removes at most $\mu$ per difference and (6) gives (10) of RowBending. The same argument controls the difference of the two Euclidean norms on average by $O(\sqrt{\mu\log(2/\mu)})$.


## 3. Charging the displacements to the score

Write $v_-,v_+$ for the two limits in their respective inward time coordinates. We claim
$$
 \liminf\frac{\alpha(\mathcal B_n(\ell)-S(X))}{nmg}
  \ \ge\ C_0+s\int_0^T\int_0^1 w(x,t)(v_-(x,t)+v_+(x,t))\,dx\,dt .       \tag{10}
$$
The missing labels can carry additional loss. In (10) the coefficient of the visible displacement cost is one.

Use $f_a=(V_a-\tau_a)_+$ and the raw potential deficit
$$
 L=\frac{\ell^2}{\alpha}\int_Q f_a+(1+1/s)\ell B_a-\sum_{z\in Y} f_a(z/\ell)
$$
of [WeightedSurface §6](WeightedSurface.md), $Y=\ell X$. By negative definiteness $(\mathcal B_n(\ell)-S(X))/n\ge L$. Take the axis order of the defect estimate there. Its defect is $O(mg)$ and $mg\to\infty$. All the generic perturbations of the walls have negligible effect.

We first record which parts of the deficit can be retained with their full coefficients. Work away from the vertical walls by any fixed normalized distance $\delta>0$. Choose the supports of the wall correction in WeightedSurface §5 within strips of width less than $\delta/2$. On the complement, a triangle contributes $f_a d_T/2$ to $L$, with $d_T=4|T|/s-1\ge0$, and on the horizontal sides the charge before any payment is $f_a(y_e-w_e)/2$. Here $y_e$ is the positive tangential step and
$$
                    y_e-w_e=y_e-1+\frac{y_e}{\alpha}(u_e+u_e')
$$
where $u_e,u_e'$ are its two normal depths. These charges are nonnegative. We may keep **any subset** of triangles there and any subset of short horizontal switches with any multipliers between zero and one, at a cost $o(mg)$ in the lower bound on $L$.

Here are details of this localization. In (2) of WeightedSurface the remainder divided by $mg$ tends to zero, first fixing its small coefficient and finally sending that coefficient to zero. In (17)–(19) there, the variable-coefficient error costs $O_\delta(1+(mg)^2/m)=o(mg)$. The frozen triangle charges consume a fraction of the corresponding $d_T$ only where the coefficients are supported or on their immediate neighbors for the long-side transfer. The wall payments use only long switches. The remaining terms outside these strips come with coefficient one in $2L$. The estimates apply to the narrower correction, since (14) there holds for every sufficiently small fixed width. More explicitly, changing its width keeps the triangle sum unchanged and the sum of the wall charges $O_\delta(mg)$ by the horizontal and vertical wall error bounds, smoothness and the same vanishing on the two ideal patterns. Thus the estimates leading to (17) still apply. This proves the stated localization.

Let $\chi(x)$ be any smooth cutoff between zero and one supported away from $0,1/2,1$. Take $\delta$ smaller than the wall clearances of its support. Write $\varphi(x,y)=\chi(x)f_a(x,y)$. This has uniformly bounded second derivatives on the support for large $m$, since the hole shrinks to the center. Keep the triangles of the matched lattice there after excluding the exceptional disks with a fixed extra buffer. Use also the two horizontal switches at each retained horizontal boundary vertex, keeping each switch at most once. Take multiplier $\chi$ on all terms. The good triangles and switches may be chosen using [ReflectedFans §1](ReflectedFans.md) and TurningPaths §1. On a good patch the projected physical triangles map to elementary lattice triangles respecting adjacency, and the original triangles have the same incidences, by the shallow-wall fan description. The horizontal switches have the two consecutive boundary vertices of the lattice as endpoints before projection. All incidences can be used on any fixed enlargement of the patch by increasing the disk buffers. The total radii are $o(m)$, hence the number of cut edges is $o(m)$, and the omitted reference area is $o(m^2)$. This last count uses the sum of squares bounded by the square of the sum. We can work on fixed vertical strips a little wider than the support, so their artificial side edges have weight zero.

At a retained horizontal boundary vertex the original depth $u$ has sum $O(mg)$ over all the vertices involved, and its maximum is $o(1)$. For the latter, discard fixed neighborhoods of depths greater than $\sqrt g$, costing $O(m\sqrt g)=o(m)$ in additional total radii. The same bounds apply on the fixed buffers needed for the switches. On a horizontal switch $y_e\ge\sqrt{1-(u_e-u'_e)^2}$ and $y_e=1+o(1)$. Its negative term $(y_e-1)_-$ thus has sum $o(mg)$. The two switches together pay at least $\varphi u/\alpha$ per retained vertex in $L$, up to total $o(mg)$, evaluating the weight at the corresponding reference vertex.

For each retained triangle map its reference triangle $T_0$ to the actual one by $z\mapsto z+b(z)$, with $b$ affine. Then
$$
                     \frac{d_T}{2}
             =\frac1\alpha\int_{T_0}(\operatorname{div} b+\det\nabla b).
$$
We may evaluate $\varphi$ anywhere on the reference triangle in the linear term. For the error bound use $O(1/m)$ times the sum of the absolute gradients. For the projected field this sum is $o(m)$ by (3) of TurningPaths. Undoing projection adds $O(mg)$. The integral of the absolute determinants is $o(mg)$ by the $O(g)$ supremum of the projected gradients, their $o(m)$ sum and the depth estimates. These bounds also justify replacing the actual weight at the barycenter by its reference value.

Replacing $b$ by the affine interpolant $g(U,V)$ of the **projected** displacements in the divergence costs at most the horizontal depth payments just computed. Indeed the inward depth of a boundary vertex contributes a nonpositive divergence on each incident elementary triangle. The corresponding hat function decreases in the inward vertical direction on each of the three triangles. On the full half-star the integral of this contribution is $-u$, by the boundary integral on the two horizontal edges. On a subset its magnitude can only decrease. Errors from the variation of the weights on these stars cost $O(\sum u/m)$. This argument allows a cut ending at a wall.

Integrate the projected divergence by parts. The cut edges contribute $o(mg)$ by their count and the displacement bound. On the lower wall the normal displacement is zero and on the upper wall it is $g-\sigma+O(m^{-4})$. Its integral against the weight, divided by $mg$, tends to $\int_0^1\chi(x)h(x,1)\,dx$. Use normalized spatial coordinates with scale $1/m$ for the gradient term. The differing normalizations $m,\ell,\ell'$ are asymptotically equivalent, and $\nabla f_a\to\nabla h$ uniformly on this support. The horizontal component tends to zero, the vertical one to $v_-(x,y/s)$ on the lower half and $1-v_+(x,(1-y)/s)$ on the upper half. These limits use the boundedness for fixed support and §2. We obtain
$$
 \liminf\frac{\alpha L}{mg}\ge
     \int_0^1\chi(x)\left[h(x,1/2)+
                   s\int_0^T w(x,t)(v_-+v_+)(x,t)\,dt\right]dx .
$$
We integrated the unit term of the upper vertical component explicitly. Now let the cutoffs tend to one almost everywhere. The limits in §2 are bounded by one, independently of the supports. This proves (10).

## 4. How much height must be present at each time?

Use either half and put $A=\sqrt E$. For almost every $t\in(0,T)$ we have
$$
  M(t)\ge At,\qquad
              M_r(t):=\int_r^{1-r}v(x,t)\,dx\ \ge\ A(t-r)_+
                    \qquad(0\le r\le1/2).                          \tag{11}
$$
In fact $M(b_0)-M(a_0)\ge A(b_0-a_0)$ at continuity times. Apply (4), (8), (9) with the clipped identity and the inequality $\sum h_i\ge(\sum h_i^2)^{1/2}$, then let $\mu\downarrow0$.

For the second bound take $0<r<t$, $u=t-r$ and $L_0=1-2r$. We may take continuity times and then use approximation in $r$. Choose $c\in[0,1]$ such that $|\{v(\cdot,u)>\lambda\}|$ is at least $L_0$ below $c$ and at most $L_0$ above $c$. A one-dimensional set of positive measure $b$ in $[0,1]$, enlarged by distance $r$ and cut to $[r,1-r]$, has measure at least $\min(b,1-2r)$. Indeed the missing points of $[r,1-r]$ lie in gaps of the original set with $r$ removed at both ends, of total length at most $(1-b-2r)_+$. This proof also works with the closure of the density points. By (7) and layer integration,
$$
                M_r(t)\ge cL_0+\int_0^1(v(x,u)-c)_+\,dx .          \tag{12}
$$

To bound the last term, split each difference at the height $c$ with the weights $\psi_1(p)=\min(p,c)$ and $\psi_2(p)=(p-c)_+$ on the clipped values. Use the Euclidean triangle inequality on each row, truncating each part by $\mu$ and the full difference by $2\mu$. For the low part the sum of squares of the truncated lengths is at most $c$ times their sum. Across the time interval from zero to $u$ the normalized sum of lengths for the low part is at most $c$ in the limit by (8). Hence the time integral of the row norms of this part is at most $c\sqrt u$, by Cauchy–Schwarz. The high part costs at most the last integral of (12) by (8). More precisely apply these bounds first from a positive continuity time to $u$, send $\mu$ to zero using (9), and finally send the first time to zero. Thus
$$
             Au\le c\sqrt u+\int_0^1(v(x,u)-c)_+\,dx .
$$
Since $1-2r>\sqrt{T-r}$ on $[0,T]$ (square and minimize the quadratic), (12) proves (11).

For each $t\in(0,T)$, $w$ is positive, symmetric in $x$ about $1/2$, and strictly increasing on the left half. Indeed the integral of the $y$ derivative over the vertical variable gives
$$
 w(x,t)=\int_0^1
    \left(\sqrt{(x-z)^2+(1-st)^2}-\sqrt{(x-z)^2+(st)^2}\right)dz .
$$
The integrand is strictly decreasing in $|x-z|$. In particular $w_x>0$ on $0\le x<1/2$. Apply (11) in
$$
 \int_0^1 w(x,t)v(x,t)\,dx=w(0,t)M(t)+\int_0^{1/2}w_x(r,t)M_r(t)\,dr
                  \ \ge\ A\int_0^t w(x,t)\,dx .                   \tag{13}
$$
Combined with (10), this proves the lower bound of Theorem 1.

## 5. Equality and the shape of the front

Equality with $A>0$ requires $M(t)=At$ and $M_r(t)=A(t-r)_+$ for almost every $t$ and all $r$. This uses positivity in (13) and continuity in $r$. Thus $v(x,t)=0$ off the two edge intervals of length $t$, and for almost every $0<x<t$ we have $v(x,t)+v(1-x,t)=A$. Both summands are nondecreasing in time. They are therefore independent of time in this triangle. Inequality (7) then makes each constant, say $A_1,A_2$, with $A_1+A_2=A$. For example compare two sufficiently close spatial positions in both directions using two times larger than both positions, and connect by overlapping intervals.

Put $A_*=\max(A_1,A_2)$. Apply the split in §4 with $c=A_*$ on a compact time interval. The high part of the truncated variation has normalized sum tending to zero since the limiting sections have no height above $A_*$. For the low part the squared sum is bounded by $A_*$ times its variation sum, which per unit time is at most $A$ in the limit. The height cut and truncation cost $o(1)$ in the squared estimate after $\mu\downarrow0$, by (9) and bounded heights. Thus $A^2\le A_*A$, and only one of $A_1,A_2$ is positive. If the two halves use the same edge, compare on a vertical line there by (7) across the middle to get $A\le1-A$. This proves the equality assertions. When $A=0$ equality forces both limits to vanish by (10).


## 6. Realization and scoring

Put $\Delta=g-\sigma$ and $b=\sqrt{2\sigma-\sigma^2}$. Suppose first $0\le b\le\Delta$, as holds for $E<1$ and large $m$. Use the original rectangular lattice $0\le i\le2m,\ 0\le j\le k,\ i+j\equiv e\bmod2$. Write $x=i/(2m)$, $t=j/(2m)$ and take $w_m=m^{-1/2}$. Below and including $j=k/2$ give the vertices **physical** displacements
$$
    (0,b)\quad(x\le t+w_m),\qquad (-\sigma,0)\quad(x>t+w_m).
$$
Above this row use the same rule evaluated at $1-x,(k-j)/(2m)$ and replace the pair $(u,v)$ by $(-\sigma-u,\Delta-v)$. The formula works regardless of parity.

Each horizontal step has length one. On upward diagonals within a half, either the displacement is constant or its vertical increase $b$ dominates its horizontal change of size $\sigma$, since $\sigma=O(b^2)$. Across the middle, the high lower plateau connects only to the left upper plateau, and the low upper plateau has predecessors only on the right lower plateau. There the horizontal displacements agree and the vertical change is $\Delta-b\ge0$. Elsewhere across the middle the gain is $\Delta$ against a possible horizontal change of $\sigma$. The vertical components lie in $[0,\Delta]$ and the extreme horizontal coordinates on each row fit in $[0,\ell]$. All other pairs have a fixed margin from their undeformed distances of at least $\sqrt3$. This is a unit-separated packing.

Here is the score computation, also for later use. It applies to deformations of the same rectangle into $[0,\ell]^2$ with physical horizontal components $O(g^2)$ and vertical components $O(g)$, with the latter divided by $g$ converging in the two half rectangles as in §2. Take the $n$ sites of highest $V_a$ after deformation and division by $\ell$.

The count on a convex sublevel of $V_a$ differs from $\ell^2/\alpha$ times its area by $O(m)$, by the boundary cells, uniformly also as $a\to1$. The whole grid has at least $n$ sites since it has $m^2/\alpha+(1+1/s)m+O(1+mg)$ and $n\le m^2/\alpha$. Replacing the selection on $H_a=\{V_a>\tau_a\}$ by the $n$ highest values thus changes $O(m)$ sites within a level band of width $O(1/m)$, by the uniform level area bounds at the center as in OuterResonance §4. All constants are uniform also if the band meets the minimum. In the raw potential sum relative to $\tau_a$ this costs $O(1)$. The quadratic energy term of the empirical discrepancy in OuterResonance §1 costs $O(n)$, by the centered-cell argument in its §4. In detail the selected cells differ from $H_a$ by area $O(1/m)$, the position errors from their centers are $O(g/m)$, and for $n$ separated sites the average reciprocal distance outside a cell neighborhood is bounded by annular counting. Thus the potential of the discrepancy has Lipschitz norm $O(1/m)$, and its integral against the discrepancy is $O(1/m^2)$ by the same cell comparison.

Evaluate $f_a$ first on the undeformed grid divided by $m$. The trapezoidal estimate of OuterResonance §4, retaining the omitted top strip of physical width $g$, gives
$$
 \sum f_a=\frac{m^2}{\alpha}\int_Q f_a+(1+1/s)m B_a
                      -\frac{mg}{\alpha}\int_0^1 f_a(x,1)\,dx+O(1).
$$
Indeed the top integral error in the strip is $O(g^2)$ in the sum, the endpoint corrections change by $O(g)$, and the one-dimensional trapezoidal remainders sum to $O(1)$ by convexity. Replacing $m$ by $\ell$ in the first two terms and changing the spatial scaling cost $O(mg^2)$ in total. For the displacements the first variation of the potential sum divided by $mg/\alpha$ tends to
$$
 \int_0^{1/2}\int_0^1 h_y(x,y)v_-(x,y/s)\,dx\,dy
    +\int_{1/2}^1\int_0^1 h_y(x,y)(1-v_+(x,(1-y)/s))\,dx\,dy .
$$
This follows by the empirical grid sums and uniform convergence of the gradients off any fixed central disk. The disk contributes at most a constant times its area in the limit by Lipschitz continuity. We have thus proved **equality** in (10) for the score of these selections.

For the displayed deformation the heights of the fronts tend to $A=b/g+o(1)$. Both inequalities (13) are equalities. This proves (2) in the stated range $E<1$. For $E=1$ and $b>\Delta$ use the construction in SecondBend §5 with vanishing excess, as explained there. $\square$

**Scope.** The cost of a single moving front is now determined to first order in the original global problem. Convergence to a continuous curve leaves open both the number of right drops and their total size on this scale. The [next estimate](SecondBend.md) addresses the obstruction to continuing the front. Neither result uses an assumption of rigidity or stationarity of an optimizer.
