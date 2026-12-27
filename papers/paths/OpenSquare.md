# Horizontal and vertical slack around a hole

We prove a jump exclusion for a whole band of populations at each near coincidence. In part of the band of **spacings** there is a limiting formula for the pressure as well. A later section uses the pressure formula to locate fold points. All comparisons are for **global** maxima. The point count need not occur on a Pell orbit.

We use analytical results from the parallel investigation of the free edge. Links to that work below refer to the fixed revision [e495de4](https://github.com/RunxuanMa/dyadic-separation/tree/e495de485f021a85472fc70e892895e16a732e78/papers/bulk-jumps/proofs). The particular uses are given in §§2, 5, 6. The force argument in §6 is adapted from the tail argument there, and §5 uses the local version of that argument at zero limiting horizontal slack.

## 1. Main result

Let $s=\sqrt3$, $\alpha=s/2$, $Q=[-1/2,1/2]^2$. Use the notation of [WeightedSurface](WeightedSurface.md) for the continuous optimum $\rho_a$, its potential $V_a$ and threshold $\tau_a$. Let $K_a=\{V_a\le\tau_a\}\cap Q$. In a square of side $L$ use separation one, so $t=1/L$ in the original problem. Set
$$
 m=M/2,\quad h_*=\alpha k,\qquad
 A=k(L-m)/2,\qquad b=k(L-h_*)/2,\qquad a=\alpha n/L^2                \tag{1}
$$
for positive integers $M,k$. In particular $m$ need not be an integer. In the upper right quarter put
$$
 c=\partial_x V_a,\quad g=\partial_y V_a/s,\quad h(y)=(1/2-y)/s,
 \qquad
 W_{A,b}(x,y)=
 \begin{cases}
    (0,b+A/s),& x<h(y),\ c<g,\\
    (A,b),&\text{otherwise}.
 \end{cases}                                                       \tag{2}
$$
Extend by vector reflection in both axes. Values on the separating curves will not affect integrals. We indicate the dependence on $a$ only when needed. Define
$$
 P(a)=\frac12\int_Q \rho_a\,\nabla V_a\cdot W_{1,1}
                   -\frac12\mathcal E(\rho_a).                    \tag{3}
$$

**Theorem 1.** There is a $\delta>0$ with the following properties. Fix any compact interval $I\subset(1-\delta,1)$, and any $C>\varepsilon>0$. For all sufficiently large $k$, uniformly in $M,n,L$ with $a\in I$,

* if $0\le A,b\le C$, there is no genuine jump at $1/L$;
* if $\varepsilon\le A\le C$ and $0\le b\le C$, every optimizer admits an instantaneous motion opening all its contacts. This still holds along sequences with $b$ tending to zero from below;
* if $\varepsilon\le A,b\le C$, the normalized pressure satisfies
$$
                -tF'_n(t)/n^2=P(a)+o(1) .                         \tag{4}
$$
Here (4) holds at regular points and also for both one-sided derivatives in the interior of these windows. The error is uniform. The constant $P(a)$ is positive. These intervals are internal, by the positive hole fraction and elementary lattice counting.

The force estimates also rule out a divergent pressure at $A$ bounded below and $b\ge0$, including approach to $b=0$. At the opposite edge $A=0$ a continuous square-root fold can occur. Thus (4) does require care at the ends.

For example, fix nondegenerate compact slack intervals as in the third assertion. In an interval of values of $L$ of length $\asymp1/k$ satisfying these restrictions, the spacing width is $\asymp n^{-3/2}$ and the loss is $\asymp n$, all continuous. One can use a common interval of $L$ for $\asymp k^2$ consecutive populations. For **each** sufficiently large $n$ there are as many disjoint windows of this kind as any prescribed constant, by the translated rotation estimate of [OuterResonance §5](OuterResonance.md). More explicitly choose $m$ there integral in blocks with $\alpha n/m^2$ in the interior of $I$ and $0<m-\alpha k\le C_I r/m$ for a prescribed number $r$ of blocks. Take $1\le A\le2$, increasing $C$ accordingly. This leaves open much of the feasible interval, including the deep losses on the compressed side $L<m$.

## 2. Exterior comparison

We give the reduction in detail because a change costing $O(n)$ in the score could change the maximizing field. Extract a sequence with $a\to a_0\in I$, $A\to A_0$, $b\to b_0$, the latter two nonnegative. Assume for now $A,b\ge0$ or $A_0>0,\ b\to0$ from below. In limits abbreviate $\rho=\rho_{a_0}$, $V=V_{a_0}$, $K=K_{a_0}$, $\tau=\tau_{a_0}$. Use centered labels
$$
         Z_{ij}=(i/2-m/2,\alpha j-h_*/2),\qquad
         0\le i\le M,\quad 0\le j\le k,\qquad i+j\equiv p\bmod2 .
$$
Their unit coordinates are $(i/M-1/2,j/k-1/2)$. Write the actual points in a partial matching as $X_{ij}=Z_{ij}+W_{ij}/k$, with $W_{ij}=(U_{ij},V_{ij})$. We use $V$ without subscripts for the potential.

**Claim.** Let $X$ be an arbitrary optimizer. After interchanging axes if necessary there is a parity $p$ with the following properties.

1. On every compact subset of $Q\setminus K$, including the actual walls and corners, there is a complete local match with $|W_{ij}|\le C_{\rm loc}$.
2. The fields $W_{ij}$ converge locally in measure there to $W_*=W_{A_0,b_0}$ of (2) for $a_0$. On any open region where this limit is constant the convergence is locally uniform. For this last assertion at a wall the constant is to realize the limiting normal displacement of the wall.

As usual a local match on a compact set uses a slightly larger set for the partners, in both directions. We prove the claim over §§2–4.

### Trial arrays

There are complete, unit-separated trial arrays $Y$ with the same parity as any specified $p$, within $O(1/k)$ of the labels, having divided displacements converging in measure to $W_*$. In their interiors the total excess area of truncated Voronoi cells and the uncovered area are $O(1)$ on compact sets. Indeed the matrix of second derivatives of $V$ differs from that of the uniform square potential $\Psi$ by $O(\sqrt{1-a_0})$ uniformly on the square. For the missing part use the integral of inverse distance over a set of area $1-a_0$, and for the rest the factor $1/a_0$. Both Hessians are continuous. On the upper right quarter $\Psi_{xy}\le0$ by [SquareLift (13) and its proof](SquareLift.md), and the diagonal entries have a strictly positive minimum. Thus for $\delta$ sufficiently small
$$
   \partial_x(c-g)>c_1>0,\qquad \partial_y(c-g)<-c_1,\qquad
                   c>g\quad(x\ge .85y,\ x>0) .                   \tag{5}
$$
Here and below the coefficient functions without a varying parameter refer to $a_0$. The last assertion follows from (13) there by integration of the Hessian error from the corresponding reflection axes.

Use (2) with $A,b$ and replace $h$ by $(1/2-y)k/M$. The region with zero horizontal displacement has width the minimum of this affine function and the increasing solution of $c=g$. Thus the construction of SquareLift §4 applies. The horizontal, up-right and down-right projections $U$, $U+sV_{ij}$ and $U-sV_{ij}$ are nondecreasing in their respective directions. At ties use the mean of opposite generic infinitesimal translations as there. This also handles a top or bottom central site by taking the translations sufficiently horizontal. Only $O(k)$ elementary cells meet the curves or axes and there the side changes are $O(1/k)$. On all other cells the field is constant. This proves the area estimate, using continuity with bounded Lipschitz constant of the truncated cells near the six ideal neighbors.

If $b<0$ tends to zero, use $b=0$ first. Mix this field with the affine field $(2Ax,-2\gamma y)$ with weight $|b|/\gamma$ for a sufficiently small fixed $\gamma>0$. Its three projected increments are nonnegative by $A/M>s\gamma/k$ for large $k$. The top and bottom components have the required values after mixing, and the added $O(k^{-2})$ physical edge errors sum to $O(1)$.

Keeping the $n$ highest potential labels of $Y$ gives $d=O(1)$ in the notation of [OuterResonance](OuterResonance.md). Its §4 applies with endpoint corrections on each vertical wall for every second row, independently of parity at the other end. The difference between $m,h_*$ and $L$ is $O(1/k)$, and the physical $O(1/k)$ displacement adds $O(1)$ to the error in the summed potential. The cell spreading estimate is unchanged. Every optimizer therefore has $d=O(1)$.

### Which parts of the free-edge argument are used

By [BandWork §6](BandWork.md), on each exterior compact we have a partial match in one parity with bounded sum of squared **physical** errors and a bounded number of unmatched points and labels. Except at locally finitely many limiting locations we have the complete local match with bounded $W_{ij}$. This uses only the first part of that lemma's proof. The two period errors are $O(1/k)$, and the two target periods $(M,0),(0,2\alpha k)$ belong to the lattice also for odd $M$. Both mirrors preserve the parity. The separate estimates at a sparse wall use the alternate rows meeting that wall, independently on each side. In particular this step uses no full rows spanning between the mirrors. For the exceptional locations we use the compactness and replacement arguments of

* [RegisteredEdge, Proposition 3](https://github.com/RunxuanMa/dyadic-separation/blob/e495de485f021a85472fc70e892895e16a732e78/papers/bulk-jumps/proofs/RegisteredEdge.md),
* [BulkComparison §§3–4](https://github.com/RunxuanMa/dyadic-separation/blob/e495de485f021a85472fc70e892895e16a732e78/papers/bulk-jumps/proofs/BulkComparison.md),
* [BoundedScore §§4,6](https://github.com/RunxuanMa/dyadic-separation/blob/e495de485f021a85472fc70e892895e16a732e78/papers/bulk-jumps/proofs/BoundedScore.md) and [NoBubbles](https://github.com/RunxuanMa/dyadic-separation/blob/e495de485f021a85472fc70e892895e16a732e78/papers/bulk-jumps/proofs/NoBubbles.md).

We spell out the exact inequality needed and the changes of parameters. Extend the divided field by zero at unmatched labels, and let $w=(u,v)$ be its local weak $L^2$ limit. This bound follows by the mesh area $O(k^{-2})$ and the squared error bound. For small fixed $r>0$ let
$$
              H_r=(1-\chi((V-\tau)/r))(V-\tau)
$$
with $0\le\chi\le1$ smooth nonincreasing, one up to 1 and zero from 2 on. For any fixed finite set of exterior clusters of unmatched points with limiting positions $z_D$ and net deficits $q_D$, we have $q_D\ge0$ and
$$
    0\ \ge\ \int_{Q\setminus K}
                         \nabla H_r\cdot(W_*-w)
                  +\sum_D q_D H_r(z_D)-C\sqrt r .                 \tag{6}
$$

To verify (6), use $Y$ in the same parity, at the **same** side $L$. The inputs to the seam construction in RegisteredEdge are the weighted tube estimate (1) there, the exterior squared error with a single phase, and the $O(1/k)$ error of $Y$ near the hole. All hold here by [BoundaryStress (6)–(7)](BoundaryStress.md), the match just established and the trial construction. The shift of both origins is $O(1/k)$ in lower-left coordinates. It can equivalently be included in both displacement fields before the gluing. The scale there is $1/m\asymp 1/k$ and no use of a particular sign of $m-\alpha k$ is needed in the seam. Its defects in the comparison cost at most $C\eta$ with arbitrarily small fixed $\eta$. In more detail, retain the old edge layer, attach the exterior of the prescribed array and apply BulkComparison (5)–(9). The hypotheses for the exterior used there are unit separation, complete labels to $O(1/k)$ and $O(1)$ total interior cell error. The lost count $O(\eta k)+O_r(1)$ is restored at bounded physical depths, paying $O(\eta)+o(1)$ in potential. The term in the summed potential cut away from $H_r$ costs at most $C(\eta+r)+o(1)$. For the quadratic energy term those estimates give $-n\mathcal E(\nu)\le C(r+\eta^2)+o(1)$ for the empirical difference $\nu$. By the original bounded deficit and conditional negative definiteness, the resulting error in the score divided by $n$ is $O(\sqrt r+\eta)+o(1)$. There is no change of denominator here.

In the remaining term use $V_a,\tau_a$ before passing to the limit. Each divided displacement is multiplied by $1/(kL)$ and the asymptotic number of labels per unit area is $mk$, so the coefficient in (6) is one. The second-order errors are $o(1)$ by the squared error bound. Fixed clusters are obtained by grouping the unmatched entries at bounded physical distances and passing to a local limit. The plane, half-plane and corner tests in BoundedScore §4 give $q_D\ge0$ and recovery of the lattice after local relabeling when $q_D=0$. The test at the right corner may use the other parity, which is allowed there by the two corner tests. We make no comparison of different parities. Dropping unneeded nonnegative terms and letting $\eta\downarrow0$ proves (6). All uses of these estimates have a fixed positive limiting hole fraction.

## 3. The limiting traces and the linear problem

Write $P=u+sv$, $R=u-sv$, $B_0=sb_0$. In the exterior,
$$
        u\ \nearrow\ \text{right},\quad P\ \nearrow\ \text{up-right},
                  \quad R\ \nearrow\ \text{down-right}             \tag{7}
$$
along almost every segment in the three lattice directions. Indeed before eliminating the locally finite exceptions we already have strong local $L^1$ convergence off them. On each buffered patch with bounded divided displacement the argument of [BandWork §2](BandWork.md) gives $\sum|\Delta W|^2=O(k)$, hence the sum of the negative projected changes is $O(1)$ by separation. The three directions determine the symmetric gradient of the affine interpolant, giving local compactness as in BulkComparison §2. After normalization the negative directional derivatives tend to zero in total mass, giving (7). For almost all lines the exceptional locations are irrelevant.

In the upper right quarter exterior we have $u\le A_0$ by following a horizontal line to the right. For the discrete comparison use every second row, the ones with a label on that wall. Along any compact bundle of the segments avoiding exceptions the total negative error is bounded, so its row average tends to zero. The alternate rows have the same weak limit by the strong convergence, or by the summed squared changes. There is the reflected lower bound on the left. On a full strip near the top we have both bounds almost everywhere.

We give details of the upper horizontal-wall trace. Use transverse coordinate $r$ on that wall. The limits from inside are
$$
        p(r)=\lim_{y\uparrow1/2}P(r-h(y),y),\qquad
        q(r)=\lim_{y\uparrow1/2}(-R)(r+h(y),y).
$$
Use monotone representatives on almost all lines. They are locally bounded off finitely many exceptional endpoints. Then
$$
             p+q\le 2B_0,\qquad f=(p-q)/2\in[-A_0,A_0],
                         \qquad f\text{ nondecreasing}.            \tag{8}
$$
For the first inequality take pairs of rays with common top label. The sum at the label is at most $2sb$. On subintervals of the top avoiding exceptional points the per-step comparison error on a short ray is $O(1/k)$, so the summed error to a depth $d$ in unit coordinates is $O(d+1/k)$. Average over labels and depths in $[d,2d]$ against a nonnegative continuous function of $r$, then let $k\to\infty$ followed by $d\downarrow0$. These are precisely the two indicated traces, by strong local convergence, the lattice slope and monotone convergence on the limiting lines (bounded here). Similarly the difference divided by two is the weak trace of $u$ on horizontal slices. Indeed translating the tests by $\pm h(y)$ makes a vanishing error. The bound and monotonicity follow by testing on the top strip, including across exceptional endpoints since $u$ there is bounded by $A_0$ in absolute value. This proves (8).

Extend $f$ to the right by $f^{\rm ext}(r)=2A_0-f(1-r)$ for $r>1/2$. In the upper right quarter we get
$$
  P\le B_0+f^{\rm ext}(x+h(y)),\qquad
  -R\le B_0-f(x-h(y))\quad\text{where }g>c .                     \tag{9}
$$
The first ray goes up-right. If it hits the right wall use $P\le2A_0-R$ at reflection. The inequality along the resulting broken segment follows also directly by folding the discrete rays at their rightmost labels. In a compact bundle avoiding exceptions and corners the sum of all projection errors, one ray per transverse label, is $O(1)$, so vanishes in the mean. Passing to the limit on short terminal bands as for (8) proves the comparison. The folded portion stays far from the hole since $1/2-h(0)>.2$. The second ray goes up-left. Its derivative of $V$ is positive at the start by $g>c$ and remains so by convexity, hence it stays outside $K$. Neither comparison requires a value of the limiting field inside the hole. Reflection gives the other quarters.

Set $H=(g-c)_+/2$ and $F=g-H$. Use the identity
$$
                cu+sgv=(c-g)_+u+FP+H(-R).
$$
By (9) and the horizontal bound, the right side is at most
$$
             (c-g)_+A_0+gB_0+F f^{\rm ext}(x+h)-H f(x-h).         \tag{10}
$$
The pointwise gaps in this inequality are nonnegative. Maximizing the **integral** of the right side and its reflected version requires $f(r)=A_0\operatorname{sgn}r$ almost everywhere. We justify the assertion also with the cutoff in (6).

Let $\kappa$ be the derivative with respect to $V$ in $H_r$, temporarily using $r$ for the cutoff only. It is nonnegative, uniformly bounded and one except in the hole and its shrinking exterior band. Extend it by zero on $K$. Use $z$ for the positive transverse variable. Define $D(x,y)=\kappa(x,y) F(x,y)$ for $0<x<1/2$, $\kappa(-x,y)H(-x,y)$ for $-1/2<x<0$, and zero outside. The integrated deficit of the trace from the sign choice is
$$
 \int_0^{1/2}\omega(z)\,[\,2A_0-f(z)+f(-z)\,]\,dz,\qquad
 \omega(z)=\int_0^{1/2}\big[D(z-h,y)-D(-z-h,y)-D(1-z-h,y)\big]\,dy .
                                                                    \tag{11}
$$
This follows by changing variables as in [SquareLift §3](SquareLift.md). The bracket is nonnegative and nonincreasing.

For $0<z<.05$ all evaluations inside the square are away from $K$ and the cutoff, for sufficiently small $\delta,r$. Indeed for $y<.1$ we have $h>.23$, and the third term vanishes throughout. For $z<h$ use the decrease of $H$ in $x$ from (5). For $z\ge h$ use $F(x,y)\ge H(x,y)$ and the same decrease. There is strict inequality near $y=1/2$. Thus $\omega(z)>0$ there. On the whole interval $\omega$ tends in $L^1$ to the strictly positive weight of SquareLift (12) as $\delta,r\to0$. This follows from the Hessian estimate, the vanishing area of the removed band and translation in $z$. Consequently for $\delta,r$ small enough
$$
                     \int_0^z\omega>0\qquad(0<z\le1/2).
$$
For $z\ge .05$ this bound is uniform away from zero. This suffices in (11) by writing the decreasing bracket as a sum by layers of indicators of initial intervals. The result applies as well in the limit $r\downarrow0$ at fixed $a_0$.

## 4. Equality and orientation

For the sign choice, (10) is exactly $\nabla V\cdot W_*$ in the quarter. Thus the integral in (6) splits into two nonnegative trace deficits and the nonnegative integrated pointwise gaps in (10) with factor $\kappa$. Let $r\downarrow0$. The trace deficits converge by (11), and the pointwise gaps have nonnegative lower limits on exhaustion. Every gap vanishes. In particular the two top and bottom traces have their sign values, and every exterior cluster has zero deficit. Where $c>g$ we have $u=A_0$ and $P=A_0+B_0$. Where $c<g$ both projected bounds hold with equality. This gives (2) almost everywhere. The identity is also valid when $A_0=0$.

At any fixed small matching threshold each zero-deficit group recovers the lattice in the local limit. As in BoundedScore §6, any failure of two-sided matching at that threshold on an exterior compact would give a group contradicting this recovery. Thus one obtains the full local matching with maximum physical error $o(1)$ and bounded squared error (use a fixed small threshold and relabel only the bounded exceptional neighborhoods). NoBubbles, Lemma 1 improves this to $O(1/k)$. Its blowup has wall discrepancies $O(1/k)$, which disappear on the smaller blowup scale. The lemma's proof at a sparse wall uses only the rows reaching that wall and works for either local parity. Applying local compactness again and its constant-field argument (Corollary 2 there) gives both assertions of the claim. At a wall subtract the corresponding constant displacement before this last argument.

We record two useful facts about the separating curves. The increasing solution of $c=g$ is real analytic in the open exterior. Indeed the potential of the square is analytic in its interior by the side formulas, and the integral over the omitted set is analytic off it. The graph in the exterior is connected up to the top since both coordinates increase and $K$ is a sublevel set. Its tangent has slope $s$ only at isolated points. Otherwise by analyticity the exterior graph has constant slope $s$. This is impossible for all sufficiently small $\delta$. If there were such examples tending to the full square, on $.3<y<.4$ the uniform limit would have slope $s$ too, contrary to [CentralWork §1](CentralWork.md). At the straight interface $x=h(y)$ the other projected component $P$ tends locally uniformly to $A_0+B_0$ in the quarter exterior, including on the interface. As in that proof, squeeze along the up-right ray with constant limiting $P$ using points off both curves arbitrarily close on its two sides. The per-step error is $O(1/k)$ here. This argument applies throughout the open quarter.

## 5. A horizontal work identity

Use nonnegative equilibria at these optimizers, including possible self-stresses. With $G_i=\nabla_i S$ on the unit square choose the normalization
$$
        \gamma_n G_i/n^2+\sum_j l_{ij}(X_i-X_j)=\sum_\nu w_{i,\nu}\nu,
     \qquad t\sum_{i<j}l_{ij}=1,\qquad 0\le\gamma_n\le C'.          \tag{12}
$$
Here $X_i$ are physical positions and positive contact weights are used only at distance one. Write $B_x,B_y$ for the total right and top reactions. Opposite reactions are equal by translation invariance. Testing by unit positions gives
$$
                   B_x+B_y=1+\gamma_n S/n^2 .                     \tag{13}
$$
Take limits with $\gamma_n\to\gamma$. We will prove
$$
       2A_0\lim B_x=\gamma\int_Q\rho\,\nabla V\cdot W_{A_0,0}
                      \qquad(A_0>0).                              \tag{14}
$$
Of particular importance is removal of the vertical translation in $W_*$. Its jump on the central horizontal line would otherwise require a work estimate on that line.

For clarity, the ingredients of the argument near the hole are as follows. Write $d=X_j-X_i$ and let $\Sigma$ be a weak limit on $Q$ of
$$
               \Sigma_n=\sum_{i<j}l_{ij}d\otimes d\
                        \mathcal H^1\!\restriction[X_i/L,X_j/L].
$$
By [BoundaryStress](BoundaryStress.md) this tensor has no mass on $K$, is a nonnegative sum in the three lattice directions, has divergence $\gamma \rho\nabla V$ in the interior, and satisfies $\operatorname{tr}\Sigma(B_r)\le C r$. Also
$$
              B_x=\int d(\Sigma_n)_{xx}
                    +\gamma_n n^{-2}\sum_i (X_{i,x}/L)G_{i,x}.
$$
In particular at $\gamma=0$ we have $\lim B_x\ge1/4$. Coordinate force through a cut and individual contact weights are bounded by summing equilibrium, as in (5) there.

At any $z\in\partial K$ whose tangent is **not** a lattice direction,
$$
                     \operatorname{tr}\Sigma(B_r(z))=o(r)
                                \quad(r\downarrow0).              \tag{15}
$$
Indeed take any weak blowup, rescaling space by $1/r$ and mass by $1/r$. The ball estimate gives local compactness. The bounded divergence density makes the blowup divergence free, and it vanishes on the open inner half-plane. Three consecutive signed lattice rays point strictly into this half-plane. From every point all three enter it. Use the triangular test of [StressRatio §2](StressRatio.md) on both consecutive pairs. In coordinates along such a pair the vector obtained by contracting with their sum has nonnegative components, and zero divergence. Two increasing cutoffs from the base point and a decreasing cutoff with its change strictly inside the half-plane show that both measures are zero near the base point. Thus the blowup is zero, proving (15). The same conclusion on closed balls follows by doubling the radii.

### Away from the horizontal axis

On compact subsets of $Q\setminus(K\cup\{y=0\})$ the physical contact work satisfies
$$
              \frac1{2k}\sum l_{ij}|\Delta W|^2=o(1).             \tag{16}
$$
The local bounds in §2 dominate this measure by a constant times the trace measure in limits. In an open constant region use local uniform convergence. Any part of $\Sigma$ on a smooth interior curve must be tangential by testing its divergence as in [CentralWork §1](CentralWork.md), since the right side is a bounded density. Thus the increasing curve from §4 can contribute only at its isolated lattice tangencies, which have zero mass. The vertical axis also cannot contribute. At $x=h(y)$ the tangent is down-right. There $\Delta(U+sV_{ij})=o(1)$ by §4, and on contacts
$$
                d\cdot\Delta W=|\Delta W|^2/(2k)                  \tag{17}
$$
because the original and actual step lengths are one. For the tangent direction these two independent tests give $\Delta W=o(1)$. One can apply the argument on any converging sequence of such edges. The reflections give the other quadrants. At the outer walls and off the finitely many ends of dividing curves the constant regions and §2 apply up to the wall. This proves (16).

### A test field on the whole square

We give its construction to avoid an assumption on contact directions or displacement accuracy arbitrarily near the hole. Write $D=W_{A_0,0}$ for the limiting horizontal test field on the whole square, temporarily extended into the hole by (2). Its only discontinuities lie on the four reflected wedge boundaries, including their endpoints. In the central strip it is constant on each wing. Its nonconstant interfaces meet $\partial K$ at four points with normals parallel to $(1,\pm s)$, up to sign, since there $c=g$. The straight parts $x=h(y)$ stay far from the hole. These four points satisfy (15). The two tips of $K$ on $y=0$ do as well.

Fix small $r>0$. Choose a smooth field $D_r$ agreeing with $D$ at distance more than $r$ from the interfaces, with $|D_r|\le C,\ |\nabla D_r|\le C/r$, by convolution of the continued formula. We will use $D_r$ only near $K$. In the layer of thickness $3r$ about $\partial K$, all its possible variation is in $O(r)$ balls at the four specified points. Indeed the increasing curve meets the strictly decreasing first-quadrant arc transversely. Choose a fixed small $\eta>0$ so that at $|y|\le3\eta$ the entire exterior and a small neighborhood of its closure have $D=(A_0\operatorname{sgn}x,0)$, away from the interior of $K$. This follows from (5) and the positive inradius. Decrease $r$ relative to $\eta$.

Use the following values at physical sites divided by $L$.

* In $K$ and up to distance $r$ outside it use $D_r$.
* At distance $\ge2r$ outside and $|y|\ge2\eta$ use $W_{ij}-(0,b\operatorname{sgn}y)$.
* At $|y|\le\eta$ on the exterior away from the hole use $(A_0\operatorname{sgn}x,0)$. Interpolate to the preceding rule with a smooth cutoff on $\eta\le |y|\le2\eta$. On the layer of distances $[r,2r]$ from $K$ interpolate the exterior rule with $D_r$ by a cutoff of derivative $O(1/r)$.

These cutoffs can be taken in actual coordinates and the reference displacements in the indicated matching. Denote the test by $Z_i'$. The wall term in (12) against $Z_i'$ is $2A_0 B_x+o(1)$, since a site on a wall has the corresponding reference label there, and at a horizontal wall the normal divided displacement is exactly $\pm b$. On a vertical wall the analogous value is $\pm A$. The body term converges as $k\to\infty$ followed by $r\downarrow0$ to the right side of (14). Use the uniform convergence of $G_i/n$ to the potential gradient at the site, by [ContactFlow §2](../square/ContactFlow.md), and the exterior empirical convergence. For fixed $r$, in the exterior transition the divided fields are bounded and converge in measure. The limiting field on the layer is bounded independently of $r$. No mass of the limiting density lies in $K$.

For the contact term, the part with increments of $W$ is $o(1)$ by (16)–(17) for fixed $r,\eta$. The interpolation at $\eta$ costs $o(1)$ by constant-field convergence in that band. For the remaining cutoff and $D_r$ gradients, inside $K$ the limiting trace is zero. On the layer outside $K$ the test values agree up to $o(1)$ locally uniformly except within the indicated $O(r)$ balls. On those balls in the layer the limiting **supremum** of the divided fields is bounded independently of $r$. To check this last detail, at any point of the compact layer near a curved interface use four short rays in two independent pairs of opposite lattice directions, neither parallel to the tangent. Their endpoints can be chosen in open constant regions. For fixed $r$ the per-step projection error is at most $C_r/k$. Choose the limiting ray lengths arbitrarily small, keeping $C_r$ fixed. The two-sided tests on any sequence of approaching sites bound both projections by the largest norms of the two constants. The same bound follows off the interface. Compactness proves the asserted supremum bound. Therefore the limsup of the remaining cost is at most $C/r$ times the trace of the enlarged balls, tending to zero by (15). This argument also covers edges crossing the layer boundaries by enlarging the relevant sets before taking weak limits. It proves (14).

**Consequences.** If $A_0>0$, no sequence (12) can have $\gamma=0$, by $\lim B_x\ge1/4$. Gordan's alternative gives a motion strictly opening every contact and directed strictly inward at active walls, since a dependence on wall normals alone is impossible. This proves the second assertion, including the stated approach to $b=0$ from below.

For the remaining case $A_0=0,\ A,b\ge0$ we necessarily have $b_0>0$ since $|M^2-3k^2|\ge1$. The constant fields on the two half squares are $(0,\pm b_0)$. Apply the central-band proof of [SlitWork](https://github.com/RunxuanMa/dyadic-separation/blob/e495de485f021a85472fc70e892895e16a732e78/papers/bulk-jumps/proofs/SlitWork.md) to any self-stress with positive vertical reaction. Here are the changes to its hypotheses. Translate to lower-left labels, including the shift $(A,b)$ of the divided displacement, and divide it by $k(L-h_*)=2b$. Its limits below and above are now $(0,0),(0,1)$ and its step scale is $L-h_*\asymp1/k$. In fact $L-m=o(1/k)$ is enough in that proof. On reflecting the right wing the horizontal translation tends to zero and is exactly compensated by using the adjacent wall as origin. The local bound, the central opening in the occupied set, the crystal identification and the complete match used in §§2–3 there all hold by the claim and the same bounded deficit. In particular the local stress bound with **only** the vertical reaction normalized uses the empty central disk and the horizontal test vanishing on the adjacent wall, and no assumption on the horizontal reaction. The two tail calculations there are independent of the parity of the opposite wall. They take one wing at a time and use just the scale, its product with $m$ bounded, and the two displayed limits. They imply zero vertical reaction, a contradiction. Equivalently the calculation in §6 below applies with zero body and the local normalization of SlitWork §2, for which the limiting tensor is zero on entire tip neighborhoods.

A rigid subconfiguration would give a self-stress positive on all of its active constraints, extended by zero elsewhere. Its vertical reaction is positive, since contacts and walls with only horizontal normals cannot positively span the velocity space. The absence of such a subconfiguration gives approximation by strictly greater spacings by [the deletion criterion](../square/FrontLock.md#4-为什么能严格增距). This proves the first assertion of Theorem 1. At this edge a horizontal self-stress by itself does not suffice to conclude a jump.

## 6. The vertical reaction with a body force

For $b_0>0$ we now show
$$
             \lim B_y=\gamma\int_{y>0}\rho\,\partial_y V             \tag{18}
$$
under (12). In contrast to the self-stress application, the limiting stress need not vanish near the tips. We include the details that prevent a flow through a region of vanishing width near either tip.

In the central strip each wing is between the adjacent wall and the hole. Work first on the left. Use the limiting left tip $z$. Choose a small fixed $r>0$ and a vertical cut at horizontal distance in $[3r,4r]$ to the left of $z$. Use top and bottom cuts at heights whose absolute values are in $[r/10,r/5]$. Reflect on the right wing. The two heights are common to the two wings. We can take cuts between label columns and between label rows such that

1. the total load crossing either vertical cut in the band, including its immediate neighboring rows, tends to zero;
2. at either horizontal cut the amount of vertical force passing between the two wings and thus omitted by the two rectangles tends to zero.

Here and below the limits mean $k\to\infty$ and then $r\downarrow0$, or an equivalent diagonal choice. For the first bound average cuts over the indicated columns. Each contact contributes to at most two cuts, and the bound is $C/r$ times the trace in the $6r$ tip ball. For the second average over the indicated heights. The neglected edges meet enlarged tip balls or $K$, since away from the tip balls the intervening portion is inside the hole for small $r$ by smoothness and symmetry. Use (15) and $\operatorname{tr}\Sigma(K)=0$ with closed sets. When crossing between labeled and unlabeled portions use the actual horizontal lines midway between the ideal rows. This agrees with label ordering on all fixed exterior compact sets for large $k$. These estimates hold first for the largest possible omitted middle portion, so the selections are compatible. Take $kr\to\infty$.

Subtract the left limiting horizontal displacement and center the vertical displacement at its lower limit. More precisely use the local field
$$
               (\tilde U,\tilde V)=((U+A)/(2b),(V_{ij}+b)/(2b)),
                  \qquad \lambda=2b/k .
$$
Its horizontal component vanishes at active left wall sites. The limits at the lower and upper cuts are $(0,0),(0,1)$, uniformly also in the horizontal direction from wall to cut and in a fixed buffer for each fixed $r$. Use §4 and the choice of the narrow central strip. The corresponding claims on the right follow by reflection. The total norm of the bodies in the band is $O(r+1/k)$ by separation. Each row gap has bounded total diagonal load, since vertical force across every horizontal cut is bounded. Bounds on vertical force here use the whole square.

The local fields in these rectangles have a bound independent of $r$ in the successive limits. Near the side wall use the original compact bound. Elsewhere the possible problem is a sequence approaching the tip as $r\downarrow0$. For **fixed** $r$ and a limit point on the center line of the exterior rectangle, follow both upward and both downward diagonal rays to small fixed distances inside the two constant regions. For a ray of length $h$ in unit coordinates the accumulated projection error is $O_r(h)$ by (17) or the inequality from separation. Send $h$ to zero at fixed $r$. This bounds the two independent projections by constants independent of $r$. Off the center line use the uniform convergence. This proves the bound by subsequences. Consequently, away from an $O(r)$ strip next to the wall, for every vertex of the rectangle both upward and both downward diagonals can be followed to the cuts at cost $O(r)+o(1)$ per ray in projection. The right buffer of the left wing can be extended by $r$ for this calculation. Thus
$$
             |\tilde U|/s-o(1)\le\tilde V
                         \le1-|\tilde U|/s+o(1).                  \tag{19}
$$
All errors below are uniform in the cuts and columns used, with the successive limits above.

Here is the tail argument, including the needed constants. Let $I'$ be the last column of the left rectangle, numbering from zero at the wall in half-step units. For $0\le i<I'$ sum (12) over the part with columns $i+1,\ldots,I'$. Let $Q_i$ be the sum of the horizontal components of the horizontal-step forces crossing the left cut, $c_i$ the sum of diagonal loads there, and $A_i^\pm$ the vertical components through the two end rows, all as nonnegative magnitudes. Count edges crossing an end row only there. On the upper and lower ports all edges are diagonal, with absolute horizontal to vertical ratio $1/s+O(1/k)$. The right port costs $o(1)$, and
$$
 \sum c_i=O(kr+1),\qquad
 0\le Q_i\le(A_i^++A_i^-)/s+o(1)\le C,\qquad
 |A_i^+-A_i^-|\le C(c_i+\lambda Q_i)+o(1).                       \tag{20}
$$
In the upper bound for $Q_i$ the incident diagonal horizontal components at the left port have the same sign as the horizontal ones.

Write $D_j$ for $\lambda/2$ times $\sum l|\Delta(\tilde U,\tilde V)|^2$ on horizontal contacts internal to columns $j,\ldots,I'$ of this rectangle. Put
$$
             T_i=\sum_{\text{left horizontal port}} l d_x
                                              \tilde U_{\rm right}
$$
orienting these edges to the right. Test the tail equilibrium by the field $(\tilde U,\tilde V)$. Internal diagonal work is $O(\lambda(kr+1))=o(1)$, body work is $o(1)$, and the top and bottom values give
$$
       D_{i+1}=A_i^+-T_i+O(c_i)+o(1),\qquad
       (s/2)Q_i-T_i\le D_{i+1}+C c_i+o(1).                        \tag{21}
$$
For a horizontal contact in the range of (19), $\Delta\tilde U=O(\lambda)$ by unit length. Thus $|\Delta\tilde V|\le 1-2|\tilde U_{\rm right}|/s+o(1)$. In particular
$$
      |\Delta(\tilde U,\tilde V)|^2
              \le C d_x(s/2-\tilde U_{\rm right})+o(1).
$$
Equivalently one can use the positive part here, since every negative part is $o(1)$. Summing on that port, which includes all horizontal steps starting at $i$, gives
$$
               D_i-D_{i+1}\le C\lambda(D_{i+1}+c_i+o(1)).
$$
Iterate backwards from $D_{I'}=0$. Since $(1+C\lambda)^{2m}$ stays bounded, (20) makes the result $o(1)$. The remaining $O(rk+1)$ columns at the wall cost $O(\lambda)$ each by boundedness and the cut estimate. Thus $D_0=o(1)$. Testing the entire left rectangle now gives $o(1)$ transmitted vertical force at its top because the left wall term is zero. The reflected calculation gives the same on the right. The omitted part also transmits $o(1)$. Summing vertical equilibrium above the top cut and using the convergence of the body forces gives (18).

## 7. Pressure and the location of folds

At a regular spacing take a differentiable optimal branch and a nonnegative multiplier system for the fixed-spacing maximum. With $A$ bounded below and $b\ge0$, strict opening was proved in §5, so the ordinary multiplier rule applies. The multipliers for unit-square contact distances have sum $-F'_n(t)$ by differentiating the active equalities (or testing stationarity by the branch derivative). The normalized pressure $p_n=-tF'_n(t)/n^2$ is bounded below by a strictly positive constant. Indeed if $p_n\to0$, divide the forces by $n^2$ and test against a smooth vector field supported in an interior ball in the exterior with nonzero limiting mean work against $\rho\nabla V$. The contact term is bounded by the Lipschitz constant times $p_n$, the wall term vanishes, and the body term has nonzero limit.

Use (12) with $\gamma_n=1/p_n$. By (14) the pressures are bounded above as well, including on sequences with $b\to0$. For $A,b$ both bounded below, (14), (18) and (13) give
$$
     1=\gamma\left[\frac12\int_Q\rho\,\nabla V
                  \cdot(W_{1,0}+W_{0,1})-\frac12\mathcal E(\rho)\right].
$$
The two fields sum to $W_{1,1}$. This proves (4). One-sided versions follow by piecewise semialgebraic regularity and continuity, taking nearby regular points in slightly enlarged compact intervals. Continuity in $a$ of (3) follows by convergence of the continuous optima and gradients and the zero-area dividing curves. In particular the result controls even arbitrarily short subintervals by integrating a uniform slope estimate.

For a comparison with the macroscopic normalized pressure $p_{\rm mac}=2(\mathcal E(\rho)-\tau)$ in [ContactFlow](../square/ContactFlow.md), use
$$
            \Pi=(V-\tau)_+/a_0,\qquad
            D=\int_{-1/2}^{1/2}\Pi(0,y)\,dy .
$$
Integrating the derivatives of $\Pi$ in each coordinate, and using $\int_Q(x,y)\cdot\nabla\Pi=\mathcal E(\rho)/2$, gives
$$
        p_{\rm mac}-P(a_0)=2D-
                    \tfrac12\int_{\rm wedges}\rho\,
                                  (|\partial_y V|/s-|\partial_x V|).
                                                                    \tag{22}
$$
The wedges are those of the first case in (2) and its reflections. For $a_0=1$, $D\ge1.29/24$ by SquareLift (13), and the subtracted quantity is at most $2\int_0^{1/2}.8y\,(1.023y)\,dy<.069$. Thus, reducing $\delta$ once more, we have $p_{\rm mac}-P(a_0)>.03$ throughout the range. Positivity of $P$ also follows directly since each field replacing $(\operatorname{sgn}x,\operatorname{sgn}y)$ in (3) only improves its dot product, and $\int\rho\,\nabla V\cdot(x,y)=\mathcal E(\rho)/2$ with both coordinate magnitudes strictly below $1/2$ almost everywhere.

In particular these regular windows cannot carry a full-band supporting slope in an interior compact range, by the uniform limit of supporting slopes in [PhaseRigidity](PhaseRigidity.md). More directly, choose regular points inside them. Between such a point and some point at logarithmic spacing distance $O(n^{-1/2})$ to its right there must be a genuine jump or a continuous downward fold. To see this, use the uniform $O(n^{-1/2})$ error for the macroscopic value divided by $n^2$, from [PopulationThreshold](../square/PopulationThreshold.md) or the grid comparison. On an interval of logarithmic length $C_1 n^{-1/2}$ the corresponding macroscopic decline per logarithmic length exceeds $P(a_0)+.02$ for large $n$. Choose $C_1$ large enough that the uniform value errors cost less than $.01$ per such length. Without a jump or downward fold the function is convex on that interval in the original spacing by [Paper II](../polytopes/SeparationPolytopes.pdf). Its decline per logarithmic length is then at most $P(a_0)+o(1)$ by its initial derivative, a contradiction. The same argument gives a fixed positive lower bound on the intervening normalized slope loss if there is no jump or vertical fold, by adding all finite downward changes.

The result separates part of the true smooth behavior from the faster losses. It gives no count of jumps in the intervening compressed windows. In particular it does not establish an upper bound on $J(n)$ on any infinite sequence.
