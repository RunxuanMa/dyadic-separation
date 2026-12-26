# The sharp surface term for a square with a central hole

Write $s=\sqrt3$, $\alpha=s/2$, $Q=[-1/2,1/2]^2$. For $0<a\le1$ let $\rho_a$ maximize
$$
 \mathcal E(\rho)=\iint |x-y|\rho(x)\rho(y)\,dx\,dy
 \qquad (0\le\rho\le1/a,\ \int_Q\rho=1).
$$
Write $V_a(x)=\int_Q|x-y|\rho_a(y)\,dy$, and choose $\tau_a$ so that
$H_a=\{V_a>\tau_a\}$ has area $a$ (take $\tau_1=V_1(0)$). Put
$$
 f_a=(V_a-\tau_a)_+,\qquad h=f_1,\qquad B_a=\int_W f_a
$$
for any side $W$ of $Q$. These are the continuous quantities of [PopulationThreshold](../square/PopulationThreshold.md). All constants below are absolute unless a dependence is indicated.

**Theorem 1.** For some $\delta>0$, uniformly in $1-\delta\le a\le1$ and all finite sets $Y$ of mutual distances at least one in $\ell Q$, one has
$$
 \sum_{z\in Y} f_a(z/\ell)
 \ \le\ \frac{\ell^2}{\alpha}\int_Q f_a+
                   (1+1/s)\ell B_a+C-c\mathcal D,\qquad c>0.         \tag{1}
$$
The defect $\mathcal D\ge0$, defined in §6, controls all of the following.

* Add points arbitrarily up to saturation and use the clipped Voronoi construction below. For each added site $z$ charge $f_a(z/\ell)$. For each interior triangle $T$ charge $f_a(z_T/\ell)\max_{e\subset T}(|e|-1)$, with $z_T$ its barycenter. The sum is at most $\mathcal D$ up to a constant factor.
* In a fixed neighborhood of the four walls the weights are bounded below. After one interchange of axes if needed, the horizontal walls have dense chains and the vertical walls staggered chains in the sense of [SquareSurface, §5](../square/SquareSurface.md), with $O(1+\mathcal D)$ exceptional length and total error $O(1+\mathcal D)$.
* In particular, for bounded defect,
$$
 \operatorname{dist}(2\ell,\mathbb Z)+\operatorname{dist}(2\ell,s\mathbb Z)
                 =O(\ell^{-1}).
$$
See [OuterResonance](OuterResonance.md) for this consequence, the sharpness of (1), and its application to $F_n$ at many spacings for **each** sufficiently large $n$.

Here $a$ is free, independently of $|Y|$. In the application $a=\alpha n/\ell^2$. Even an empty region containing a fixed positive fraction of the entire area is allowed. The estimate involves the weight of **every** defect. Merely summing the unweighted square estimate over subdomains would change the surface coefficient.

We use two different arguments. The leading order estimate detects changes in lattice orientation by a family of directed edge weights. Its strictness selects a common orientation. A second argument, supported just near the vertical walls, cancels the first order error from variations of this orientation and gives the bounded remainder.

## 1. Weights and counting

We record the analytic properties needed uniformly as $a\uparrow1$. By compactness and conditional negative definiteness of the distance kernel one may take an optimizer invariant under all square symmetries. The first variation and strict convexity of $V_a$ give $\rho_a=\mathbf1_{H_a}/a$ up to null sets, as in [PopulationThreshold §§1–2](../square/PopulationThreshold.md). In particular $\|\rho_a-1\|_1\to0$. The potential is uniformly strongly convex on $Q$, with uniformly bounded continuous second derivatives. For the upper bound, its Hessian is given by integrating the Hessian of distance, bounded in norm by $|x-y|^{-1}$. Truncation at a small radius justifies the differentiation and continuity by uniform integrability. A strip of sufficiently small fixed width about any line carries at most half the mass. Off that strip the directional second derivative along the line has a uniform positive lower bound at points of the line in $Q$. Thus $V_a$ has its minimum at zero, and rises on each ray at a rate between $c|x|$ and $C|x|$. In particular $\tau_a\to V_1(0)$ and $f_a\to h$ uniformly. For small fixed $\delta$ the closed hole $K_a=Q\setminus H_a$ lies in $B(0,1/10)$ and is convex. Off the hole,
$$
 f_a(x)\ge c\,\operatorname{dist}(x,K_a)^2 .
$$
Indeed on the segment from a nearest point of $K_a$ the outward first derivative is nonnegative, and strong convexity applies. In a fixed neighborhood of the boundary $f_a$ is bounded away from zero and has uniformly bounded $C^2$ norm.

Use scaled tests $f(z/\ell)$, abbreviated $f(z)$ when the argument is a site, midpoint or barycenter in the large square. Write $Y'$ for any saturated completion. An arbitrarily small enlargement of the four walls makes corners and wall cuts generic while preserving covering radius less than one, as in [SquareSurface §1](../square/SquareSurface.md). We use an enlargement and translation of size at most $\ell^{-4}$ and re-center the square, using its new side as $\ell$. The resulting changes in the two sides of the counting comparison, including all site weights, are $o(1)$ by Lipschitz continuity and $|Y'|=O(\ell^2)$. The defect can be computed in this perturbed square.

Use the interior triangles, wall switches and clockwise directions of [WallFlux §4](../square/WallFlux.md). Write $m_e$ for the midpoint of a switch edge, $u,v$ for its two wall depths, $y$ for the tangential increment, and
$$
 w_e=1-2y(u+v)/s,\qquad
 d_T=4|T|/s-1,\qquad \eta_T=\max_{e\subset T}(|e|-1).
$$
The switch increments belong to $[1/2,2]$, and $u,v\le1$. The triangles have sides in $[1,2]$, circumradius less than one, disjoint interiors and $d_T\ge0$. For $f=f_a$ we have
$$
\begin{split}
 2\sum_{Y'} f-\frac{4\ell^2}{s}\int_Q f
   &= \sum_{e\ {\rm wall}} w_e f(m_e)-\sum_T d_T f(z_T)+R,\\
 |R|&\le C_\varepsilon+\varepsilon\sum_T\eta_T f(z_T)
                   \quad\text{for every }\varepsilon>0.           \tag{2}
\end{split}
$$

To prove this, sum the turning angles of each clipped convex Voronoi cell multiplied by the weight of its site and divided by $\pi$. At an interior vertex the angles contributed by the incident sites are the angles of the dual cyclic polygon, split by its triangulation. At a wall switch the two turns sum to $\pi$ and the weighted contribution is $f(m_e)+O(1/\ell)$. The four corners contribute $O(1)$. This counts $2\sum_{Y'} f$. In each triangle replace the average with coefficients equal to its angles divided by $\pi$ by the integral average of $f$. Away from the boundary of $K_a$ the error is
$$
 O\big(\ell^{-2}+\eta_T|\nabla V_a(z_T/\ell)|/\ell\big)
$$
on the positive side and zero in the hole, by the barycenter formula and angle errors $O(\eta_T)$. Triangles within large-square distance $R_0\ge 3$ of the boundary of the hole number $O_{R_0}(\ell+1)$ by convex perimeter and disjointness. Their errors are $O(1/\ell)$ each. On the remaining positive triangles,
$$
 \frac{|\nabla V_a(x)|}{\ell f_a(x)}\le \frac{C}{R_0}
 \quad\text{when }\operatorname{dist}(x,K_a)\ge R_0/\ell.
$$
For this estimate use the outward normal segment of length $r$ from a nearest boundary point $p$. For a nontrivial hole its normal is parallel to $\nabla V_a(p)$, so $f_a(x)\ge |\nabla V_a(p)|r+c r^2$ and $|\nabla V_a(x)|\le|\nabla V_a(p)|+Cr$. For the point hole the gradient at zero vanishes. This proves the claimed small coefficient upon choosing $R_0$. Replacing $d_T$ times the integral average by $d_T f(z_T)$ obeys the same bound since $d_T\le C\eta_T$.

Finally the triangle areas, wall trapezoids of areas $y(u+v)/2$ and corner rectangles sum to the square also when integrated against $f$. Their oriented boundaries cancel to give the outer boundary as in [WallFlux (7)](../square/WallFlux.md), hence the identity by Green's formula or winding numbers. On each trapezoid one can use $f(m_e)$ with $O(1/\ell)$ error. This gives (2).

As in [SquareSurface (3)](../square/SquareSurface.md),
$$
 \sum_T f(z_T)\eta_T \le C\left(\ell+\sum_T f(z_T)d_T\right).      \tag{3}
$$
Near the unit equilateral triangle use the positive area derivatives. Near the shape $(1,1,s)$ charge a neighboring triangle with $d>0.49$ across the longest edge or a wall switch. For adjacent triangles the weights differ by $O(1/\ell)$, costing at most $O(\ell)$ in total. On the other shapes use compactness.

We can restrict the proof of (1) to sequences $\ell\to\infty,\ a\to1$, with loss from the first two terms on the right at most $O(\ell)$. By (2)–(3) and the $O(\ell)$ switches,
$$
 \sum_{Y'\setminus Y}f+\sum_T f(z_T)(\eta_T+d_T)=O(\ell),\qquad R=o(\ell).
                                                                    \tag{4}
$$
In §6 we justify the uniform constants and the removal of the restriction.

## 2. Two kinds of edge weight

For a unit edge $e=(\cos\theta,\sin\theta)$ the odd directed edge weights used here have the form
$$
             g(e)=V_g(\theta)\cdot e
$$
where $V_g$ is smooth and $\pi/3$ periodic. For an orthogonal transformation $R$ we may use $g(R^{-1}e)$, with the corresponding transformation of the vector. Put
$$
          p(\theta)=(6/\pi)\operatorname{dist}(\theta,(\pi/3)\mathbb Z).
$$
It runs from zero at the horizontal orientation to one at the vertical orientation. Write $\gamma_g(T)=\sum_{e\subset\partial T}g(e)$, with clockwise edge vectors.

We use the following [integer certificate](WeightedCertificate.md).

1. A family of smooth interior weights satisfies $|\gamma_g(T)|\le d_T$. For every pair of orientations at circular distance $r\le\pi/6$ modulo $\pi/3$, and every unit vector $v$,
$$
 \sup_g |(V_g(\theta_1)-V_g(\theta_2))\cdot v|
                      \ \ge\ .598\,(6/\pi)r .                    \tag{5}
$$
The derivative version at $r=0$ holds as well, with the right hand side divided by $r$. The family is obtained by dividing two weights by constants and rotating them.
2. For the left wall there is a smooth weight $g$ with
$$
 \begin{split}
 |\gamma_g(T)|&\le .92d_T+.012 b_T,\\
 C_e&=y/s-w_e+g(e)\ge0,\\
 (V_g)_y(\theta)&\le (1-1/s)p(\theta)\quad(0\le\theta\le\pi/6).
 \end{split}                                                     \tag{6}
$$
The last inequality is strict in the open interval. Here $b_T=1$ if the longest side has length at least $8/5$ and the cosine of its opposite angle is at most $-1/3$, and is zero otherwise. The edge $e$ in the wall test goes upwards. Reflecting the normal component of the argument gives another admissible weight and the last comparison on $[-\pi/6,0]$.

The wall charge in (6) exceeds $.012$ by a uniform positive amount whenever $|e|\ge8/5$ and $u+v\ge y/3$. An exceptional triangle with $b_T=1$ either has a neighbor with $b=0,\ d>.49$ across that side or the side is such a wall switch. This follows from the empty circle condition and the position of the circumcenter as in [WallFlux §§2–3](../square/WallFlux.md). A neighbor can pay at most three times and $3\cdot .012<.075\cdot .49$. On every wall let $\beta_e=.012$ for a paying switch and zero otherwise. On the wall in question set $\bar C_e=C_e-\beta_e\ge0$. The rotated tests apply at the other walls, with the clockwise tangent taking the role of the upward direction.

## 3. Interior orientations and wall traces

All weak limits in this section are along subsequences. Use scaled coordinates on $Q$. Let $\mu$ and $\zeta$ on the closed square be weak limits of
$$
 \ell^{-1}\sum_T d_T f(z_T)\delta_{z_T/\ell},
 \qquad
 \ell^{-1}\sum_{z\in Y'\setminus Y} f(z)\delta_{z/\ell}.
$$
They are finite by (4). On the punctured closed square define $\mu_0=\mu/h$. This is the local limit of the same triangle measures without the weight $f$. Let $\sigma$ denote the limit of $\ell^{-1}\sum w_e\delta_{m_e/\ell}$ on the boundary. Use $\beta$, $W_g$ and $\bar C_g$ for the analogous wall measures with weights $\beta_e,g(e),\bar C_e$. All these boundary measures have bounded densities relative to arclength, by the tangential increments. The measure with weights $y$ is arclength itself.

On each triangle take the orientation $\xi_T=\exp(6i\theta_T)$ of any one of its edges. The difference across a common side is $O(\eta_T+\eta_{T'})$. Extend this function by a fixed unit value on the uncovered part. Its variation is locally bounded in the open square away from zero and also bounded up to the walls away from zero. Indeed scaled edges have length at most $2/\ell$, (4) bounds the local sums of the $\eta_T$ by $O(\ell)$, and the only free sides are wall switches. The uncovered area is $O(1/\ell)$ in the scaled square. By BV compactness there is a local $L^1$ limit $\xi$ on the punctured square with values in the unit circle. Write $\theta$ for its angle divided by six, **modulo** $\pi/3$. No choice of a global lift is made. We use BV compactness, traces, the Gauss–Green formula and the chain rule as in [Ambrosio, Fusco and Pallara, chapter 3](https://doi.org/10.1093/oso/9780198502456.003.0003) and [Ambrosio and Dal Maso](https://doi.org/10.1090/S0002-9939-1990-0969514-3).

On the punctured closed square let $\Gamma_g$ be the local limit of $\ell^{-1}\sum_T\gamma_g(T)\delta_{z_T/\ell}$. In the open square and on the sides it satisfies, respectively,
$$
 \Gamma_g=-\operatorname{curl} V_g(\theta),\qquad
 \Gamma_g|_{\partial Q}=W_g-V_g(\theta^{\rm tr})\cdot\tau\,ds .   \tag{7}
$$
Here $\tau$ is the clockwise tangent and $\theta^{\rm tr}$ denotes the orientation of the inner trace. To see the signs, test with a smooth function $l$ vanishing near zero. The sum with edge midpoint values $l_e$ cancels on internal edges. The difference between that sum and the one frozen at barycenters, divided by $\ell$, tends to
$$
              \int_Q\big((V_g)_x l_y-(V_g)_y l_x\big).
$$
In this formula subscripts on $V_g$ denote components. Indeed on each triangle replace $g(e)$ by $V_g(\theta_T)\cdot e$ with error $O(\eta_T)$, multiplied by $l_e-l_T=O(1/\ell)$. Using exact edge averages of $l$ instead of midpoint values costs $O(\ell^{-2})$ per side. The remaining formula is Green's theorem for a constant vector on each triangle. Integration by parts gives (7), including its boundary term. It suffices to take a countable dense set of rotations in (5), together with the finitely many other weights used below, so all measure comparisons hold on a common subsequence.

For the interior weights $|\Gamma_g|\le\mu_0$. In the open punctured square this gives
$$
                     .598\, |D p(\theta)|\le\mu_0.               \tag{8}
$$
Here are details of the chain rule step. On the diffuse part $D\xi$ is tangent to the circle by $|\xi|^2=1$. Relative to its diffuse total variation, write the derivative as $i\xi\otimes v$ for a unit vector $v$. The curl densities are projections of $V'_g(\theta)/6$ on the unit tangent perpendicular to $v$, up to sign. Domination of all these measures by $\mu_0$ and (5) give density at least $.598/\pi$ relative to the diffuse variation of $\xi$. On the jump set use the projections of the trace differences on the jump tangent, again by the BV chain rule. Their supremum is at least $.598(6/\pi)r$ per unit length. These assertions follow by Lebesgue decomposition relative to the diffuse and jump parts, which are mutually singular. To apply the estimates to the ramp, smooth $p$ periodically with nonnegative approximate identities. The slopes are bounded by $6/\pi$ and the trace differences by $(6/\pi)r$. Applying the smooth chain rule locally on the circle (or by smooth extension from the circle), followed by lower semicontinuity of variation on open subsets, proves (8). This also treats the two corners of the ramp.

For a wall weight (6), paying the exceptional triangles gives
$$
                    |\Gamma_g|\le .995\,\mu_0+\beta .              \tag{9}
$$
For weak measure comparisons the transfers to a neighboring barycenter or an edge midpoint cost $o(1)$ after division by $\ell$, since on each compact set in question there are $O(\ell)$ exceptional triangles by (4). Thus (7) and
$\sigma=(1/s)\,ds+W_g-\beta-\bar C_g$ give on the left wall
$$
 \sigma-\mu_0|_W
   \le [1/s+(V_g)_y(\theta^{\rm tr})]\,ds
               -.005\,\mu_0|_W-\bar C_g .                         \tag{10}
$$
The two signs in (6) allow the smaller upper bound pointwise as a measure inequality. Consequently we may replace the bracket by $1/s+(1-1/s)p$ on the two vertical sides and by $1/s+(1-1/s)(1-p)$ on the horizontal ones. These replacements are strict at intermediate orientations. The traces of the corresponding ramp are denoted by the same letter $p$. Possible corner masses of $\mu_0$ can be left on the loss side, since $\sigma$ has none.

## 4. Transport between adjacent walls

There is a continuous, piecewise smooth stream function $\phi$ with
$$
 |\nabla\phi|\le\sqrt2\,h,\qquad
 (\phi_y,-\phi_x)\cdot\nu=
 \begin{cases}h&\text{vertical sides},\\-h&\text{horizontal sides},\end{cases}      \tag{11}
$$
where $\nu$ is the outward normal. Take
$$
 \phi(x,y)=\operatorname{sgn}(x)\int_0^y h(x,t)\,dt
                  \quad (|x|\ge |y|)
$$
and interchange $x,y$ on the other sectors. Symmetry gives agreement at the diagonals. It suffices to show
$$
 0\le \int_0^y h_x(x,t)\,dt\le h(x,y) \qquad(0\le y\le x\le1/2).
$$
The first inequality follows from convexity and reflection symmetry. The difference of right and left expressions in the second has $y$ derivative $h_y-h_x\le0$ by convexity and interchange symmetry. On $y=x$ the difference starts at zero and its derivative along the diagonal is
$$
                   \int_0^x(h_{yy}-h_{xx})(x,t)\,dt .
$$
This is nonnegative. In fact integrating the Hessian of distance yields
$$
 h_{yy}-h_{xx}
  =\sum_{b=1/2\pm t,\ d=1/2\pm x}
       \left[b\,\operatorname{arsinh}(d/b)-d\,\operatorname{arsinh}(b/d)\right].
$$
Differentiate the bracket in $d$ to get $F(b/d)$ with
$F(r)=2r/\sqrt{1+r^2}-\operatorname{arsinh}(r)$. For $0<r\le1\le R$ and $rR\ge1$,
$F(r)\ge F(1/r)\ge F(R)$. Indeed $F$ decreases above one, and the derivative of $F(r)-F(1/r)$ equals
$(1-r^2)(1-1/r)/(1+r^2)^{3/2}$. Pair the ratios with denominator $1/2+x$ with those having denominator $1/2-x$ and the opposite sign in $b$. Their product is at least one and the first is at most one. Hence $h_{yy}-h_{xx}$ is nondecreasing in $x$ for $x\ge t$ and vanishes at $x=t$. Boundary values follow by continuity. This proves (11).

The rotated gradient in (11) has continuous normal component across the diagonals, since $\phi$ has a single tangential derivative there. Gauss–Green on the sectors gives
$$
 \int_{\rm vert}h p-\int_{\rm horiz}h p
                         \le \sqrt2\int_{Q^\circ\setminus\{0\}}h\,d|Dp|.         \tag{12}
$$
In adding the formulas, the two traces of $p$ on each internal segment contribute their difference times the common normal flux, covered by the variation on the segment. One can first cut out a small central square. The new flux integral is $O(r^3)$ for half-side $r$, since $0\le p\le1$ and $h=O(r^2)$ there. The weighted variation is finite by (8).

By (2), (4) the limit of the scaled excess
$$
 \ell^{-1}\left(2\sum_Y f-\frac{4\ell^2}s\int_Q f\right)
                 \quad\text{equals}\quad
 \int_{\partial Q}h\,d\sigma-\mu(Q)-2\zeta(Q).
$$
Apply (10), then (12), then (8). The result is at most
$$
 2(1+1/s)B_1
 -\left(1-\frac{\sqrt2(1-1/s)}{.598}\right)\mu(Q^\circ\setminus\{0\})
 -.005\,\mu(\partial Q)-\mu(\{0\})-2\zeta(Q).                       \tag{13}
$$
The parenthesis is positive. If the leading upper bound $2(1+1/s)B_1$ is attained, $\mu=\zeta=0$. In the chain rule proof of (8) the diffuse and jump parts of the **orientation itself** then vanish, so the orientation is constant on the connected punctured square. Strictness in (6) excludes intermediate constants. After interchanging the axes the constant is horizontal, $\xi=1$.

We record two further consequences of leading equality. Each wall has $\sigma=(1/s)\,ds$ on vertical sides and $\sigma=ds$ on horizontal sides by (10) and equality of the integrals. Choose a minimizing wall test on each side in (10). Its $\bar C_g$ vanishes there. On paying switches this charge has a uniform positive lower bound, so $\beta=0$. By (9) applied also to any other fixed weights satisfying the same triangle bound, their limiting wall measures in (7) now equal just $V_g(0)\cdot\tau\,ds$.

## 5. A correction supported near the walls

For the rest of the proof use the **second** weight $g$ of [SquareSurface §1](../square/SquareSurface.md). It has the same triangle bound as in (6). Put $q=(1-1/s)/2$, $c_\theta=\cos(6\theta)$ and $d_\theta=\sin(12\theta)/(12s)$. Define $\tilde g(e)=g((e_y,e_x))-2q e_x$. On unit edges their fields are
$$
     V_g=(d_\theta,q(1-c_\theta)),\qquad
     V_{\tilde g}=(-q(1-c_\theta),-d_\theta).
$$
In particular both vanish at the horizontal orientation. Subtraction of the linear function has no effect on a triangle sum. The left and right tests $g,-g$ with wall coefficient $1/s$ are admissible. The two horizontal tests $\pm g$ with wall coefficient one are admissible as well, meaning that they give nonnegative charges after payment. These are the verified tests of SquareSurface.

We will also use the following elementary margin on the horizontal walls. For some $\epsilon_0>0$ the test $b\tilde g$, $|b|\le\epsilon_0$, with wall coefficient one has charge after payment at least half the corresponding charge with zero edge weight. To see this, at the least possible depth sum put $x=l\cos t$, $y=l\sin t$ for $t\in[\pi/6,\pi/2]$. Here $x$ is the absolute normal increment. The zero-test expression
$$
                        y+2xy/s-1
$$
increases with $l$ at rate at least $1/2$. At $l=1$ it is strictly concave as a function of $t$ in the open interval, vanishes at both ends and has nonzero endpoint slopes. At these two endpoints $\tilde g=0$ for the relevant edges by the displayed unit fields or direct substitution. Thus its absolute value is bounded by a constant times the zero-test expression, by smoothness. If a payment is due, $l\ge8/5$ and subtraction of $.012$ leaves a uniform margin. Increasing the depth sum only improves the bound. We take $\epsilon_0<1/2$.

We need $C^1$ coefficients $A,B$ on $Q$ with
$$
 A_y=B_x,\qquad |A|+|B|/\epsilon_0\le f,\qquad
             (A,B)=(f,0),\,(-f,0) \quad\text{on the left, right}.                \tag{14}
$$
They can be supported in the strips of width $\omega<1/10$ next to these two sides, with a uniform $C^1$ bound. In fact take $(A,B)=\nabla\psi$,
$$
 r=1/2-|x|,\qquad \psi=f(1/2,y)\,r(1-r/\omega)_+^3.
$$
For $0\le u\le1$, $|(1-u)^2(1-4u)|\le1-c_0 u$ for some absolute $c_0>0$. This follows from its derivative at zero and its only interior extremum at $u=1/2$, of value $-1/4$. The loss $c_0 f(1/2,y)r/\omega$ absorbs both $|B|/\epsilon_0=O(r/\epsilon_0)$ and the change of $f$ from the wall if $\omega$ is fixed sufficiently small. This proves (14).

Define the wall charges $C^*_e$ using coefficient $\lambda=1/s$ vertically, $\lambda=1$ horizontally, and the edge weight
$$
 \frac{A}{f}g(e)-\frac{B}{f}\tilde g(e)
$$
evaluated at the projected midpoint on the wall. Thus $C^*_e=\lambda y-w_e+(A g(e)-B\tilde g(e))/f-\beta_e$. They are nonnegative by (14) and the convex combination of tests. They have a fixed positive lower bound on paying switches, and also on the compact long-side set $l\ge8/5$, $u+v\ge y/3$ even without payment. In the equality regime of §4,
$$
                         \sum_e C^*_e=o(\ell).                     \tag{15}
$$
Indeed the measures of $g,\tilde g$ on the walls are zero there, and $\sigma,\beta$ have the stated values. One may pass the varying coefficients to the limit by uniform convergence along a subsequence, using their uniform Lipschitz bounds on the walls.

## 6. Bounded error and the defect

Define
$$
 L=\frac{\ell^2}{\alpha}\int_Q f+(1+1/s)\ell B_a-\sum_Y f,
 \quad
 D_*=\sum_{Y'\setminus Y}f+\sum_T f(z_T)\eta_T+\sum_e C^*_e .
$$
Compute $D_*$ in each of the two choices of coordinate order and put $\mathcal D$ equal to the smaller. Harmless recentering errors in $L$ can be included in the final constant. We will use
$$
 \sum_T f(z_T)\eta_T\le C\left(1+\sum_T f(z_T)d_T+\sum_e C^*_e\right).            \tag{16}
$$
In the proof of (3) every wall switch needed there is in the compact long-side set of §5. For a transfer to a neighboring triangle the weights are comparable when the source barycenter is outside the hole and at distance at least ten large-square units from it. This follows by integrating the logarithmic gradient bound from §1 along the segment between barycenters. A transfer within this distance of the hole boundary has source weight $O(1/\ell)$, and there are $O(\ell)$ such triangles. Zero source weights need no estimate. This gives (16).

In the leading equality regime with horizontal orientation, (15), (16) and $\mu=\zeta=0$ give $D_*=o(\ell)$. We first prove the bounded error estimate in this regime. On the two strips supporting $A,B$, enlarged by a fixed number of large-square units, one has
$$
                     \sum_T |\xi_T-1|^2\le C(D_*^2+\ell).           \tag{17}
$$
We explain precisely the adaptation of [SquareSurface §§3–4](../square/SquareSurface.md). On these strips, enlarged even to width $2\omega\ell$, $f$ has a fixed positive lower bound. All local wall and triangle errors therefore sum to $O(D_*+1)$. On a fixed window of small total error the same wall alternatives hold. For vertical walls the test is exactly the former sparse-wall test. For horizontal walls the new test is a combination of the two former dense-wall tests and a test bounded below after payment by half the zero-test charge. For the latter the possible unit step limits are $(y,x)=(1,0),(1/2,\alpha)$, with the smaller depth zero. The second is excluded by the ordering of the two consecutive Voronoi switches at a deep point, as in SquareSurface §3. The first has a linear error bound from the nonzero endpoint slope. The same conclusions hold uniformly for the combinations, by compactness for the alternatives and the uniform linear bound at $(1,0)$. The staggered-wall error is linear by applying the two-circle argument of that section to a shallow–deep–shallow triple. In all cases the direction indicator within a small-error window is within a constant times the local error of the corresponding sign.

For each strip use full vertical bands of widths in $[1,2]$ and horizontal bands extending from its vertical wall to the inner edge of the enlarged strip. Take their errors $c_i,r_j$ in fixed enlargements as in SquareSurface, omitting bands within 60 of a parallel wall. Their sum is $O(1+D_*)$ by bounded overlap. In a low-error vertical band every triangle away from the end walls has $|\xi_T-1|\le C c_i$ by starting at the dense wall and following adjacent triangles. The same estimate holds with a larger constant on high-error bands. In a low-error horizontal band start at the vertical wall. Its sign must be $+1$ by crossing a low-error vertical band, which exists since $D_*=o(\ell)$. At a crossing the two enlarged bands contain a common triangle. The path estimate only uses the portion inside the strip, as one can follow the inner edges of the clipped Voronoi cells meeting a line segment. This gives $|\xi_T-1|\le C r_j$ as well. Use the product $C c_i r_j$ on each of the boundedly populated intersections. The omitted fixed-width boundary region has only $O(\ell)$ triangles, proving (17).

Use the variable edge weight
$$
                   G(e)=\overline A_e\,g(e)-\overline B_e\,\tilde g(e)
$$
where the bars are exact averages over the segment in scaled coordinates. Let $G_0(T)$ be the three-edge sum with coefficients frozen at the barycenter. Only the strips of (17) matter. By (14), the triangle inequalities and the payments in §2,
$$
 \sum_T G_0(T)\le .995\sum_T f(z_T)d_T+\sum_e f(m_e)\beta_e+O(1).    \tag{18}
$$
For transfers from the strips the $O(1/\ell)$ discrepancy of neighboring weights costs $O(1)$ in total since there are $O(\ell)$ exceptional triangles there by (4). On a triangle replace $g(e),\tilde g(e)$ by the linear forms with vectors $V_g(\theta_T),V_{\tilde g}(\theta_T)$ only in the difference between the variable and frozen sums. The error is $O(\eta_T/\ell)$. The remaining difference is exactly
$$
 \frac1\ell\int_T
  \left[d_{\theta_T}(A_y-B_x)+q(1-c_{\theta_T})(B_y-A_x)\right](z/\ell)\,dz .
$$
This is the clockwise Green formula for the constant vectors. The first term vanishes by (14). As $2(1-c_{\theta_T})=|\xi_T-1|^2$, (17) gives a total upper bound $O(1+D_*^2/\ell)$ for the differences. By edge cancellation the variable sums equal the wall sum of $G$. On wall switches the values of $A,B$ can be replaced by the ones at the wall projection, at total cost $O(1)$. Using $f(m_e)$ there instead of its projection has the same cost.

Substitute this wall sum, (18) and the definition of $C^*_e$ into (2). Each sum of $\lambda y f(m_e)$ differs from the corresponding wall integral times $\lambda\ell$ by $O(1)$. We obtain
$$
  2L\ge 2\sum_{Y'\setminus Y}f+.005\sum_T f(z_T)d_T
                   +\sum_e f(m_e) C^*_e
        -\varepsilon\sum_T f(z_T)\eta_T-C_\varepsilon-C D_*^2/\ell .           \tag{19}
$$
Use (16) and the positive lower bound of $f$ at the walls, then choose a sufficiently small fixed $\varepsilon$. Since $D_*=o(\ell)$ this yields $L\ge cD_*-C$.

For uniformity, suppose (1) fails for every choice of constants. For each large $j$ choose $1-1/j\le a\le1$ and $L<\mathcal D/j-j$. Necessarily $\ell\to\infty$ (we may restrict to $\ell\ge 2$). Directly from (2), (16), bounded wall charges and $O(\ell)$ switches, with small fixed $\varepsilon$, we have $\mathcal D\le C(\ell+L_+)$ and $L\ge-C\ell$. Hence $\mathcal D=O(\ell)$ and $\limsup L/\ell\le0$. By (13) every limiting comparison must be equality. On a subsequence with the selected axis order, (19) therefore gives $L\ge cD_*-C\ge c\mathcal D-C$, a contradiction. This proves (1).

Finally the wall conclusions for the minimizing axis order follow from the same local window estimates. Enlarged windows of error at least a fixed small constant have total length $O(1+\mathcal D)$. For the others one must exclude the dense alternative at the vertical walls. If $\mathcal D$ is a fixed fraction of $\ell$ or larger, one can declare all lengths exceptional. Otherwise each strip has a low-error vertical band from a dense wall. The horizontal crossing argument for (17) then selects the staggered type on all low-error horizontal bands. Fixed enlargements cost only $O(1+\mathcal D)$, and summing the linear errors finishes the proof. $\square$
