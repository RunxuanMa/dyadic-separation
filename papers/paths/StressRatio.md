# The sharp vertical fraction of a limiting contact stress

The same record sequence that locates the high-score side threshold in [HoleWidth](HoleWidth.md) determines a sharp **force ratio**. The proof treats a singular tensor measure, which can be carried by individual curves. It applies to true right drops and to large pressures without assuming a bound on the speed of an optimizing branch.

## 1. Statement and normalizations

Use [BoundaryStress](BoundaryStress.md), including its hypotheses on a global optimizer, the bounded deficit $d$, and the fixed limiting hole fraction $b=1-a_*>0$ sufficiently small. Choose the dense-wall order of axes, let $z=1/\sqrt3$, and let
$$
   e_0=(1,0),\quad e_\pm=(1/2,\pm\sqrt3/2),\quad
   Y_n=t\sum l_{ij}(u_{ij}\cdot(0,1))^2,\qquad
   Y=\lim Y_n .
$$
Pass to subsequences whenever necessary. Let $K=K_{a_*}$, $W=W(b)=2\max_K(x-zy)$. Suppose for now that
$$
         D_i<W<D_{i-1},\qquad
         (p,q)=(p_i,q_i),\quad D_i=p-qz,\quad
         \beta=\frac{q}{q+zp}
$$
with the upper records of HoleWidth. Set $c=\lim c_n$ as in (2) of BoundaryStress. In particular $c=0$ for a sequence of nonnegative self-stresses, or for normalized pressures $-tF_n'(t)/n^2\to\infty$ using the equilibrium at regular points.

**Theorem 1.** If $c=0$, then
$$
                            0\le Y\le\beta<3/4 .                   \tag{1}
$$
The entire interval occurs in the **limiting equilibrium problem** (3)–(4) of BoundaryStress at $c=0$. This last assertion concerns tensor measures. It does not assert that they all arise from discrete maximizers.

In the open hexagon
$$
  P=\{\,|y|<\max_K |y|,\quad |x-zy|<W/2,\quad |x+zy|<W/2\,\}
$$
the limiting stress with $c=0$ vanishes. Further, in each region outside $\overline P$ where exactly two of the three strict strip inequalities hold, only the direction parallel to the sides of the third strip can carry stress. These local restrictions require no record condition on $W$.

We also give a formula with the body term when $c>0$, and a restriction in the equality case $Y=\beta$. Throughout, limiting stresses are nonnegative combinations of the three rank-one matrices, have total trace one per unit area, vanish on $K$ including the boundary, and satisfy the equation after reflection. All four properties for actual optimizers are conclusions of BoundaryStress.

## 2. Flux through the hexagon

Suppose $c=0$. Write $\sigma=\sum e\otimes e\,\mu_e$. At any point outside $K$ where two different crystal lines meet the **interior** of $K$, choose the rays from the point which enter the hole. Some two consecutive directions, say $d_1,d_2$ at angle $\pi/3$, must then enter. Indeed the set of directions meeting the interior is an open interval of length less than $\pi$ by strict separation, and contains every intermediate direction. For any such consecutive pair both corresponding measures vanish in a neighborhood of the point.

To see this, the vector measure $\sigma(d_1+d_2)$ is $3/2$ times the sum of these two measures times their respective vectors, since the third line is perpendicular to $d_1+d_2$. It is divergence free. In affine coordinates $(r,s)$ with origin at the point and basis $d_1,d_2$, the two components are thus nonnegative measures of zero total divergence. Choose $L_1,L_2>0$ with $(L_1,0),(0,L_2)$ in the interior of $K$. A neighborhood of the segment between them is in the interior too. Take a test
$$
            \phi(r)\phi(s)\chi(r/L_1+s/L_2)
$$
where $\phi$ rises from zero to one in a sufficiently small interval about zero with strictly positive derivative near zero, and $\chi$ is one below $1-\varepsilon$ and zero above $1+\varepsilon$. Its decreasing part on the support of the other factors lies inside the hole if the intervals and $\varepsilon$ are sufficiently small. Both derivatives elsewhere are nonnegative, strictly positive near the origin. Testing divergence proves the claim.

With three lines meeting the open hole the three rays are consecutive and both consecutive pairs can be used. With exactly two, they must themselves be consecutive. The strip inequalities express precisely which lines meet the open hole. Together with vanishing on $K$ this proves the local assertions.

## 3. Testing by an inclined cut

Translate to the unit cell $[0,1]^2$ with center $(1/2,1/2)$ and reflect in the sides, first obtaining period two. Average the four translates by $(0,0),(1,0),(0,1),(1,1)$. The result, still called $\sigma$, has period one and mean matrix $\operatorname{diag}(1-Y,Y)$, since the off-diagonal components cancel by reflection. On a mirror use half-open period cells and the multiplicities of BoundaryStress. The potential $\Pi=(V_{a_*}-\tau_{a_*})_+/a_*$ is itself one-periodic after these reflections. Write
$$
                   I=\int_{[0,1]^2}\Pi,\qquad
                 \mu_0=\sigma_{xx}-z^2\sigma_{yy}\ge0 .
$$
The tensor $\sigma-c\Pi I_2$, with $I_2$ the identity matrix, is divergence free.

Choose the index $N$ of [HoleWidth §4](HoleWidth.md) with the exact slope $z$ and defect $D_i$. For clarity, in $1/2+j\le y<3/2+j$ put
$$
 N_j=\sum_{l=0}^{q-1}
     \left\lfloor x-\tfrac12-D_i/2-z(y-\tfrac12-j+l)\right\rfloor-jp .
$$
At the join $y=1/2+j$ the new formula differs from the old by $-1$ in $|w|<D_i/2$, $w=x-1/2-h-z(y-1/2-j)$ for integers $h$, and they agree elsewhere, up to null sets. Place a chord $[-a,a]$ translated to each center, with $a_x-za_y=D_i/2$ and positive clearance inside the hole. It exists by $D_i<W$. In this strip near the join choose $N_j$ above $y-1/2-j=(2a_y/D_i)w$ and $N_{j-1}$ below, changing nothing elsewhere. The formula has increments $q,-p$ on translating by the two unit periods. Off the chords the only distributional derivatives are positive jumps in direction $(1,-z)$ by the common floor formulas. Equivalently, across either side of the strip one of the two formulas agrees with the definition on both sides locally, except at a chord endpoint.

Convolve $N$ with a nonnegative smooth approximate identity of radius less than the clearance. Denote the smooth result by $N^\circ$. Outside the open holes,
$$
                   \nabla N^\circ=\kappa(1,-z),\qquad\kappa\ge0.
$$
Use $\kappa=\partial_xN^\circ$ everywhere with no sign requirement inside. Testing the divergence-free tensor by the periodic vector field $(1,z)(N^\circ-qx+py)$ gives the exact identity
$$
 \begin{split}
 q-(q+zp)Y-c(q-zp)I
     &=\int\kappa\,d\mu_0-c(1-z^2)\int\kappa\Pi .                 \tag{2}
 \end{split}
$$
All pairings are over the torus. The two off-diagonal terms in the contraction cancel by symmetry. Thus for arbitrary $c\ge0$
$$
 Y\le\beta+c\,\frac{(1-z^2)\int\kappa\Pi-(q-zp)I}{q+zp}.
$$
The formula still works with any admissible chord and any sufficiently small smoothing radius, and only uses the strict **lower** width inequality. In particular (1) follows. For $c=0$ equality requires that the horizontal measure be zero in the open set where $\kappa>0$ outside the hole, for every such choice of the test. This holds also for each of the original reflected copies by positivity. For example one may translate all chords by a common vector of length smaller than their clearance, translating the step lines too. The resulting open sets can be combined by a countable subcover.

## 4. Attainment in the measure problem

A horizontal line in a clear row of the torus with unit arclength density attains $Y=0$. For the other endpoint put
$$
                  x_0=\tfrac12-z/2+D_{i-1}/2.
$$
From $(x_0,0)$ draw two straight paths in directions $e_+,e_-$, stopping when the vertical changes are $q,-q$. They finish at the same point modulo periods, $(x_0-D_i,0)$. Add the rightward horizontal segment from there back to the start. All three pieces have positive clearance from the holes. As in [HoleWidth §5](HoleWidth.md), at successive half levels the horizontal offsets are $D_{i-1}/2+jz$ modulo one, $0\le j<q$. Each has distance at least $D_{i-1}/2$ from the integers by the preceding record, and $W<D_{i-1}$. The bridge is on a mirror away from the holes.

Use the matrix $e\otimes e$ times arclength on each segment of direction $e$, counting intersections additively. The distributional divergence cancels at both ends by $e_++e_-=e_0$. The trace integral is $2q/\alpha+D_i=p+\sqrt3 q$ with $\alpha=\sqrt3/2$, and its vertical part is $2\alpha q$. After normalization the ratio is $\beta$. Average the field under the two reflections, or first translate it by a small generic vector to avoid a line on a mirror and then average. This gives the required reflection law. Convex combinations give every intermediate ratio. This proves Theorem 1. $\square$

## 5. Actual optimizers at every large population

Fix a finite list of sufficiently small open steps of $W$ and any positive integer $r$. For every sufficiently large $n$ there are $r$ disjoint interior spacing intervals in each of these ranges, also mutually disjoint across the ranges, with the following properties. The constants can depend on the list and $r$.

* Each interval has length $O(n^{-2})$ and starts at a global value with $d=O(1)$. The loss up to its far endpoint is at least $n$.
* Before losing $n$ from that starting value, either there is a genuine jump, or regular points with $-tF_n'(t)/n^2\ge c_1\sqrt n$ carry at least $n/2$ in total loss. In the jump alternative any maximizing configuration at the first such jump admits a normalized self-stress. At the indicated regular points use the corresponding equilibrium from the derivative.
* All these loads, with axes chosen for each optimizer, satisfy $Y_n\le\beta_i+o(1)$ on the respective step. Every subsequential limit obeys the local restrictions of §1 at the corresponding limiting hole. In particular these restrictions hold on the continuous high-pressure alternative even when the maximizing configurations change with spacing.

For the proof take compact subintervals of the specified steps. Use [HoleWidth §6](HoleWidth.md) to get the required $m,k$ with $g=\alpha k-m\asymp1/m$ and $L_0=m+\beta_i g$. Start the interval at $1/L_*$ in (4) there, with $d\le C_2$, and end it at $1/(L_0-H/m^2)$ for a sufficiently large fixed $H$. Its length is $O(m^{-4})$ and both endpoints are interior as there. The variation of $\mathcal B_n$ is $o(n)$ across it by the local Lipschitz bounds in HoleWidth §2, since the area fraction changes by $O(m^{-3})$. At the second spacing the bound (5) there forces $d\ge\sqrt{H/C_3}$, greater than $C_2+2$ on choosing $H$. This proves the first assertion.

The portion down to the first loss of $n$ has bounded $d$ on all initial values, including the top of any first jump that crosses this level. At a genuine jump no optimizer there has a velocity weakly inward at all active walls and strictly increasing all contact distances to first order, by the short feasible ray test. The linear alternative gives a nonzero nonnegative equilibrium with zero body forces. Pure wall reactions alone cannot balance at any site, so one can normalize as in (2) of BoundaryStress. In the continuous case use left continuity and the finite semialgebraic partition of Paper II. Since the logarithmic width is $O(n^{-3/2})$, regular points below the stated pressure threshold carry at most $n/2$ for $c_1$ sufficiently small. The remaining points have $c_n=O(n^{-1/2})$ in BoundaryStress. Apply Theorem 1 by compactness, proving all the assertions.

The pressure test is sharp for the limiting equilibrium with the hole. It leaves open which singular stresses can be supported by the contacts of an actual optimizer, and what continuous loss they can carry. No jump count for general populations follows from (1).
