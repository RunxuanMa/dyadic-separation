# Packing estimates in a strip at the first connection of the corners

The transition value $a_*$ is defined in [MidpointTransition](../square/MidpointTransition.md). The estimates below are local. They apply even when the crystal orientation is different near two sides of the same corner. [WedgeOpening](WedgeOpening.md) uses them to bound every genuine jump near the transition.

Use physical coordinates of separation one in the square of side $\ell=1/t$. Write $s=\sqrt3$, $\alpha=s/2$, $a=\alpha n/\ell^2$, and
$$
              U(q)=\frac1n\sum_{p\in X}|q-p|.
$$
Here $X$ is **any global optimizer** at $t$, for the closed value or for the right trace. The potential is in physical units. At one of the four wall midpoints take tangential coordinate $x$ and inward normal coordinate $y$. Fix a small $R$ such that
$$
   C_0\big(|a-a_*|+\ell^{-1}\log n\big)\le R^2\le c_0,
   \qquad L=\ell R,\quad H=\ell R^2,\quad G=1+H^2/L=1+HR .      \tag{1}
$$
Take $C_0$ sufficiently large and $c_0$ sufficiently small. All constants below can be fixed independently of $n$ and $R$. We take $n$ large. In particular $H\to\infty$. Let
$$
                    B=[-L,L]\times[0,C_B H]
$$
with a sufficiently large absolute constant $C_B$.

## 1. A local threshold and the defect bound

Put $N=\#(X\cap B)$ and take $\lambda$ so that
$$
          E=B\cap\{U>\lambda\},\qquad |E|=\alpha N,\qquad
          f=(U-\lambda)_+ .                                      \tag{2}
$$
Area is denoted by $|\cdot|$. Complete the old sites in $B$ to a saturated packing there. Use the clipped Voronoi construction and the noncrossing dual triangles of [WeightedSurface §1](WeightedSurface.md). Use a generic arbitrarily small outward perturbation of the rectangle if needed. The quantities below can be taken in such a rectangle with changes of the walls of at most $\ell^{-5}$. Write $z_T$ for the center of mass of a triangle, $m_e$ for the midpoint of a switch edge, and
$$
 \eta_T=\max_{e\subset T}(|e|-1),\qquad
 d_T=4|T|/s-1,\qquad
 w_e=1-2p_e(u_e+v_e)/s,\qquad b_e=p_e-w_e .
$$
Here $p_e$ is the tangential increment along the wall and $u_e,v_e$ are the two normal depths of the sites. Refer to the side $y=0$ as the outer wall $W$.

**Theorem 1.** One has $N\asymp LH$ and (2) exists. There is an interval $I$ of length at least $cL$ at distance at least $cL$ from the ends of $W$, where $f(x,0)\ge cH$. On $B$,
$$
  -C\le \partial_y U\le-c,\qquad |\partial_x U|\le CR,\qquad f\le CH .
                                                                    \tag{3}
$$
At sites these estimates allow every subgradient. In the whole square with $|x|\le L$ every old site is within $C_B H/2$ of $W$ or the opposite wall. The following bound holds:
$$
 \sum_T f(z_T)(\eta_T+d_T)
 +\sum_{e\text{ on } W} f(m_e)b_e
 +\sum_{\rm added} f
 +\sum_{X\cap B}(\lambda-U)_+
                       \ \le\ C(L+H^2)=CLG .                     \tag{4}
$$
Along $W$, $b_e\ge0$ and $b_e$ bounds, up to an absolute factor, the angle of the switch edge to the wall **modulo $\pi/3$**. The same convention for the angle is used for triangle sides.

### Geometry of the strip

In unit coordinates the continuous potential $V_a$ and threshold $\tau_a$ are locally Lipschitz in $a$ here. For clarity, compare $R_a=\mathbf1_{\{V_a>\tau_a\}}dx$ and $R_b$ in the unit square. Put $W_a=aV_a$, $\lambda_a=a\tau_a$, $D=\|R_b-R_a\|_{\rm TV}$, $\xi=R_b-R_a$. By the upper and lower level-band area estimates of [PopulationThreshold (5), (10)](../square/PopulationThreshold.md), $|\lambda_b-\lambda_a|\le C(D+|b-a|)$. By the threshold signs and the upper band estimate,
$$
 cD^2\le\int[(W_b-\lambda_b)-(W_a-\lambda_a)]\,d\xi
       =\mathcal E(\xi)-(b-a)(\lambda_b-\lambda_a)\le C|b-a|D,
$$
where $\mathcal E$ uses the distance kernel. For the last step use conditional negative definiteness on $\xi-(b-a)\delta_0$. This is the argument of [MidpointResponse §1](https://github.com/RunxuanMa/dyadic-separation/blob/544edbc/papers/bulk-jumps/proofs/MidpointResponse.md).

By PopulationThreshold, after rescaling, $U$ differs from $\ell V_a$ by $O(\log n)$, every old site has $U\ge\ell\tau_a-C\log n$, and every point with $U>\ell\tau_a+C\log n$ in the square lies within one of an old site. Also the gradients differ by $O(\ell^{-1}\log n)$. Indeed the cell spreading there has this total variation error against the continuous optimum. The change of the unit direction vectors under spreading by at most one physical unit has mean $O(1/\ell)$ by separation and summing inverse distances, including a bounded number of nearby sites separately.

The continuous potentials have uniformly bounded Hessian and are uniformly strongly convex, by the strip and inverse-distance estimates in [WeightedSurface §1](WeightedSurface.md), which only need a bounded density. By symmetry and the transition identity $V_{a_*}(M)=\tau_{a_*}$ at the wall midpoint $M$, this gives (3) for the derivatives, and
$$
 c x^2/\ell-Cy-C\epsilon
 \le U(x,y)-\ell\tau_a
 \le C x^2/\ell-cy+C\epsilon,\qquad
                  \epsilon=\ell|a-a_*|+\log n,                    \tag{5}
$$
up to a small fixed multiple of $\ell$ in depth. Beyond that and before the corresponding opposite strip the continuous potential is below threshold by a fixed amount in unit coordinates, by strict monotonicity towards the center on the midline and continuity. This proves the site restriction. The constants can be chosen by first fixing the uniform derivative ranges, then $C_0,C_B$, and finally reducing $c_0$.

Packing bounds the count above by $CLH$, with $C$ independent of $C_B$ for $C_B$ large. The covering statement applied in $3L/4<x<7L/8$, $0<y<c'H$, gives the reverse bound for small enough $c'>0$. Strict convexity gives zero area of level sets and the threshold exists. By (5) and the count bounds it differs from $\ell\tau_a$ by at most $CH$, independently of $C_B$ large. Thus $f=0$ on the lower half of the box and $f\le CH$ throughout. The area in (2) and the vertical derivative bound show $\max_W f\ge cH$. The tangential derivative bound then gives $I$. In particular, for all $u>0$,
$$
                  |\{q\in B:|U(q)-\lambda|\le u\}|\le CLu.        \tag{6}
$$

## 2. Counting in the box

Define
$$
                P=\alpha^{-1}\int_B f+\tfrac12\int_W f,
        \qquad D_X=P-\sum_{X\cap B}(U-\lambda).
$$
We first show for some $c>0$
$$
                D_X\ \ge\ c\,[\text{left side of (4)}]-C(L+H^2). \tag{7}
$$
For a switch of length $l$ the tangential component $p$ satisfies $p\ge l^2/2\ge1/2$ by [WallFlux (3)](../square/WallFlux.md). With $v=|u_e-v_e|$,
$$
           b_e\ge p-1+2pv/s,\qquad v\ge\sqrt{(1-p^2)_+}.
$$
For $1/2\le p\le1$ the inequality $2p\sqrt{1-p^2}\ge s(1-p)$ follows from $4p^2(1+p)\ge3(1-p)$, strict inside. The resulting lower bound on $b_e$ is linear at $1/2$ with positive right derivative and of order $\sqrt{1-p}$ near one. The excess of $v$ over its minimum is controlled linearly as well. At $p=1/2$ the minimum vector has angle $\pm\pi/3$, at $p=1$ it is horizontal. Together with the direct bound for $p\ge1$ this proves the angular assertion and $b_e\ge0$ on every side.

For the saturated set $Y$ the turning-angle count [WeightedSurface (2)](WeightedSurface.md) on the rectangle gives, for any fixed $\eta>0$,
$$
  2\sum_Y f-\frac{2}{\alpha}\int_B f
     =\sum_{e\text{ on walls}} w_e f(m_e)-\sum_T d_T f(z_T)+E_0,
       \qquad |E_0|\le C_\eta L+\eta\sum_T\eta_T f(z_T).          \tag{8}
$$
Here are the error estimates for this potential. At displacements of length at most four, the error of first-order expansion of $U$ is $O(1/\ell)$, by isolating all sites within eight and summing inverse distances for the rest. In positive triangles the error of replacing the angle average by the integral average is $O(1/\ell+\eta_T)$, using the barycenter rule as there. The same bound holds for freezing the area defect term. Summing the former part costs $O(LH/\ell)$. Triangles in a fixed-width level band number $O_\eta(L)$ by (6) and disjointness. Elsewhere the second part is absorbed with the stated coefficient, taking the width large enough. Wall and corner errors are $O(L+H)$ by Lipschitz continuity and the number of switches. The generic perturbation is made after saturation, small enough to retain covering radius less than one by compactness. Changes of domain integrals are $o(1)$.

In this box one has
$$
 \sum_T \eta_T f(z_T)\le C\left(L+\sum_T d_T f(z_T)
                           +\sum_{e\text{ on walls}} b_e f(m_e)\right).
                                                                    \tag{9}
$$
Indeed the equilateral neighborhood uses positive area derivatives. Near shape $(1,1,s)$ the neighboring triangle across the long side has $d>.49$ or this side is a switch, as in [SquareSurface (3)](../square/SquareSurface.md). A switch of length $\ge8/5$ has $b_e\ge p-1\ge .28$. Use bounded multiplicity, comparable weights off a fixed-width level band and (6) within that band. The remaining shapes use compactness and the equality cases of the area inequality. Finally $\sum p_e f(m_e)$ differs from the corresponding wall integral by $O(L+H)$ in total by the ordered tangential projections, with bounded gaps at the corners. The two short sides cost $O(H^2)$ and the far wall contributes zero. Substituting $w_e=p_e-b_e$ in (8), taking $\eta$ small and separating the added sites and negative part gives (7).

## 3. Replacement at fixed local population

There is a set $Y_0$ of $N$ points in $B$ at mutual distances strictly greater than one, strictly separated also from all old points outside $B$, such that
$$
                  \sum_{Y_0}(U-\lambda)\ge P-C(L+H^2).           \tag{10}
$$
Use a triangular lattice of step $1+n^{-2}$ with a row along $W$. Stay two units away from the artificial sides, and take the $N$ highest $U$ sites. The sum of $f$ before trimming is $P+O(L+H^2)$. To see this, sum along each row then in depth. For convex one-Lipschitz functions of one variable the composite trapezoid error on a mesh of bounded step is $O(1)$ in integral units. On each cell bound it by the square of the step times the variation of the one-sided derivatives there, using only the interior derivatives. Along a row the end corrections and margins are $O(H)$ per row. In depth integrate the trapezoid comparison for each fixed tangential coordinate, retaining half the outer row. The small change of the step makes an $o(1)$ error. The other end has zero weight. Convexity applies to $f$ as a maximum of two convex functions.

The number above $\lambda$ differs from $N$ by $O(L)$ by lattice cells and the boundary length, using convexity of the sublevel. The same discrepancy from the corresponding area count holds above $\lambda\pm C'$ for any fixed $C'$, with uniform constant. For large fixed $C'$ both intervening bands have area at least $cC'L$ by (3) on verticals from $I$, using the deep zero strip from (5). Hence trimming or adding costs $O(L)$ and (10) follows.

For the quadratic energy error let $A_X$ be the union of the disjoint truncated Voronoi subcells of the $N$ old points, each of area $\alpha$ within distance one of its site, as in [PopulationThreshold §2](../square/PopulationThreshold.md). They may extend outside $B$. Put $\delta=|E\triangle A_X|$. Outside $B$ they occupy area $O(L)$ with $f\le CH$. Inside, (6) and equal areas of $A_X,E$ give
$$
 c\delta^2/L
   \le C L+\int_{E\setminus A_X} f
   \le C L H+\alpha D_X .                                       \tag{11}
$$
Indeed $|E\setminus A_X|=\delta/2$ and the integral on this missing part is at least $c\delta^2/L$. To bound it above, compare $\int_{A_X} f$ to $\alpha\sum_{X\cap B} f$ with error $O(N)$, and subtract the outside portion. In (11) enlarge constants if necessary. The corresponding regular lattice cells for $Y_0$ differ from $E$ in area $O(L)$ by the construction, using full cells of area $\alpha(1+n^{-2})^2$ and then shrinking their areas to $\alpha$.

Let $\nu$ be the counting measure difference of $Y_0$ and $X\cap B$. Spreading both to their cells changes the quadratic energy by $O(N^2)$, by the triangle inequality. The spread signed measure has total variation at most $C(\delta+L)$ and support of diameter $O(L)$. Thus, now in physical coordinates,
$$
 \frac{|\mathcal E(\nu)|}{2n}
  \le C\frac{N^2+L(\delta+L)^2}{n}
  \le C(H^2+L)+C'R^2 D_X .                                      \tag{12}
$$
In the last inequality use $L^2/n\asymp R^2$, $R^2LH\le H^2$ and (11), or just use it when $D_X>0$. This is the reason for fitting the threshold to the old count **in the strip**.

The exact change of the score multiplied by $\ell/n$ is
$\int(U-\lambda)\,d\nu+\mathcal E(\nu)/(2n)$. It is nonpositive. For an optimizer on the right trace one can approximate the retained points by strictly feasible tuples while keeping the new sites fixed. Equations (10) and (12) give $D_X\le C(L+H^2)$ by absorption for small $R$. This proves (4) by (7). $\square$
