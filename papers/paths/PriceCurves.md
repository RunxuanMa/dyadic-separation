# The price at a pressure threshold

We allow **all** finite cumulative laws from [GridPressure](GridPressure.md), with the affine prices from [PricedRows](PricedRows.md). There is a fixed finite list of laws sufficient for every simultaneous linear optimization of the cut values and the individual entries. With a moving lower bound on pressure there is instead a fixed collection of algebraic curves and points. We bound the continuous loss along this second list uniformly in the prices and in the event lengths. The jumps of this finite optimization and their traces have to be handled separately when applying it to packings.

## 1. The lift

Use the setting of [CutValues (1)](CutValues.md). Thus $P$ is a nonempty compact polytope and
$$
      g_j(u)=\min_{\alpha\in\mathcal A_j} q_{j\alpha}(u),\qquad
      q_{j\alpha}(u)=|A_{j\alpha}u+b_{j\alpha}|^2+c_{j\alpha}
$$
for nonempty finite lists. Put $D_w=w\cdot g$, $V(w)=\max_P D_w$. For a linear price $p\cdot u$ let
$$
         H_{w,p}(d)=\min\{p\cdot u:\ u\in P,\ D_w(u)\ge d\}
                         \qquad(d\le V(w)).
$$
An additive price constant can be restored throughout. The weights $w_j$ are positive. A fixed selection of zero weights can be deleted, including the trivial case where $D$ is constant. In the results below **fixed** means depending only on $P$ and the lists of quadratics.

**Theorem 1.** There are a finite set $\mathcal V\subset P$ and a compact semialgebraic set $\mathcal C\subset P$ of dimension at most one with $\mathcal V\subset\mathcal C$ such that the following hold.

1. All linear combinations of the entries of $u$ and nonnegative linear combinations of $g$ can be maximized jointly on $\mathcal V$. Precisely,
$$
        \max_P\{w\cdot g(u)-p\cdot u\}
                   =\max_{\mathcal V}\{w\cdot g(u)-p\cdot u\}
                                     \quad (w\ge0).                \tag{1}
$$
2. Every $H_{w,p}(d)$ can be realized on $\mathcal C$. If $d=V(w)$, or if $H_{w,p}(d+)>H_{w,p}(d)$, one can take a law $v\in\mathcal V$ with
$$
                      d=w\cdot g(v),\qquad H_{w,p}(d)=p\cdot v .    \tag{2}
$$
3. The continuous increase on **any** interval $[d_1,d_2]$ inside the domain satisfies
$$
 H_{w,p}(d_2)-H_{w,p}(d_1)
     -\sum_{d_1\le d<d_2}\big(H_{w,p}(d+)-H_{w,p}(d)\big)
       \ \le\ C |p|\min\left(1,
           \left(\frac{d_2-d_1}{\min_j w_j}\right)^\gamma\right)  \tag{3}
$$
for fixed $C<\infty,\ \gamma>0$. In particular neither a bound on $|w|/\min w_j$ nor the uniqueness of any optimizer is needed.

For algebraic input the points and curves can be defined over the real algebraic numbers. By curves we mean semialgebraic arcs of algebraic curves, which can be taken with their endpoints included in the list.

### Proof of the finite lists

Choose fixed lower bounds $a_j<\min_P g_j$ and lift to
$$
       K=\{(u,v):u\in P,\ a_j\le v_j\le q_{j\alpha}(u)
                         \text{ for all }j,\alpha\}.
$$
This is a compact set defined by finitely many inequalities of the form convex function $\ge0$, also called reverse convex inequalities. Include the affine constraints in this list. At a point of $K$ take the matrix of gradients of all active inequalities in the full ambient space of dimension $b$. Any vector in its kernel gives a sufficiently short **two-sided straight segment** in $K$ by convexity and inactive slack. Thus every extreme point of $\operatorname{conv}K$ belongs to $K$ and has rank $b$. Membership follows from finite convex combinations. More generally every extreme point of the convex hull after intersecting $K$ with one closed half-space has original rank at least $b-1$.

The places with rank at least $b-r$ have semialgebraic dimension at most $r$. Indeed select the independent equations. By the implicit function theorem their common zero set has the asserted dimension locally where the selected gradients remain independent. Use the finite union over choices. Taking closures preserves this dimension bound. The original full-rank list is therefore finite and $\operatorname{conv}K$ is a polytope. Use the $u$ projections of this list and of the closure of the rank-at-least-$(b-1)$ list for $\mathcal V,\mathcal C$. Maximizing a linear form at an extreme point proves (1), since any selected $v$-coordinates can be raised to $g(u)$.

For (2) minimize price on the section $w\cdot v\ge d$ and take an extreme point of its convex hull at that price. This already gives realization on $\mathcal C$. At the top or at a right jump one must have $w\cdot g(u)=w\cdot v=d$, since any strict slack permits this same price to the right. If the original rank is $b-1$, the extra constraint must increase rank. One sign of the straight segment just proved then strictly improves pressure with arbitrarily small price change. This contradicts either the top or the jump. This proves (2), including the use of the **left** price at a jump. Compactness gives left continuity. $\square$

## 2. Uniform control between jumps

We give the proof of (3) because a finite list of curves by itself would not ensure uniform control of almost vertical portions. Use the semialgebraic smooth decomposition and uniform finiteness theorems as in [CutValues](CutValues.md). Normalize $|p|=1,\ \min_j w_j=1$, dividing the thresholds by the same factor as $w$ and omitting the trivial price.

Use the inverse optimization
$$
      M(x)=\max\{D_w(u):u\in P,\ p\cdot u\le x\}.
$$
It too can be realized on $\mathcal C$ by cutting $K$ with the indicated half-space and using an extreme point. One has $H(d)\le x$ if and only if $M(x)\ge d$. On the open intervals of strict smooth increase of $H$ with positive derivative, the inverse is $M$. Indeed if $M(H(d))>d$, the price would be constant on a right interval. For every interior $x$ of the image interval an optimizer $u(x)$ for $M$ has $p\cdot u(x)=x$ by strict increase.

Subdivide the image intervals to select $C^2$ optimizers $u(x)\in\mathcal C$ with fixed active sets of the quadratics in each minimum, and with $M$ smooth. The number of intervals is bounded uniformly in $p,w$. In detail, all graphs and the lexicographically first selection from the compact feasible part of $\mathcal C$ are semialgebraic families. The fiberwise conditions of differentiability, continuity of derivatives and constancy of active sets on a neighborhood are semialgebraic. Their failure on the open pieces being used occurs at finitely many points in each fiber, so uniform finiteness applies. The same argument bounds the number of smooth and constant pieces for $H$ and the isolated zeros of its derivative outside the constant pieces.

At an interior point of one selected interval, write $\dot u=du/dx$. The law $u+t\dot u$ lies in $P$ for both signs of sufficiently small $t$ since every active affine constraint has derivative zero. Its price is $x+t$. For every $j$ all quadratics active at $u$ have the same derivative in this direction, by differentiating along the selection. Inactive quadratics stay inactive for small $t$. Consequently,
$$
     M(x+t)\ \ge\ M(x)+tM'(x)
              +t^2\sum_j w_j
                 \min_{\alpha\ {\rm active}} |A_{j\alpha}\dot u|^2.
$$
All affine expressions inside the squares are uniformly bounded on $P$. The common derivative of each $g_j$ is therefore bounded in absolute value by a fixed constant times **the minimum** of $|A_{j\alpha}\dot u|$ over those active indices. This gives
$$
                         M''(x)\ge c\,|(g(u(x)))'|^2             \tag{4}
$$
for a fixed $c>0$.

For clarity, let $B(\delta)$ be the supremum of the continuous increases on intervals of length at most $\delta$, over all normalized parameters. This is bounded by the diameter of $P$. It is semialgebraic since (2) gives a fixed bound on the number of jumps and the limits, finite sums and supremum are definable by real quantification. We claim $B(\delta)\to0$. Otherwise there are smooth inverse pieces as above of $x$-length at least a fixed $l>0$ on which $M$ increases by at most $\delta\to0$. This follows by uniform finiteness and addition over the continuous pieces. On a middle subinterval of length $l/2$, leaving $l/4$ on both sides, nonnegativity of $M'$ and (4) bound
$$
          \int |(g(u(x)))'|^2\,dx\le 4\delta/(lc).
$$
Thus the cut vector varies by $o(1)$ there. By compactness take a subsequence with limit $p_*$ for $p$, a limiting interval and a common limiting vector $v_*$. Every point of this limiting interval is of the form $p_*\cdot u$ with $u\in\mathcal C$ and $g(u)=v_*$, by choosing points tending to that price and taking a converging subsequence of their laws.

To exclude a constant-vector component, decompose $\mathcal C$ once into finitely many points and smooth semialgebraic arcs on each of which $g$ is either constant or has a strictly monotone coordinate. This is possible by one-variable semialgebraic monotonicity. Include this subdivision in the uniform selection above. A constant-vector piece cannot be used on an open interval of strict increase of $M$. After extraction use a single nonconstant arc throughout. Even on its closure any fixed vector has only finitely many preimages, since the boundary adds at most finitely many points. This contradicts the limiting price interval. The claim follows.

The one-variable semialgebraic growth theorem now gives $B(\delta)\le C\delta^\gamma$ for small $\delta$, with $\gamma>0$. Equivalently one can use the leading Puiseux term or the identically zero case. Undoing the normalization proves (3). $\square$

### An example of slow growth

Even for one cut value, one cannot always use exponent $1/2$ in (3). On the unit square of law variables take price $x$ and
$$
            g(x,y)=\min(y^2,\ x^2+(y-1)^2-1).
$$
At any given $x$, the first quadratic is increasing in $y$, the second decreasing, and their meeting is at $y=x^2/2$. Thus $M(x)=x^4/4$ on $[0,1]$. The inverse has exponent $1/4$ at zero with no jump. This example uses the general quadratic class of §1.

## 3. Concavity without a shortest length

For any **finite** collection of the problems in §1, allow different polytopes, weights and affine prices $P_i(u)$ in the problems. Define
$$
       H_*(d)=\min_i\ \min_{D_i(u)\ge d}P_i(u)
$$
up to the highest pressure, with infeasible terms equal to $+\infty$. In this section $D_i$ is the pressure in problem $i$. Call a level $r$ active if for some $i$ and some $v$ in the fixed list $\mathcal V_i$,
$$
                      D_i(v)=r,\qquad P_i(v)=H_*(r).
$$

**Theorem 2.** The highest pressure is active. At every level that is not active, $H_*$ admits a local affine upper support and is continuous. It is nondecreasing and concave between successive active levels, with the right trace at the lower endpoint and the closed value at the upper endpoint. These statements are independent of the smallest positive event length. They allow arbitrary changes of the minimizing index.

**Proof.** At the top use (2) in any winning problem. At an interior level $d$ choose a winner and an extreme point of the lifted section as in §1. If it has original full rank and the law pressure equals $d$, then $d$ is active. If the law has pressure strictly greater than $d$, the same price is a local upper support by feasibility. The remaining case is original rank $b-1$ with a tight extra constraint independent of the original gradients. Normalize a kernel vector to have pressure increment one in the lifted coordinates. Its short two-sided segment in $K$ proves
$$
                 H_*(d+t)\le H_*(d)+c t
$$
for small $|t|$, with $c$ the price increment on this vector. This proves the support assertion. Left continuity follows by compactness, right continuity at such points by the support.

On any open interval of these points a continuous function with the displayed supports is concave. Otherwise subtract the chord on a violating compact subinterval and take a negative minimum. Every minimum point in the interior has a horizontal upper support after the subtraction, so the minimum set is open there as well as closed. This contradicts the endpoint values. Taking limits proves the endpoint convention. $\square$

In particular, if $r<d_1\le d_2\le s$ for successive active levels, then
$$
 H_*(d_2)-H_*(d_1)\le
     \frac{d_2-d_1}{d_1-r}\,[H_*(d_1)-H_*(r+)].                 \tag{5}
$$
Also $H_*(d)=H_*(s)$ to the left of the lowest active level $s$, by testing the globally least price and then the highest pressure at that price. More explicitly, within a winning problem the latter maximum on the least-price face of $K$ is achieved at a vertex of its convex hull.

## 4. Comparison to the two actual traces

Fix the hypotheses, graph $(d,L)$, uniform extractions and $W=\sqrt{k/\log k}$ of [PellComparison §§1,3](PellComparison.md). Thus $d=\Gamma(t)/(Ge)$, $L$ is in the loss interval $[\eta/\log k,c/\log k]$, $\rho=W/k$ and $\omega=(\log k)/k$. For each actual tuple of centers with its partition, radius and table, let $H(d)$ use **the full affine price** $B_k(C,u)$ of PricedRows (2) and the constraint $D_k(u)\ge d$. Set $H(d)=+\infty$ beyond the table maximum. Between consecutive distinct height events the lengths $w_j$ and cut quadratics are as in [CutValues §4](CutValues.md). Empty intervals are omitted. All fixed lists in Theorem 1 can be taken over a finite union, independent of the grid and tuple. The norm of the linear price part is $O(\rho)$.

Suppose the upper comparison at the given data provides $d\le D_k(u)+E$ with $E\ge0$, using laws pricing $L$ within $O(\omega)$. Then
$$
                 H(d-E)-C\omega\le L
                          \le H(d+C_0/N)+C\omega.                 \tag{6}
$$
The first inequality is immediate. For the second, an attaining law on that section has pressure bounded below by a positive constant by [PricedRows (3)](PricedRows.md). Its recovery at the required spacing is **strict** for large fixed $C_0$ by GridPressure Theorem 2. Hence the same inequality is valid for either trace. This applies with $E=C\omega$ everywhere, and with $E=C(\log k)^2/(N\Delta)$ under the refined comparison of [UnitDensity](UnitDensity.md), using its laws.

Here is a uniform covering consequence on **arbitrary** pressure intervals of length $l_0$ for a fixed tuple and fixed table. Use a common upper bound $E$ and put $l_1=l_0+E+C_0/N$. Delete the points whose pressure satisfies
$$
                     d-E\le w\cdot g(v)
                     \le d+C_0/N\quad\text{for some }v\in\mathcal V. \tag{7}
$$
The remaining actual losses occupy a union of a bounded number of intervals of total length
$$
             O\left(\omega+\rho\min\left(1,
                        (l_1/\min_j w_j)^\gamma\right)\right).   \tag{8}
$$
Indeed every interval $[d-E,d+C_0/N]$ retained in (6) stays inside a single continuity component after deleting the possible jump levels and the top in (2). The sum of the oscillations of $H$ there over the enlarged pressure range is bounded by (3). Adding $O(\omega)$ on both sides a bounded number of times proves (8). This bound includes all switches at equal score.

For example use [FaceMotion (2)](FaceMotion.md) outside its exceptional losses, and fix a tuple on the part where some minimizing test has $\Delta\ge W^{-1+2\xi}$. Its pressure interval has length $O(W^{1-\xi}/N)$ around $V_k$, with $E=O(W^{1-\xi}/N)$. If every positive length is at least $W^{1-\xi/2}/N$, (8) away from (7) gives $O(\omega+\rho W^{-\gamma\xi/2})$.

### An estimate without counting the tuples

Fix regular perturbations as in GridPressure once per set of discrete choices. Use **any finite collection** of the tables on one grid, and their common lower envelope $H_*$ of §3, using the full affine prices. Include only actual data from the loss range under study, so the total oscillation $A_0$ of the prices over these tables and all their laws is $O(1/\log k)$. Indeed a given affine price varies by $O(\rho)$ over its polytope and one value agrees with a loss in the range to $O(\omega)$. For a single tuple one has $A_0=O(\rho)$. At a point represented by a table of this collection, **both bounds** in (6) hold with $H_*$. The lower bound only weakens, and the upper bound follows from strict recovery at whichever table realizes the minimum. All laws and order data used for recovery have the uniform margins and bounds of PellComparison §3.

Fix a pressure interval of length $l_0$, a common upper bound $E$ at the points being tested, and $R>l_1=l_0+E+C_0/N$. Remove points having **any active level** of this collection in
$$
                         [d-E-R,\ d+C_0/N].                      \tag{9}
$$
All the remaining actual losses in the interval are covered by **one** interval of length
$$
                        O(\omega)+A_0 l_1/R .                     \tag{10}
$$
In fact take any two remaining pressures $d\le d'$. The active-level exclusion at $d'$ covers $[d-E,d'+C_0/N]$ because $R>l_0$. The preceding active level is at distance at least $R$ to the left of $d-E$ by (9) at $d$, or there is no such level. The upper endpoint lies in the finite domain because $d-E$ does and the top is active. Now (5) and the two bounds (6) give (10), also for the two values at one pressure.

For instance take the whole graph from PellComparison §1 and a single collection of all its extracted tables. Use $E=C\omega$ with $\omega=1/W^2$, and $R=W^{-2+\zeta}$ for any fixed $0<\zeta<1$. Outside losses of total length $o(1/\log k)$, an active level must occur in (9). Indeed the loss strips in that theorem already cost $k^{-1/2+o(1)}$. Apply (10) to its $k^{o(1)}$ pressure strips of length $O(\omega)$ to get total additional length at most $k^{o(1)}O(\omega+W^{-\zeta}/\log k)$. On the part with $\Delta\ge W^{-1+2\xi}$ use instead UnitDensity and PellComparison (2) with $l_0=O(W/N)$ and $R=W^{1+\zeta}/N$. The same calculation applies.

This gives a one-sided localization to the pressures of laws actually optimal among the tables at their own levels. It treats the changes of winning table together, even for very short event lengths. The number of active levels may still grow with the grid. The estimates neither bound continuous loss inside the uncertainty (7) at a fixed tuple nor exclude a quick passage near active levels in (9). A discontinuity of $H_*$ alone does not prove a discontinuity in the square.

## 5. Checks and background

The lift uses the elementary segment test for reverse convex constraints. For the general subject see H. Tuy, [Convex programs with an additional reverse convex constraint](https://doi.org/10.1007/BF00938217). The semialgebraic results used above can be found in Bochnak, Coste and Roy, [Real Algebraic Geometry](https://doi.org/10.1007/978-3-662-03718-8).

Run
~~~sh
python3 -B scripts/peak_paths/price_curves.py
~~~
The examples check the flat derivative and a simultaneous comparison of continuous prices and jumps under changing weights. With 200 envelopes of twelve tables each, the script also checks 9,778 secant comparisons between active levels, including 158 changes of the minimizing table. No computation is used to infer a property of the optimizer in the square.
