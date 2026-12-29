# Rounding a real motion inside a pressure face

A shift of order $W$ costs order $W^2/k$ in normalized loss. Fix the pressure face and physical bands as in [FaceMotion](FaceMotion.md). **Every real shift** in a polytope of that size gives a strict comparison, with a bounded rounding error in steps. The angle at the rounded point can be far from the initial angle. The same affine lower support for pressure still applies.

This gives a bound $k^{o(1)}/N$ on the **positive part** of $V_k-d$ outside a negligible set of losses. It also gives a collection of piecewise quadratic prices and piecewise affine vectors of centers, with two-sided estimates wherever the upper pressure error permits. The estimates use simultaneous competition of all the row laws.

## 1. A strict comparison on a real polytope

Fix the setting of [PellComparison §1](PellComparison.md), including the seed, $4\mid h$, $h>4$ and the graph of both traces. Thus
$$
 W=\sqrt{k/\log k},\qquad \rho=W/k,\qquad
 L\in[\eta/\log k,c/\log k],\qquad d=\Gamma(t)/(Ge).
$$
Take the finite data of [PricedRows](PricedRows.md) with the refinement of [PairedTests](PairedTests.md). Use the groups of [FaceMotion §§1–3](FaceMotion.md), before the extra subdivision in §4 there. Their number is at most $\exp(C\sqrt{\log k})$. Use $p$ for the integer shifts of the first centers of the independent chains from the group reference. Within chains use exact step $T$ and on the other half use reflection. Let $E'=Ne'$ as in GridPressure.

**Theorem 1.** The fixed bounds in the extraction can be chosen so that each nonempty group admits the following data.

* A polytope $\Pi$ in the space $K=\ker A$ of signed equalities and pins of FaceMotion, containing $0$ and all its $p$. It lies in $|q|\le C W$. Its constraint normals belong to a fixed finite list.
* A quadratic function $Q$ of the shifts, with Hessian between $c_1' I$ and $C I$, $c_1'>0$, and $|\nabla Q|\le C W$ on $\Pi$.
* An affine function $v(q)=V_0+\beta\cdot q/E'$ with $\beta$ in a fixed finite list.

At each graph point assigned to the group,
$$
             kL=Q(p)+O(W),\qquad V_k=v(p)+O(1/N),                \tag{1}
$$
where $V_k$ is maximum pressure over the laws at that tuple in the ordinary finite table. For **every** real $q\in\Pi$ there is an actual packing $Y'$ with centers within $C$ steps of the indicated real tuple and
$$
             \delta(Y')>t(v(q)-C/N),\qquad
                    k\mathcal L_k(Y')\le Q(q)+C W .              \tag{2}
$$
Center proximity in (2) is for the placements in the construction, which carry the prescribed core up to the grid error. No dependence of $C$ on $k$ or on the angular margins of the graph point is required.

### The pressure support

Recall [FaceMotion (4)–(8)](FaceMotion.md). On the given time order a common lower support for the maximum over all laws is
$$
                H(S,y)=H_0+B\cdot S+P\cdot y .
$$
It is exact at the data of the group. At $S^*$ the face $F$ where this support attains $D_*$ on the closed angular region is nonempty. The angular rows of the order constraints tight throughout $F$ give $A$. They involve a single coordinate or a signed sum of two, allowing a double coordinate. In particular
$$
           P|_K=0,\qquad F-F\subset K .
$$
Here the order includes all relevant time comparisons, gap and low memberships and auxiliary angle boxes. The affine support remains a lower bound regardless of changes in the finer subdivision by height events.

Use reference angles $y^0$ and sites $S^0$ in the group. The reference angles have distance $O(1/W)$ from $F$. At every group member
$$
  S^k=S^0+\mathcal T p/E',\qquad
       y^k=y^0+\zeta p-n+O(1/N),\qquad
       \zeta=T/N,\quad p,n\in K\cap\mathbb Z^{r_0} ,              \tag{3}
$$
with $r_0$ the number of independent chains. Take $V_0=H(S^0,y^0)$ and $\beta=B\mathcal T$. These give (1) for pressure.

The space $K$ has a basis of vectors $v_j$ with disjoint supports and nonzero entries $\pm1$. Indeed follow the signed relations in each connected component, dropping components with a pin or a negative cycle. The free root values are coordinates in this basis. In particular the integer lattice of $K$ is obtained by taking integral root values.

### Rounding to an interior angular point

Choose $y_*$ in the relative interior of $F$, fixed for the finite list data. Every order inequality that is not tight throughout $F$ has fixed positive slack there on the slice $S^*$. Choose a nearest $\bar y$ in $F$ to $y^0$ and write
$$
                        y_*-\bar y=\sum_j a_j v_j .
$$
There is a fixed small $\delta_0>0$ such that angular errors of at most $2\delta_0$ in each coordinate preserve all those positive slacks with room, also for sites tending to $S^*$.

For any $q=\sum_j q_j v_j$ in a box $|q|_\infty\le C_0 W$ choose integers $b_j,m_j$ with
$$
             |b_j-q_j|\le C_2,\qquad
             |\zeta b_j-m_j-a_j|<\delta_0 .                      \tag{4}
$$
Indeed a fixed initial segment of the irrational rotation by $z$ is a $\delta_0/2$ net. The same segment for $\zeta$ is a $\delta_0$ net for all large grids, and so is any translate, starting for example at $\lfloor q_j\rfloor$. Take
$$
                         p'=\sum b_j v_j,\qquad n'=\sum m_j v_j.
$$
The new actual first centers are the reference plus $p'$. Choose regular angles with the bounded perturbations in [GridPressure §1](GridPressure.md) and lifts $y'=y^0+\zeta p'-n'+O(1/N)$. Then $y'$ is within $2\delta_0$ of $y_*$ in maximum norm. For every time comparison tight throughout $F$ the angular change from $y^0$ in that comparison is $O(1/N)$, since $p',n'\in K$. Site changes from $S^0$ are $O(W/N)$. Any such comparison involving a mark that is strict at the reference has margin $\gg1/k$ there, by GridPressure §1. Thus its sign and the large margins in grid steps required for the strict construction persist. Compulsory equalities in the rows are identities. This treats both signs on the reflected chains.

Use the box above with $C_0$ large enough to include all actual shifts by FaceMotion. Intersect it in $K$ with the linear conditions that the **real** break margins
$$
                  T-(C_{i+1}-C_i)
$$
be at least $C_3$, using the specified lifts and copying $q$ through the real centers with reflection. This defines $\Pi$. Take $C_3$ greater than $2C_2$ plus the constant required in [PellComparison §3](PellComparison.md) for the fixed profile radius. The integer tuple has sufficient break margins after rounding. All pure endpoints have the prescribed order since the sites are averaged within chains and distinct chains remain strictly ordered. Cross comparisons of opposite ends have fixed limiting gaps as in PellComparison. Thus the new tuple is in the same time order. Only the time order is required of it. In particular its angles need not lie in the small relative-margin bins used for grouping actual data.

For uniformity, choose the break threshold **after** fixing a radius. For a bound $m$ on radii, adjustments and extraction constants take the maximum of the required thresholds for its finitely many lists, increased if necessary to at least $m^2$. The support faces and the net sizes here depend on those lists and the seed alone. In the diagonal choice of PellComparison §3 one can require this new threshold at radius bound $m$. If no fixed collection suffices, take a sequence violating the choices at $m\to\infty$, with thresholds nondecreasing. On a subsequence the actual radius and all required constants are fixed, and the breaks diverge. One uses the threshold for those **fixed** bounds, not the growing threshold. More precisely, at stage $m$ accept any of the first $m$ choices of fixed bounds with their own thresholds. A violating sequence for this union contradicts the extracted data. Group separately by the chosen bounds. This provides a uniform finite collection and ensures $0,p\in\Pi$.

Since $P$ vanishes on $K$, evaluation at the new data gives
$$
        V(S',y')\ge H(S',y')=v(q)+O(1/N).
$$
Here $S'$ denotes the averaged sites of the new tuple. We used $|p'-q|=O(1)$ and the analogues of (3) from the reference. In particular the maximum stays bounded below by a positive constant since $V_0\to D_*>0$. Use [GridPressure Theorem 2](GridPressure.md) with a maximizing law to obtain the strict inequality in (2).

### The price polynomial

Let $I_i$ be the reference center at first-half column $i$ and $q(i)$ the component copied through its chain. Use $p_I$ for the discrete price, separate from the vector $p$. With the notation of PricedRows (2) and [BandMinima §2](BandMinima.md) take
$$
 Q(q)=k\Big(\sum_{i<h/2}p_{I_i}-p_k^\circ\Big)
       +\frac{1}{c_1}\sum_{i<h/2}
        \left(k\Psi_{I_i}q(i)+\frac12\kappa_+(\pi(I_i))q(i)^2\right).
$$
All first-half indices start at zero. The curvature and gradient bounds follow from BandMinima (4), $|\Psi_{I_i}|=O(W/k)$ and the box size. In the physical interior, for every integral $|j|\le C W$,
$$
 k(\Psi_{I_i+j}-\Psi_{I_i})
          =j\kappa_+(\pi(I_i))+O(1+j^2/k).
$$
Indeed $\Psi$ is within $O(1/k)$ of $\psi$ there, the physical step is $(1/M,1/k)$ with $M/k=\sqrt3+O(1/k^2)$, and $\psi$ has bounded second derivatives in those interior neighborhoods by the differentiated boundary integrals of [PhysicalBands §3](PhysicalBands.md). Summation for both signs gives an error $O(W+W^3/k)=O(W)$ in $k$ times the price, including the difference between the sums of integers and the quadratic integrals. Thus $Q(p)$ gives $k$ times the uncorrected price to $O(W)$. All first moments cost $O(W)$ at this scale by the bounded radius. The PricedRows error costs $O(\log k)$, proving (1). For (2) apply the converse price calculation of PricedRows §4. The new increments are still $O(W/k)$ and rounding the polynomial argument costs $O(W)$. The centers used for this comparison can be chosen simultaneously even when the original angular data approach several sides of the order region. This proves Theorem 1. $\square$

## 2. A distribution bound on the pressure slack

Let $Q_0=\min_\Pi Q$. With uniform constants one has
$$
  kL-Q_0\ge C_4 W
       \quad\Longrightarrow\quad
       N(V_k-d)\le C_5\left(1+\frac{W}{\sqrt{kL-Q_0}}\right).     \tag{5}
$$
In particular, over **all** groups, for each $R\ge1$ the losses where $N(V_k-d)>C_6 R$ have a cover by intervals of total length at most
$$
            \exp(C_7\sqrt{\log k})\left(\rho+
                                 \frac{1}{R^2\log k}\right).     \tag{6}
$$
With $R=\exp(C_8\sqrt{\log k})$ and $C_8$ sufficiently large this is $o(1/\log k)$.

To prove (5), let $p_0$ minimize $Q$ and put $r=Q(p)-Q_0$. Strong convexity and the first-order inequality at $p_0$ give $|p-p_0|\le C\sqrt r$. By (1) and a sufficiently large $C_4$, $r$ is comparable to $kL-Q_0$. Choose
$$
           q=p+\frac{C_9 W}{r}(p_0-p)\in\Pi
$$
with $C_9$ larger than the sum of the price error constants in (1)–(2) and $C_4$ large enough afterwards. Convexity gives $Q(q)\le Q(p)-C_9 W$. The packing in (2) has loss strictly below $L$. For either trace this is impossible at strictly greater separation than $t(d)$. Therefore $v(q)-C/N<d$ and (1) gives (5). If (5) does not apply, $|kL-Q_0|\le C W$ by (1). These statements imply (6) by one interval per group.

In particular the positive slack is $O(\sqrt W/N)$ already outside intervals of total length $k^{-1/2+o(1)}$. The estimate with subpower numerator in (6) allows a larger exceptional set. Neither assertion assumes an upper error estimate for actual pressure relative to the ordinary table.

## 3. A real price frontier and the location of the centers

In one group use the real threshold $s=E'(d-V_0)$ and set
$$
 \begin{split}
     s_{\max}&=\max_{q\in\Pi}\beta\cdot q,\qquad
      \Pi_s=\{q\in\Pi:\beta\cdot q\ge s\},\\
     m(s)&=\min_{\Pi_s} Q,\qquad
      q(s)=\arg\min_{\Pi_s} Q\qquad (s\le s_{\max}).
 \end{split}
$$
Use $m(s)=+\infty$ beyond the domain. All constants below are uniform over the groups.

**Theorem 2.** The vector $q(s)$ is continuous piecewise affine and $m(s)$ is continuous piecewise quadratic on the domain, with bounded numbers of pieces. The Lipschitz constants there are respectively $O(1)$ and $O(W)$. Up to $\beta\cdot p_0$ both are constant. Above that value $m$ is strictly increasing with second derivative bounded above and bounded away from zero on the open pieces.

At any actual data with $d\le V_k+\epsilon$, $\epsilon\ge0$, let $R_0=1+N\epsilon$. There are fixed constants $C_{10},C_{11}$ such that
$$
 \begin{split}
   m(s-C_{10}R_0)-C_{11}W
        &\le kL\le m(s+C_{10})+C_{11}W.                         \tag{7}
 \end{split}
$$
One can also use the input $R_0=1+(s-\beta\cdot p)_+$ with enlarged constants. Whenever $s+C_{10}\le s_{\max}$,
$$
          |kL-m(s)|\le C W R_0,\qquad
                        |p-q(s)|\le C\sqrt{W R_0}.               \tag{8}
$$
If $s+C_{10}>s_{\max}$ then $|s-s_{\max}|\le C R_0$, and $p$ is within $O(R_0)$ of the entire maximizing face $\Pi_{s_{\max}}$ in the sense of distance to that set. We do not claim (8) at that end.

**Proof.** For a fixed grid the minimizer is unique. On the relative interior of a face of $\Pi$ containing $q(s)$, let $U$ be the linear space parallel to the face. If $s>\beta\cdot p_0$ the pressure constraint is tight, by taking a short segment toward $p_0$. If $\beta|_U=0$, the face occurs at a single such threshold. Otherwise $q(s)$ is the minimizer on the affine hull of the face intersected with $\beta\cdot q=s$. Indeed all small variations in $U\cap\ker\beta$ with either sign are feasible. This minimizer is affine in $s$, by orthogonal projection in the metric of the Hessian of $Q$. Its derivative is the least vector in that metric among the $v\in U$ with $\beta\cdot v=1$. There are only finitely many $U,\beta$, and the Hessian is uniformly bounded and positive definite. Hence the derivative norm is bounded above and away from zero in all these cases. The second derivative of $m$ on such a piece is the squared norm in the Hessian metric, with the stated bounds.

The vector is continuous, including at $s_{\max}$, by compactness, uniqueness and approximation of a feasible point at $s<s_{\max}$ by segments toward a point at $s_{\max}$ for thresholds approaching from above. The finite list of affine functions can change only at intersections or at the isolated thresholds just described. Identical functions may be combined. This proves all the regularity assertions, using $|\nabla Q|\le C W$ for the price bound and the segment toward $p_0$ for strict increase.

By (1) we have $\beta\cdot p\ge s-C_{10}R_0$. This proves the lower bound in (7). At the higher threshold apply (2) to the minimizing $q(s+C_{10})$ when it exists, taking $C_{10}$ sufficiently large to give a strict packing at $t(d)$. This proves the upper bound even for the right trace. By the Lipschitz estimate and (1),
$$
          Q(p)-m(s-C_{10}R_0)\le C W R_0
$$
when the higher threshold is feasible. Strong convexity at its lower-threshold counterpart gives $|p-q(s-C_{10}R_0)|\le C\sqrt{W R_0}$. Apply the Lipschitz estimate for $q$ if $R_0\le W$, and use the box directly otherwise. This proves (8). In the endpoint case the bound on $s$ follows from feasibility at the lower threshold. The distance estimate is the linear inequality error bound for the fixed normals, including $\beta$. To see uniformity in all the right sides, project onto $\Pi_{s_{\max}}$ and express the displacement from the projection to $p$ as a nonnegative combination of independent active outward normals. The sum of the coefficients is at most a fixed multiple of the displacement norm by finiteness. Taking the inner product with the displacement bounds its square by this sum times $C R_0$, as only the pressure inequality can fail. $\square$

## 4. Terminal faces and curved pieces

Two consequences help distinguish the unresolved cases. Take any common error bound $d\le V_k+\epsilon$ on the points being studied, with $R_0=1+N\epsilon=o(W)$. A point can also be tested using its individual error with an upper bound on the resulting $R_0$.

**Terminal case.** In the case $s+C_{10}>s_{\max}$, split the group into at most $(C R_0)^{C}$ classes so that $\beta\cdot p$ is constant within a class. The only extra data needed are some break margins in integer steps.

In fact choose the box in §1 with a further margin at least $W$ about all actual $p$. Every projected point in the proof of (8) for this case is then away from the sides of the box. Choose a projection onto $\Pi_{s_{\max}}$ and record its active break inequalities. Their rows together with the equations of $K$ span $\beta$, since both signs of a small vector annihilating them are feasible at a maximizer of $\beta\cdot q$. Each corresponding actual break at $p$ has size at most $C_3+C R_0$. Record those integers. The differences between shifts in any one class now annihilate every recorded row and belong to $K$. This proves the assertion. If $\beta$ already annihilates $K$ no further split is necessary. In particular when $R_0=k^{o(1)}$ the terminal cases give just $k^{o(1)}$ intervals of width $O(R_0/N)$ in pressure. The classes can still have many possible prices.

**Curved pieces.** In the case $s+C_{10}\le s_{\max}$, on any single interval of spacings where the actual $F_n$ is convex, the losses of the indicated graph points have a cover of total length at most
$$
                    \exp(C\sqrt{\log k})\,\rho\sqrt{W R_0}.       \tag{9}
$$
We can use just two intervals per quadratic piece and group. Indeed $t(d)$ is increasing and concave, so on this interval the actual normalized loss in $d$ is concave, since $F_n$ is nonincreasing and convex. Use interior points, adding any endpoints separately. This deals also with switches at an equal score. For three such points $s_1<s_2<s_3$ of one strictly curved piece, use the chord between the first and third in (8). Strong convexity of the quadratic gives
$$
                   (s_2-s_1)(s_3-s_2)\le C W R_0 .
$$
Let $s_1,s_3$ approach the extremes of the selected points on the piece. All selected thresholds are within $C\sqrt{W R_0}$ of one of those extremes. Apply (8) and the Lipschitz bound in Theorem 2. On the constant piece one interval of length $O(\rho R_0)$ suffices. Summing proves (9). In using an interval with endpoints take the one-sided limits from its interior on the same cover with closed intervals, treating any isolated other endpoint values as a set of length zero.

For example if some minimizing test has spread at least $k^{-o(1)}$ use [UnitDensity (1)](UnitDensity.md) to take $R_0=k^{o(1)}$ with a corresponding uniform bound. Then (9) is $k^{-1/4+o(1)}$ per convex interval, while the whole loss range has length $(c-\eta)/\log k$. This estimate does not bound the number of convex intervals. Continuous downward turns and genuine jumps both interrupt the argument with a chord. Nor does the curvature argument cover the terminal classes or the possibility of a large excess $d-V_k$ at concentrated cuts. For general data [WallCuts](WallCuts.md) still gives only a one-sided error $O(1/k)$ on this last excess.

### Replay

Run
~~~sh
python3 -B scripts/peak_paths/face_rounding.py
~~~
The checks use the actual rational conjugate steps for bounded angular nets, and synthetic signed restrictions and quadratic objectives for the rounding and projection calculations. On 40 Pell grids the script checks 12,000 root shifts and 36,000 signed equalities. On 504 quadratic sections it checks the normal inequality on 26,453 feasible half-grid directions and the chord bound on 31,920 triples. The existence of competitors in the square uses the analytic construction above.
