# Saturated laws and cuts of zero available length

We compare a discrepancy on a finite Pell grid to a property **at exact saturation**, on a fixed finite list of real tables. Every cut in every minimizing assignment at positive height length must have zero available length in the exceptional case. The quantifier over ties matters. The result uses both the strict comparison on the actual grid and a way to project the law without paying the error from the motion of the sites.

## 1. A finite test and a projection estimate

Fix the hypotheses and finite data of [StepRecovery §1](StepRecovery.md) with $4\mid h$, $h>4$, and
$$
       W=\sqrt{k/\log k},\qquad \rho=W/k,\qquad
       \eta/\log k\le L\le c/\log k .
$$
Use both traces with the stated tolerance on the competitors. Write $p=(S^k,y^k)$ for the actual data, $u$ for the laws and
$$
  d=\Gamma(t)/(Ge),\qquad D=D_p(u),\qquad V=V(p)=\max_{v\in P}D_p(v).
$$
Here $D_p$ is the **ordinary signed integral** and $P$ is the polytope of the finite laws for this time order. Use $S^*,D_*$ and the tables on the closure from this side as in [PairSteps §1](PairSteps.md). Thus even at coincidences one keeps the order, taking intervening lengths to zero. We include all the finite marks, with zeros, and fix the order of all the height events too. All the bounds and lists below are independent of the grid, at fixed seed and margins.

Use bounded polyhedra in the sites and angles. Subdivide by the height regions of [CutValues §4](CutValues.md), the hyperplanes $S_i=S_i^*$ and the affine pieces of $V$ there, so $V$ is affine on each resulting polytope $B$. Take the finite list consisting of the vertices and the barycenters of **every nonempty subset** of vertices of each $B$. Retain elements $p_0$ of this list with
$$
                         S=S^*,\qquad V(p_0)=D_* .
$$
At such a point a law $v$ with $D_{p_0}(v)=D_*$ is called saturated. The requirement below will be used on a saturated law.

* On each event interval of positive length, take **all** minimizing nondecreasing assignments of its ordered marks to slots $P_x,\ldots,R_x$ of [ReserveCuts §1](ReserveCuts.md). For every assignment, every height in the open event interval and every internal cut, require that the available length of the cut is zero.                                                   (Z)

For instance if $P_x<R_x$ the first and last slots must both be used. For an internal cut between $i,i+1$ there must be two marks at equal time, one assigned to a slot $\le i$ and the other to a slot $>i$. Indeed in the ordered list the available length is the time difference between the first mark assigned beyond $i$ and the last one assigned at or before $i$, with the moving window ends substituted when necessary. Thus the cut must fall **inside** a time coincidence. This is a finite test on each law. It concerns the approach from the specified order even if a table with a different order is realizable at the same limit.

**Theorem 1.** For every actual point, set $\Delta=V-D\ge0$. There is a retained vertex and a saturated law $v$ there with
$$
                           |u-v|\le C\Delta.                       \tag{1}
$$
Outside intervals of $L$ of total length $k^{-1/2+o(1)}$ one has $\Delta\le C/k$. For such remaining points put
$$
          R=N(d-D)_+,\qquad r=\sqrt W .
$$
Then either $R\le C$ or, for some retained $p_0$ and saturated law $v_0$, all of the following hold.

1. Condition (Z) holds at $p_0,v_0$.
2. Put $\theta=A(1/R+1/W)$ with $A$ a sufficiently large **fixed** constant. There is a subset of vertices with barycenter $p_0$, all with first coordinates $S^*$ and value $D_*$. The actual point $p$ has distance $O(\theta)$ to their convex hull. In particular any equality of two ordered mark times at $p_0$ holds to $O(\theta)$ at $p$.
3. Throughout that convex hull the **same** $v_0$ is saturated, and
$$
                        |u-v_0|\le C\,\frac{R+r}{N\theta}.       \tag{2}
$$

Consequently if none of the retained data admit (Z), then off the stated loss cover
$$
                d\le D+C/N,\qquad |u-v|\le C\sqrt W/N             \tag{3}
$$
in (1). No assumption ruling out (Z) is needed to get (1). The price calculation of StepRecovery allows either projection in (1)–(2) at those remaining points with error only $O(1/k)$ in loss. The projection of the laws in (1) is at the **original indices**, with a saturated law used only to evaluate the price. We do not replace the actual angles by the barycenter in this assertion.

## 2. Proof

All suprema over the finite data are maxima. Use [CutValues (11)](CutValues.md) for the upper bound $D_*$ on the entire slice of each region being used. This includes orders in which several rows approach sites. By PricedRows, StepRecovery and WallCuts,
$$
            S^k=S^*+O(1/W),\quad d=D_*+O(1/W),
                      \quad d\le D+C/k\le V+C/k .
$$
For the last pressure comparison one can also use [EndCosts (8)](EndCosts.md) with [WallCuts (2)](WallCuts.md).

Write the actual data in a selected $B$ as $p=\sum \lambda_i p_i$, a convex combination of vertices. Since we cut by each site hyperplane, there is no cancellation in any site deviation on $B$. Finiteness thus gives total weight $O(1/W)$ to vertices off the slice. By affinity of $V$ the same bound holds for the total weight on vertices of the slice with $V<D_*$. Moreover
$$
                   \Delta=\sum_i\lambda_i
                       \big[V(p_i)-D_{p_i}(u)\big].               \tag{4}
$$
Every term is nonnegative. In particular a vertex having weight at least the reciprocal of the number of vertices is retained for large grids and has deficit at most $C\Delta$. At this vertex the saturated set is a nonempty intersection in $P$ of finitely many convex quadratic **lower** bounds. Use one assignment per event in all possible combinations, with coefficients given by the event lengths. The linear error bound [CutValues Lemma 2](CutValues.md) proves (1).

For the rate, by [FaceRounding (1), (5)](FaceRounding.md) outside one interval of length $O(\rho)$ per group, $N(V-d)\le C\sqrt W$. Indeed below the threshold of (5) the group quadratic differs from its minimum by $O(W)$ in $kL$ units, with the same error in (1) there. The number of groups is $\exp(O(\sqrt{\log k}))$. Hence off this cover
$$
                0\le \Delta\le C(R+r)/N,\qquad R\le Ck ,           \tag{5}
$$
which gives $\Delta=O(1/k)$. The bounds concern the graph in loss, without any choice of a continuous optimizing configuration.

Take $A$ large and $R$ greater than a sufficiently large fixed constant depending on $A$, so that $\theta$ is small. Use all vertices with $\lambda_i\ge\theta$ and take their barycenter $p_0$. This is a nonempty subset of retained vertices by the preceding weight bounds. At $p_0$ the deficit for $u$ is at most $C\Delta/\theta$, by (4). The same finite projection as before gives $v_0$ satisfying (2). By nonnegativity in (4), now for the barycenter and $v_0$, every selected vertex is saturated at $v_0$. The assertions on the convex hull follow by affinity and total omitted weight $O(\theta)$. Ordered time differences are affine, of fixed sign, proving the assertion about coincidences.

Suppose (Z) fails. At $p_0$ there is a positive event interval, a minimizing assignment at $v_0$ and an internal cut of positive available length somewhere inside it. Both the event length and the supremum of this available length have **fixed positive lower bounds** whenever positive, by the finite list. The latter supremum is the larger of its values at the two ends, using one-sided limits. For a fixed assignment these lengths at either end are nonnegative affine functions on $B$, using the same event from the chosen side. In passing back to $p$ both positive lower bounds thus persist with a factor at least $\theta$. The list and all costs on this lifted event are the same functions of the law. By uniform Lipschitz continuity, the excess of the lifted assignment at $u$ over the minimum on that event is at most $C\Delta/\theta$.

We can apply [ReserveCuts (3)](ReserveCuts.md), since the event has length at least $c'\theta\gg 1/k$ and the availability is at least $c'\theta$. This yields
$$
        R\le C_1/\theta+C_2 N\Delta/(k\theta)
          \le \frac{R}{A}\left(C_1+C_3(R+r)/k\right).
$$
All constants in parentheses are bounded independently of $A$. Choosing $A$ large gives a contradiction. This proves (Z) and the alternative. In (2) one has $\theta\ge A/W$ and hence $|u-v_0|=O(W/k)$. Since the price coefficients of first moments are $O(\rho)$ by [BandMinima (2)](BandMinima.md), this changes the price by $O(W^2/k^2)=O(1/k)$ or less. This proves the price assertions and the theorem. $\square$

## 3. Ties with different first variations

Suppose for the moment that at some saturated law at least one positive-length event has a **nonintegral** minimum cost. In the next section we give a range of orders and seeds where this is forced for every saturated law. The following conclusion needs neither a nonnegative row assumption nor a lower bound on the width of any cut.

Use only the first half of the chains as independent variables, expressing the other half by reflection. The polytope $P$ is given by order comparisons and endpoint values. In the minimal face at the law, the two-sided directions are the independent changes of the classes of fractional entries joined by tight comparisons. Equal values without a tight comparison path need not be moved together. Call such a class counted if one of its entries or its reflection occurs in a row counted by some minimizing assignment on any positive-length event.

**Lemma 2.** A nonintegral minimum on a positive-length event forces a tie with different first variations on some positive-length event. If (Z) holds, there must be either a triple coincidence, or an internal cut which can occur inside **two different coincidences at different times** at the same height, according to the choice of minimizing assignment.

More precisely, arbitrarily close to the given law there is a saturated law with the same minimal face, no new minimizing assignments, and the following rank property. On the coordinate space of the classes counted at the new law, the differences of gradients of two minimizing assignments on the **same** positive-length event, taken over all those events, span the entire dual space.

**Proof.** Take a two-sided direction annihilating all those differences. On each event the active quadratics have the same linear term along it. The sum of these common terms weighted by the event lengths vanishes by maximality in both directions. The second derivative of a row fee is nonnegative, and strictly positive if the row changes, since its endpoints are fixed. For sufficiently small displacements the strict slacks of the other assignments persist. Thus the displaced law is still saturated. At each event some minimizing assignment must have zero second derivative. The minimizing assignments having strictly positive second derivative cease to minimize.

If all gradients agreed within each event, use the direction increasing **all** fractional classes by one. Every minimizing assignment on the nonintegral event must use a row with a fractional entry, since whole rows have integer cost. Every such row changes in this direction (in the reflection the sign reverses). This contradicts the required zero second derivative there. At a tie with different gradients some mark is assigned to a different slot. Under (Z) a cut across which its assignment changes lies between coincident marks in both assignments. These coincidences either have different times or include at least three marks at the same time. Here marks at one time identically within a single chain have already been grouped as in the ordinary assignment problem.

For the rank assertion take a saturated law in a sufficiently small relative neighborhood minimizing the total number of minimizing assignments over the positive-length events. This preserves all previous strict slacks if the neighborhood is small enough. A nonzero direction supported on the counted classes changes a row in at least one minimizing assignment. If it annihilates all the differences, the preceding small displacement in this relative neighborhood contradicts minimality of the count. $\square$

## 4. Fractional charges are unavoidable on infinitely many orbits

Put $h=4m$, $s=\sqrt3$, $R_0=(s-1)/2$, $l=1+s$ and use the seed of [EvenReturns (1)](EvenReturns.md) with $q=b-h$, $J=2s/(sh-b)$ and $a=l-J$. Here $R_0$ is a height gap, independent of the discrepancy $R$ in §1. We assume
$$
  0<a<R_0,\qquad q-2>2m,\qquad
       n_0+2+2\lceil n_0/6\rceil\le2m,\qquad n_0=(q+1)/2 .        \tag{6}
$$
We also take $n_0>m$. These conditions hold at every sufficiently large order with $4\mid h$ and $0<a<R_0$, since $q/h\to s-1$ and $2(s-1)/3<1/2$. In particular there are infinitely many distinct applicable orbits by [PellComparison §6](PellComparison.md).

**Theorem 3.** At the cheapest sites $S^*$,
$$
                    D_*\ \ge\ 1.0008(R_0-a).                     \tag{7}
$$
For every saturated law on the slice, with $g(x)$ its ordinary minimum assignment cost at height $x$, one has
$$
   \int_0^1 \operatorname{dist}(g(x),\mathbb Z)\,dx
                           \ \ge\ \frac{.0008}{h}(R_0-a).             \tag{8}
$$
In particular some positive-length event has a nonintegral minimum. This forces fractional charges in every choice of the minimizing assignments and the ties of Lemma 2.

### Two paths at the same low price

The sites have jumps at $i=\nu m$, of sizes $R_0$ for $\nu$ even and $1/2-R_0$ for $\nu$ odd. For
$$
                        -R_0/2<x<R_0/2-a
$$
the available slots are $0,\ldots,q-1$. Use times between $.4$ and $.5$ in the first $n_0$ slots, and reflect by
$$
                  (i,\tau)\longmapsto(q-1-i,l-\tau)
$$
for the second part. This reflection is the one of [PathSupply §2](PathSupply.md) and sends a row phase to its negative. All these times are in $(-x,J-x)$, lying in their indicated gaps. Indeed $S_{i}\ge-R_0/2$ and $S_{i-q}\le-R_0/2$ on the given slots. The two time ranges are in increasing order.

Use two chains with $m$ and $n_0-m+2$ columns, one in each first-half block. The first has $m-1$ consecutive rows of fee one, in slots $0,\ldots,m-2$, the second has $n_0-m+1$ such rows in slots $m-1,\ldots,n_0-1$. To give $v$ rows on $v+1$ columns, take $u_i(j)=\mathbf1_{\{j\ge i-1\}}$ with columns numbered from one. In each chain choose the initial angle at the first indicated slot with time in the given open interval. Successive phases advance by $z$, giving the same time in successive slots. Choose the times strictly increasing between chains.

The remaining space in the second block suffices by (6) for $\lceil n_0/6\rceil$ pairs with the laws of [ExtraRows §4](ExtraRows.md). Each gives six consecutive fees at least $.0008$, starting in slots $0,6,12,\ldots$ respectively. These also use increasing times between pairs in the given interval. All row comparisons hold even if every link is low. Extra rows beyond the desired slots, if any, have nonnegative fees as well. Use single whole atoms for any remaining columns. The open choices can avoid all forbidden orbit coincidences with sites, other chains and reflections. Complete the construction by reflection.

At every indicated height there are two nondecreasing paths, using respectively the long chains and the pairs and continuing by their reflected rows. At the duplicated middle slot keep just the first half's row in each path. Every assignment charges at least one row of each path, by the cut rule of [PairSteps §2](PairSteps.md). Since no other charge can be negative, integration proves (7). This construction works at the very list $S^*$, so by ImplementRows any fixed positive pressure strictly below the right side of (7) can be exceeded with loss tending to zero.

### The obstruction to integer costs

Consider a fixed finite law on the same slice, allowing closures from the specified side. Let $B_i$ be the sum of positive parts of all fees in slot $i$ whose row is low on that side, taken with the common lift so that $B_{i+h}=B_i$. The descending intervals at each adjacent column pair of these rows have disjoint interiors by the low comparison and vertical monotonicity. The crossing estimate of [ThinPressure Lemma 2](ThinPressure.md) gives
$$
                  \sum_{i\bmod h}B_i\le h-m_*                    \tag{9}
$$
where $m_*>0$ is the number of chains including reflections. This estimate also holds using [PathSupply (2)](PathSupply.md). In particular some slot has $B_i<1-1/h$, since $m_*\ge4$.

For any nonevent height and any **interior** slot $P_x<i<R_x$, one may assign every time to that slot. Every row in that slot with eligible time is low since
$$
            \tau<J-x=l-a-x\le l-S_{i+1-q}.
$$
The inequalities persist on the relevant side by the open time margin. Thus $g(x)\le B_i$ for every such $i$. There are at least $q-2>h/2$ consecutive interior slots, so $g(x)\le(h-m_*)/(q-2)\le 2-1/h$ by (9).

We show that
$$
            X=\{x\bmod1:g(x)\ge1-1/h\}
$$
has measure at most $R_0-a$. Ignore the finite events. If $P_x=\nu m$ and $p(x+a)+1=(\nu+d)m$, then $d\ge0$ and the interval of interior slots starts at $\nu m+1$, of length $q-2+dm$. For the reflected height $x'=-a-x$ the same minimum is obtained. Indeed the slot and time reflection used above reverses both orders, preserves the row fees, and takes the end slots to one another. These statements hold on the chosen side because the reflected data were used at every grid. The interval of interior slots for $x'$ starts at $-(\nu+d)m+1$ and has the same length.

At every height of $X$ both intervals avoid the slot of $B_i<1-1/h$ modulo $h$. If $d\ge2$, even one interval covers the whole period. If $d=1$, the starts are separated by $m$ around the circle in the shorter direction, and their lengths exceed $3m$. Their union covers the whole period again. If $d=0$ and $\nu$ is odd, the starts are opposite and the lengths exceed $2m$. The only remaining case is $d=0$ and $\nu$ even. Further, both even residues of $\nu$ modulo four cannot occur among the heights of $X$, by the same opposite-start argument. Thus all these heights use **one and the same** gap of size $R_0$, with both $x$ and $x+a$ inside it, on the lift. This proves the measure bound.

Now $g(x)\le\mathbf1_X(x)+h\operatorname{dist}(g(x),\mathbb Z)$, by the definition of $X$ and the upper bound $2-1/h$. Integrating and using (7) proves (8). $\square$

## 5. Actual charges

Continue with (6). Let $\gamma$ be any paired coefficient vector of [PairedCuts (6)](PairedCuts.md) at the StepRecovery data, with $\gamma\cdot f(u)\le d+o(1)$. This includes a minimizing coefficient, since $\mathscr P_\infty\le D+C/k$ by StepRecovery (14) and $V\le D_*+O(1/W)$ by the vertex argument. It also includes the contact coefficient of [LoadCuts Theorem 1](LoadCuts.md) in its setting. Then
$$
 \liminf_{k\to\infty}
       \sum_b\gamma_b\operatorname{dist}(f_b(u),\mathbb Z)
                               \ \ge\ \frac{.0008}{h}(R_0-a).    \tag{10}
$$
In particular at every such point on sufficiently large grids at least one row has a charge bounded below and a fee bounded away from the integers, with uniform positive bounds for the fixed data. For the contact comparison this applies at genuine jumps as well as on the regular portions specified in LoadCuts. No hypothesis about the size of the paired discrepancy is needed.

**Proof.** Pass to fixed finite lists and order and converging sites, angles and law. The limit is saturated on the $S^*$ slice since $V\le D_*+O(1/W)$ and $D\ge d-C/k$. The signed integral on this order, also with $\operatorname{dist}(g,\mathbb Z)$ in place of $g$, is continuous up to the closure. Apply (8).

More explicitly, [ChargedRows Lemma 2](ChargedRows.md) writes $\gamma$, up to $O(1/N)$, as the integrated multiplicities of ordinary assignments, allowing mixtures. The total excess of the assigned costs over the ordinary minima is $o(1)$ by the hypothesis and $D\ge d-C/k$. For an assignment of cost $Q$ and multiplicities $n_b$,
$$
        \operatorname{dist}(g,\mathbb Z)
          \le Q-g+\sum_b n_b\operatorname{dist}(f_b(u),\mathbb Z).
$$
Integrate and pass to the limit to get (10). The row list and all coefficients are uniformly bounded, giving the last claim. $\square$

The rank statement of Lemma 2 concerns the assignments at a saturated law. We have not identified those gradients with the gradients of every active constraint on an actual grid. In particular neither a positive charge nor a tie establishes a discontinuity of the globally optimal score.

### Replay

Run
~~~sh
python3 -B scripts/peak_paths/saturated_cuts.py
~~~
The [checks](../../scripts/peak_paths/saturated_cuts.py) use the quadratic field for seed selection, integers for the six fees, 1,479,824 path steps and 3,920 reflected intervals at 196 admissible orders up to 10,000. The assignment tests include signed fees, 759 minimizing choices and 105,184 lifts of available lengths. These are checks on the finite formulas. The result for infinitely many orders and all sufficiently large grids on each uses the proofs above.
