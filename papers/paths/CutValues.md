# Finitely many cut values and linear stability of row laws

At a fixed profile radius one may maximize the pressure over **all** cumulative laws without leaving the class of piecewise affine functions of the sites and angles. This is stronger than piecewise affinity for a fixed law. We also give a linear stability estimate, retaining the dependence on short event intervals. The proofs use convexity of each individual cut cost in the cumulative laws, even when some rows have negative weights.

## 1. A finite family independent of the lengths

Let $P$ be a nonempty compact polytope of laws in Euclidean space. For each $j=1,\ldots,m$ let $\mathcal A_j$ be a nonempty finite list. Write
$$
       g_j(u)=\min_{\alpha\in\mathcal A_j} q_{j\alpha}(u),
       \qquad D_w(u)=w\cdot g(u),\qquad V(w)=\max_{u\in P}D_w(u), \tag{1}
$$
where each $q_{j\alpha}$ is a **sum of squares of affine forms plus a constant**, allowing constant functions. The weights $w_j$ will be the lengths of open event intervals. The following assertions concern the actual vectors $g(u)$ and include all ties.

**Theorem 1.** There is a finite set $\mathcal B\subset g(P)$ containing $g(u)$ for every local maximizer on $P$ of $D_w$, simultaneously for **all** $w_j>0$. For every $w\ge0$,
$$
                              V(w)=\max_{b\in\mathcal B}w\cdot b. \tag{2}
$$
More generally, impose up to $d$ additional arbitrary affine inequalities on $P$. For positive weights the cut vectors of all local maximizers on these sections lie in a fixed semialgebraic set of dimension at most $d$, independent even of the extra inequalities. In particular a single linear bound on the mean-offset price gives only finitely many curves and points in cut-value space. For algebraic input to (1), the finite sets and curve descriptions can be taken over the real algebraic numbers.

Here and below we use the usual semialgebraic projection, choice and piecewise $C^1$ decomposition theorems, for example as in Bochnak, Coste and Roy, [Real Algebraic Geometry](https://doi.org/10.1007/978-3-662-03718-8). The following argument explains the dimension step to avoid any hypothesis of smoothness at a tie.

**Proof.** Classify $u$ by the relative interior of its face of $P$ and by the sets of minimizing indices $\mathcal I_j(u)$. These are finitely many semialgebraic conditions. At $u$ let $K$ be the linear space of directions $v$ parallel to this face such that
$$
  \nabla q_{j\alpha}(u)\cdot v=\nabla q_{j\alpha'}(u)\cdot v
             \qquad(\alpha,\alpha'\in\mathcal I_j(u),\ 1\le j\le m).
$$
Write $Tv$ for the vector of these common derivatives. Intersect $K$ with the kernels of the linear parts of the active extra constraints to get $K_0$, of codimension at most $d$ in $K$. For any $v\in K_0$, both signs of a sufficiently short straight segment are feasible, and only the active quadratics at $u$ can contribute to the minimum. Exactly on this segment,
$$
 g_j(u+t v)=g_j(u)+t(Tv)_j+\frac{t^2}2
           \min_{\alpha\in\mathcal I_j(u)}v^t H_{j\alpha}v,
             \qquad H_{j\alpha}=\nabla^2 q_{j\alpha}.             \tag{3}
$$
At a local maximum the weighted linear term vanishes. All the quadratic coefficients are nonnegative, so strict positivity of **each** weight forces every minimum on the right to vanish. For each $j$ at least one active Hessian therefore kills $v$. The sum-of-squares assumption gives
$$
                 H_{j\alpha}v=0\ \Longrightarrow\
                             \nabla q_{j\alpha}(u)\cdot v=0      \tag{4}
$$
for the individual quadratics. Indeed each linear part of a squared form vanishes on that kernel, which proves (4) also for a negative constant term. Thus $T K_0=0$. In fact for each $j$ one can choose a single active $\alpha_j$ with $H_{j\alpha_j}K_0=0$, since a real vector space is not a finite union of proper linear subspaces. Thus
$$
  \operatorname{rank}\big(v\mapsto(Tv,(H_{j\alpha_j}v)_j)
                                         \ \text{on } K\big)\le d. \tag{5}
$$

For each choice of face, active sets and selected $\alpha_j$, form the subset of $P$ given by the classification and (5). It is semialgebraic by matrix ranks, and uses neither $w$ nor any of the extra inequalities. On this set the image under
$$
                          u\longmapsto(g(u),(H_{j\alpha_j}u)_j)
$$
has dimension at most $d$. Otherwise a projection of that image onto $d+1$ coordinates contains an open set. Select preimages semialgebraically and restrict to a smaller open set on which the selection is $C^1$. Its derivatives belong to $K$, by differentiating the face equations and all active equalities. Differentiating the projected map composed with this selection now gives the identity of rank $d+1$ in contradiction to (5).

Take the finite union and project onto the $g$ coordinates. At $d=0$ a zero-dimensional semialgebraic set is finite. This gives $\mathcal B$ with all members attainable. Formula (2) first follows for positive weights, then by continuity for nonnegative weights. If only a subset of the weights is positive the local statement applies separately on this subset. The data of the construction are algebraic whenever the input is, by real quantifier elimination. $\square$

For general convex quadratics the kernel condition matters. On $[0,1]$ take $g_1=x,\ g_2=1-x$ with equal weights. Every point maximizes and the cut vector sweeps a segment. The proof also does not give finiteness of the **whole law**. For instance $g_1=x^2$ on $[0,1]^2$ leaves the second variable free. What it does fix at $d=0$ is the finite list of possible tuples of selected indices, cut values and Hessian images in (5).

## 2. Linear distance to a fixed requirement

We record the metric fact needed when lengths shrink. It applies even to convex quadratics with a linear term on their Hessian kernel.

**Lemma 2.** Let $P$ be a compact polytope and $Q_1,\ldots,Q_t$ convex quadratic polynomials. If
$$
                    Z=\{u\in P:Q_i(u)\ge0\text{ for all }i\}
$$
is nonempty, then for $u\in P$,
$$
               \operatorname{dist}(u,Z)
                        \le C\max_i(-Q_i(u))_+ .                 \tag{6}
$$
Here $C$ is for the **fixed** system, including the constants.

**Proof.** Include the affine inequalities of $P$ in the list, using two for an equality. Let $y$ be a nearest point in $Z$ and write $d=u-y$. Every $v$ with $\nabla Q_i(y)\cdot v\ge0$ on the active indices is a feasible direction of a short forward segment, by convexity and strict slack elsewhere. Thus $d\cdot v\le0$. By the polar cone formula,
$$
       -d=\sum_{i\in I}\mu_i\nabla Q_i(y),\qquad \mu_i\ge0 ,
$$
using an independent sublist of the active gradients. A dependence can be removed by subtracting a multiple in a sign that kills at least one positive coefficient.

There is a uniform bound $\sum\mu_i\le C_0|d|$ in such representations. Otherwise pass to $y_n\to y_*$ with one independent index set $I$ and normalize the multipliers to have sum one. In the limit we get nonnegative $\lambda_i$ of sum one satisfying
$$
                    \sum_{i\in I}\lambda_i\nabla Q_i(y_*)=0 .
$$
For every $i\in I$, $Q_i(y_n)=Q_i(y_*)=0$. Expand at $y_*$ and sum with these coefficients. The linear term cancels, leaving
$$
      0=\sum_{i\in I}\lambda_i (y_n-y_*)^t
                           \nabla^2 Q_i\,(y_n-y_*).
$$
Every term is nonnegative. Thus for $\lambda_i>0$ we have $\nabla Q_i(y_n)=\nabla Q_i(y_*)$ for every $n$. This is an exact dependence at $y_n$, a contradiction.

Now with $\epsilon=\max_i(-Q_i(u))_+$ the expansion at $y$ gives
$$
           |d|^2\le C_0|d|(\epsilon+C_1|d|^2).
$$
Absorb the last term at small distances. At distances bounded below, compactness bounds $\epsilon$ away from zero. This proves (6). $\square$

The fixed-system restriction cannot be dropped. The requirement $x^2\ge b$ at $x=0$ on $[0,1]$ with $b\downarrow0$ needs a displacement $\sqrt b$. We will use only finitely many fixed systems.

## 3. Uniform stability including small weights

Use (1) with the sum-of-squares hypothesis. Put $g_{\min}(w)=\min_j w_j$ for $w>0$. For a cut vector $b$ define the closed set
$$
                          Z_b=\{u\in P:g(u)\ge b\}
$$
with coordinatewise comparison.

**Theorem 3.** With a constant depending only on (1), if $w>0$ and $u\in P$ have gap $\gamma=V(w)-D_w(u)$, there exists $b\in\mathcal B$ and $u'\in Z_b$ with
$$
    0\le V(w)-w\cdot b\le C\gamma,\qquad
    g(u')=b,\qquad
    |u-u'|\le C\gamma/g_{\min}(w).                              \tag{7}
$$
One can retain a useful assertion without dividing by the shortest length. For every $\theta>0$ there is a member $Z$ of a fixed finite collection of nonempty compact sets of laws such that
$$
  \operatorname{dist}(u,Z)\le C\gamma/\theta,\qquad
     g_j|_Z\ \text{takes only finitely many fixed values
                      if }w_j>C\theta .                         \tag{8}
$$
In (8) one may restrict $Z$ further to laws having one fixed vector on all such coordinates while retaining the distance bound. The condition is vacuous on an empty list of coordinates.

**Proof.** Cover the nonnegative orthant of $w$ by the finitely many polyhedral cones on which a specified $b_0\in\mathcal B$ attains (2). Intersect each with $\sum w_j=1$, retaining the vertices $a_1,\dots,a_s$ of this section as generators. For $w$ in the cone write
$$
     w=\sum_{i=1}^s t_i a_i,\qquad t_i\ge0,\qquad
       \gamma=\sum_{i=1}^s t_i\,[V(a_i)-D_{a_i}(u)].              \tag{9}
$$
The equality holds because the same $b_0$ maximizes for all generators. Each summand is nonnegative. With $I=\{i:t_i\ge\theta\}$ let
$$
          Z=\bigcap_{i\in I}\{v\in P:D_{a_i}(v)=V(a_i)\}.
$$
This contains a law with vector $b_0$. Each requirement in the intersection is that **all** quadratics in the minimum defining $D_{a_i}$ be at least $V(a_i)$. They are convex as $a_i\ge0$. By (9) the largest violation at $u$ is at most $\gamma/\theta$. Lemma 2 gives the distance estimate, uniformly since there are only finitely many cones and subsets $I$. With $I$ empty take $Z=P$.

On the union $J_I$ of the positive supports of the selected generators, every $v\in Z$ maximizes the objective with weights $\sum_{i\in I}a_i$, positive on that union and zero elsewhere. Apply Theorem 1 to the restricted list to get finitely many possible values of $g|_{J_I}$. The omitted generators contribute less than $s\theta$ in each coordinate, so $J_I$ includes all $j$ with $w_j>s\theta$. Retain the vector at a nearest point. This proves (8).

Finally take $\theta=g_{\min}(w)/(2s)$. Now $J_I$ is the full list and a nearest point $u'$ has vector $b\in\mathcal B$. For the omitted generators,
$$
 \begin{split}
 V(w)-D_w(u')&=\sum_{i\notin I}t_i\,[V(a_i)-D_{a_i}(u')]\\
              &\le\gamma+C_2 s\theta |u-u'|\le C_3\gamma ,
 \end{split}
$$
using the fixed Lipschitz constants on $P$. Since $b$ maximizes a strictly positive objective, $g(v)\ge b$ implies $g(v)=b$. This proves (7). $\square$

In particular, for any linear price $c\cdot u$ the lower price among laws of gap at most $\gamma$ is bounded below by
$$
  \min_{\substack{b\in\mathcal B\\V(w)-w\cdot b\le C\gamma}}
           \min_{v\in Z_b} c\cdot v
                       - C|c|\gamma/g_{\min}(w).
$$
Only use the sets of attainable vectors in this formula. Neither a uniqueness assumption on the maximizing law nor a bound on inverse angles of active gradients is needed.

## 4. Application to the pressure of the square

Fix the order, partition, lifts and profile radius in [GridPressure §1](GridPressure.md). Use real sites $S$ and angles $y$, with reflection substituted. Work on a bounded region with the linear slot and time comparisons fixed, also ordering the height events of [OrderedPressure §1](OrderedPressure.md). One may use lower-dimensional regions for compulsory equalities. Discard intervals of zero length identically on the region. The law polytope $P$ consists of monotone cumulative laws with their endpoint values, reflections and the comparisons of [ImplementRows (1)](ImplementRows.md). It is fixed on this region and nonempty, for example by using a common symmetric law. Define
$$
                      V(S,y)=\max_{u\in P} D(S,y,u).
$$
On each open height interval $j$ between events the slots, retained rows and ordered choices of cut ranks are fixed. For each rank vector the signed cost is a sum, with nonnegative integer multiplicities, of terms
$$
       f_p(u)=\tfrac12\sum_{i=0}^{m_p}(u_{i+1}(p)-u_i(p))^2
                                                          -\tfrac12 .
$$
The $u_i(p)$ are affine in the chosen coordinates of $P$. This proves exactly the condition on individual quadratics in (1), with all order restrictions retained. The event lengths $w_j(S,y)$ are positive and affine. Thus
$$
                 V(S,y)=\max_{b\in\mathcal B} b\cdot w(S,y).     \tag{10}
$$
On the closure of the region we always mean its extension **from that region**. Formula (10) gives this extension without changing the list. Equality with another chamber at a row collision is unnecessary. All coefficients are algebraic at the seeds in question, and $\mathcal B$ depends only on the finite cut and law data. In particular the maximizing law need not be solved for again as the angles vary. One realizing law per vector suffices. The finer statement (5) at $d=0$ shows that each maximizing law admits a choice of one minimizing cut per event interval whose charged cumulative row entries have just finitely many possible joint values. Indeed the Hessian of a charged cut controls the full variation of every charged row. If a direction is in its kernel then the consecutive differences in that row all have zero change and the endpoint variations are zero. This remains true under reflection and restriction to the law coordinates.

For a cap on the affine price $B_k(C,u)$ of [PricedRows (2)](PricedRows.md), use Theorem 1 with $d=1$. This assertion concerns maximization of the **table** under that cap. The unconditioned maximum (10) and the stability estimates do not require that actual optimizers maximize the table.

There is also a finite piecewise affine description of $D_{\rm reg}(S)$ on any fixed domain of first coordinates as in [FiniteProfiles](FiniteProfiles.md), allowing separate lower-dimensional cells. Indeed the radius in Theorem 2 of that note is independent of the first coordinates. Enumerate the finitely many partitions into chains of equal $S$ and the bounded lifts of the finite rows. For a fixed $S$, regular angles are dense in each permitted open angular region, since the additional orbit restrictions remove countably many proper affine hyperplanes. Use the noncompulsory slot and time inequalities strictly. A regular tuple at an equality of height events can be approached with the same limiting value by the continuous length formula for fixed row order. Thus it suffices to use the closures of nonempty open angular regions in the fiber at $S$, with compulsory equalities retained. For each such fiber maximize the finitely many affine expressions (10) over a bounded polytope. Existence of the open fiber is a finite linear test on $S$ by elimination. Its vertices are drawn from finitely many affine expressions in $S$, each subject to linear feasibility conditions. Ordering the finitely many resulting values proves the claim. We make no assertion of continuity when a partition or a side ceases to be available.

## 5. A metric consequence for all small-loss global optimizers

Take $4\mid h$, $h>4$ and the graph of [PellComparison §1](PellComparison.md) including both traces, with $W=\sqrt{k/\log k}$. Use the extracted data $S^k,y^k,u$ of PricedRows. Uniformity of the finite partitions and radii is as in PellComparison §3. Work in any fixed lifted region of §4 encountered for arbitrarily large grids. Let $Y_*$ be the slice of its closure at the cheapest sites $S^*$, in the independent angles. All references to $V$ use (10) on this side.

**Corollary 4.** One has
$$
 \begin{split}
   &V(S^*,y)\le D_* \quad(y\in Y_*),\qquad
                          D_*=D_{\rm reg}(S^*),\\
   &\operatorname{dist}\!\left(y^k,
     \bigcup_{b\in\mathcal B}
       \{y\in Y_*: b\cdot w(S^*,y)=D_*\}\right)=O(1/W).            \tag{11}
 \end{split}
$$
The nonempty sets in this union are faces of $Y_*$, possibly the whole polytope. Even if one uses only a particular $b$ attaining (10) at the finite tuple, the distance to **its** face is $O(1/W)$.

**Proof.** The first inequality requires attention to the comparison of laws at moving sites. The region already contains regular tuples and its chain equalities persist at $S^*$. For any point of the slice approach it along segments from a tuple in the relative interior of the region, with regular angles. The segment parameters causing new forbidden orbit equalities can be avoided since at the initial point they do not hold. Use a regular initial point also at $S^*$ in the sense of avoiding its fixed sites, as in GridPressure §1. For any fixed law of $P$ apply the last part of GridPressure §4, moving the sites back to $S^*$ with the angles unchanged. This argument uses only the ordered sites tending to $S^*$ and regularity on the two lists. In a run of consecutive limiting site hits the signed row distances to the respective sites increase weakly, with negative and positive signs just outside the run. Exactly one comparison is missed. The minimal low update $u_i\mapsto\max(u_i,u_{i-1})$ commutes with the identity update at the missed comparison. Hence one can transfer the laws with changes only at rows approaching sites, on the reflected side as well. The coefficient of any such row tends to zero by the endpoint bounds, and the change of pure slot events in the height integral costs $o(1)$. Consequently the limiting value at the original law is at most $D_*$. This argument also covers collapsed intervals in the height ordering. Taking finitely many realizing laws proves the inequality for $V$.

For the second assertion, [DigitPrices Theorem 2](DigitPrices.md) gives $S^k=S^*+O(1/W)$. By PricedRows (3)–(4),
$$
            V(S^k,y^k)\ge D(S^k,y^k,u)\ge D_*-O(1/W).
$$
For a maximizing $b$ in (10) the linear inequalities of $Y_*$ at $y^k$ and the inequality $b\cdot w(S^*,y^k)\ge D_*$ are all satisfied to $O(1/W)$. Finitely many lists occur. For any list occurring arbitrarily far, boundedness and passage to a limit give a feasible point. Apply (6) to these fixed linear requirements in a bounding box, using both signs for any equalities. The feasible set is the stated face by the first part. This proves (11). $\square$

This gives the angular localization rate in every direction normal to a maximizing face. Splitting into finitely many regions does not cost a power of $k$. The dimension of the faces in (11), and the dependence of the pressure on the small changes of the first coordinates, matter for the remaining score problem.

### Checks

Run
~~~sh
python3 -B scripts/peak_paths/cut_values.py
~~~
This tests the finite-vector and one-price mechanisms on a two-variable example with eight pairs of signed quadratic costs. The differences within each pair are affine, so enumeration of arrangement vertices suffices there by convexity on the pieces. With rational arithmetic there are 31 vertices, 13 distinct winning vectors in the sampled directions and 63 extra maximizers on moving price sections. Direct comparisons cover 52,920 grid values and 26,497 price-restricted values. These illustrations are independent of the proof for nonlinear cut ties and do not assert any particular optimal packing.
