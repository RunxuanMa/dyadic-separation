# Physical separation and diagonal price variation

We use the ordinary even primitive levels and the loss units $\mathcal L_k$ of [DigitPrices](DigitPrices.md). Fix the seed. All assertions about bounded price or bounded loss are uniform for a fixed such bound. For the price we use $p_m=(P_m-\min P)/c_1$, and for the loss we impose $\delta(Y)\ge t^0$. Use $\pi(m)=(m/M,m/k)$ modulo one. Distances between indices are cyclic modulo $N$ unless otherwise specified.

## 1. A uniform exclusion at the conjugates

**Proposition 1.** For any two indices $m,m'$ of bounded price,
$$
        \operatorname{dist}_{N/2}(Tm+a+bT,m')\ge c k
                         \qquad (|a|+|b|\le ck) .                 \tag{1}
$$
In particular this holds for medians of any of the packings under consideration, including their reflected copies. It holds with the same order of margin for distance to a wall in physical grid coordinates, in either direction, at $Tm+a+bT$.

**Proof.** The half-period $N/2$ is a period of $P$ and leaves $\pi$ unchanged. All limit points at bounded price minimize $\Phi$, by [FourOrbits §2](FourOrbits.md). This applies to the medians by DigitPrices §2. The set $K$ of those minima is compact and disjoint from all walls by [InfiniteJumps §2.1](../square/InfiniteJumps.md). At every point of $K$,
$$
                  \psi=2\mathcal U_x+(2/s)\mathcal U_y=0,
$$
where $\mathcal U$ in the open unit square is the mean distance to the square. The multiplier $T$ on the index acts on $\pi$ by $(x,y)\mapsto(x,-y)$. If both a point and its image belong to $K$, reflection symmetry of $\mathcal U$ about $y=1/2$ gives $\mathcal U_x=\mathcal U_y=0$. This forces the center by strict convexity. The center comparison of [TwoOpen §8](https://github.com/RunxuanMa/dyadic-separation/blob/80b77bc/papers/bulk-jumps/proofs/TwoOpen.md) on the parallel branch excludes it. In fact, for $o=(1/2,1/2)$ and $\tau=1741/250$,
$$
           \Phi(o)-\Phi(o+(\tau/s,\tau))>.000216163 .
$$
The [integer interval certificate](https://github.com/RunxuanMa/dyadic-separation/blob/80b77bc/papers/bulk-jumps/certificates/diagonal_work.py) integrates the derivative in InfiniteJumps (7) along twelve segments. This is the only numerical input here. Thus the two compact sets are disjoint. An additive change by $a+bT$ moves each physical coordinate by at most $(|a|+|b|)/k$ for large grids. This proves the proposition. $\square$

One consequence is useful even for limits with collisions in *phase*. If $C_i$ are median indices adjusted by bounded offsets, a fixed number of steps of $1,T$ from any $TC_i$ stays at least $c'k$ indices from every $C_j$ and its fixed translates. In particular the short exceptional rows and the mass rows are disjoint on the actual grids. Their limiting phase sets need not be disjoint.

## 2. Bands and quadratic variation

Use the derivative
$$
       \kappa(x,y)=(s^{-1}\partial_x+\partial_y)\psi(x,y)
                   > .8/s
$$
in a neighborhood of $K$, by [PhaseCodes (9)](PhaseCodes.md). Write $\Psi_m=P_m-P_{m-1}$.

**Proposition 2.** At bounded price, uniformly for integers $|u|\le C\sqrt k$,
$$
 \begin{aligned}
      |\Psi_m|&=O(k^{-1/2}),\\
 P_{m+u}-P_m&=u\Psi_m+\kappa(\pi(m))\,u^2/(2k)+o(1).             \tag{2}
 \end{aligned}
$$
If $m,m'=m+u+vT$ both have bounded price and $|u|+|v|\le c_0 k$ for a sufficiently small fixed $c_0>0$, then
$$
                         |u|\le C_0(\sqrt k+|v|).                 \tag{3}
$$
In particular the indices of bounded price are covered by disjoint bands of width $O(\sqrt k)$ separated by gaps $\gtrsim k$. On a continuous path of packings of bounded loss a median cannot pass from one band to another in a fixed grid assignment and orientation.

**Proof.** In the interior $\Psi_m=\psi(\pi(m))+O(1/k)$ by PhaseCodes §3. The derivative of $\psi$ is continuous there, by the locally integrable second derivatives of the distance kernel, or the formulas in [ScoreSteps §1](ScoreSteps.md). Summing the first-order expansions in steps $(1/M,1/k)$ gives the second line of (2) with the indicated error, also for negative $u$. The replacement of $u(u+1)$ by $u^2$ costs $O(k^{-1/2})$. The first line follows by taking $u=\pm\lfloor\sqrt k\rfloor$ and using the lower bound on $P_{m+u}-P_m$ from the price. Varying by $vT$ costs $O(|v|/k)$ in $\psi$, and moving by $u$ along the diagonal changes $\psi$ by at least $c|u|/k$ in magnitude. This proves (3).

Take $v=0$ and join indices at distance at most $c_0k/2$. Relative to any chosen index of a component every other member lies within $C_0\sqrt k$ by induction along a chain, since the next distance is at most $C_0\sqrt k+c_0k/2$. This gives the bands. In a fixed assignment the array of positive masses varies continuously. Uniformly, all but $O(1/L)$ of the mass of each site is within $L$ indices of its median by [StrictLinks (1)](StrictLinks.md), and distinct sites are separated by order $N$. Taking $L$ fixed and large, all sufficiently nearby configurations have their medians within $2L$ of the old ones, up to relabeling. Indeed the mass in each old neighborhood stays greater than $A_*/2$, which excludes a missing neighborhood by the tail bound. Hence the list of bands with multiplicities is locally constant. This uses the same symmetry throughout the path. $\square$

## 3. All excesses at a fixed placement

**Proposition 3.** Prescribe a nondecreasing list $x_i^\infty\in\mathcal X$ for $0\le i<r$, and arbitrary phases $y_i$ modulo one. For **every** real $L\ge\sum_i E_i(x_i^\infty)$ there exist whole-atom packings of spacing at least $t^0$ on all sufficiently large grids with
$$
             x_i\to x_i^\infty,\qquad Tm_i/N\to y_i\bmod1,
                  \qquad \mathcal L_k\to L.                       \tag{4}
$$
The successor margins within the first half can all be taken to diverge.

**Proof.** Begin with the whole-atom construction attaining equality in DigitPrices Theorem 1. It has bounded prices. By (2), its $r$ quantities $\sqrt k\,\Psi_{m_i}$ are bounded. Move all first-half indices by the same integer $u$, with exact reflection on the other half. The common scaled amount $v=u/\sqrt k$ gives the following change of the sum of prices up to $o(1)$ on every fixed bounded range:
$$
             \frac{v}{c_1}\sum_i\sqrt k\,\Psi_{m_i}
               +\frac{v^2}{2c_1}\sum_i\kappa(\pi(m_i)).
$$
Its quadratic coefficient is bounded below by a positive constant. Choose $v$ on a fixed bounded nonnegative interval to give the desired nonnegative excess, then round $u$. This costs $o(1)$ more by (2).

Now use additional shifts of $o(\sqrt k)$ in descending order of shift size as $i$ increases. For example use disjoint consecutive blocks of length $\lfloor k^{1/4}\rfloor$ in reverse order with gaps of the same length. On each block $u'\mapsto u'T/N$ is asymptotically dense uniformly in translation by irrationality of $z$ and $T/N=z+O(N^{-2})$. These changes prescribe the phases in (4) and cost $o(1)$ by (2). Original successive margins were positive, so the new margins diverge. The ends of the half have limiting coordinates strictly inside $(0,1)$ and retain positive phase margins. The reflected list therefore gives whole atoms at $t^0$ by [EvenReturns §2](EvenReturns.md), and the price identity in DigitPrices (12) proves (4). $\square$

Thus even fixing **both** limiting phases of every median leaves a full half-line of possible limiting losses for feasible packings. This is a direct obstruction to counting jump losses by covering scores of all feasible packings at $t^0$. The conclusion concerns feasibility only. In particular these separated placements do not evade the necessary bounded link for strictly larger spacing in StrictLinks. For a cover of optimal values one must use competition between placements at the same spacing.
