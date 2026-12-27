# One lattice step at the first connection of the corners

The two comparisons below go in opposite directions. For a decrease of the physical side by less than one, a triangular patch moves in at each passage. For an increase by slightly more than one, each passage admits one extra column. In the limit the comparisons agree at one step. The argument uses only the local estimates in [MidpointStrip](MidpointStrip.md). In particular it does not require a crystal with the same phase in two different parts of the square.

## 1. A microscopic law for the actual optimal value

Use $\alpha=\sqrt3/2$, $s=\sqrt3$, $\ell=1/t$, $a=\alpha nt^2$, $z=\tfrac12\log a$, and
$$
  d=a-a_*,\qquad e=t\log n,\qquad
  \Phi_n(z)=F_n(t)/n^2,\qquad t=\exp(z)/\sqrt{\alpha n}.
$$
Let $V_a,\tau_a,\rho_a$ be the continuous potential, threshold and optimizer in the unit square $Q=[-1/2,1/2]^2$. Write
$$
 D(z)=\frac1a\int_{-1/2}^{1/2}(V_a(0,y)-\tau_a)_+\,dy,
 \qquad
 q(z)=\int_Q \nabla V_a(u)\cdot(P(u)-u)\rho_a(u)\,du,
$$
where $P(u)$ is a nearest corner. This is the corner scaling term in [NeckBudget (5)](https://github.com/RunxuanMa/dyadic-separation/blob/544edbc/papers/bulk-jumps/proofs/NeckBudget.md), with the argument of $D$ changed to the log coordinate. Both functions are locally Lipschitz by the potential and optimizer comparison in MidpointStrip §1. We use
$$
      n\to\infty,\qquad d\to0^+,\qquad e=o(d^2).                  \tag{1}
$$
For distance $u\ge0$ in units of one physical lattice step define
$$
 p(u)=\frac2s\sqrt{u-u^2/4}\quad (0\le u\le1),\qquad
 P_+(u)=\lfloor u\rfloor+p(\{u\}).
$$

**Theorem 1.** For every bounded interval in the real line the functions
$$
          B_n(x)=\frac{\Phi_n(z)-\Phi_n(z+tx)-txq(z)}{2tD(z)}     \tag{2}
$$
are subsequentially compact for uniform convergence, even though the finite functions can have discontinuities. Each limit on $\mathbb R$ satisfies $B(0)=0$ and
$$
 \begin{split}
                B(x+1)&=B(x)+1,\\
  1-p(1-u)\ \le\ B(x+u)-B(x)&\le p(u) \qquad(0\le u\le1).       \tag{3}
 \end{split}
$$
In particular $B(x+u)-B(x)\ge u/3$ for every $u>0$. The same conclusions hold with either endpoint value replaced independently by a right trace, with an error tending to zero in (2). The normalized extra loss in **every** interval of one step tends to one. For a step of any fixed length it lies between the corresponding integer plus the two fractional bounds. This is a law for loss including continuous motion. It does not decide the share carried by genuine jumps.

### Potential scales

Let $M$ be a wall midpoint, $A=\partial_\nu V_{a_*}(M)>0$ for the outer normal, and
$$
             D_0=V_a(M)-\tau_a,\qquad H_0=\ell D_0/A .
$$
By [MidpointResponse §§1–2](https://github.com/RunxuanMa/dyadic-separation/blob/544edbc/papers/bulk-jumps/proofs/MidpointResponse.md), $D_0\sim c_*d$ with $c_*>0$. Only the weaker estimate $D_0\asymp d$ is needed below. Direct integration at the two wall ends of the midline gives
$$
            H_0\asymp\ell d,\qquad
            D(z)=(1+o(1))\,\frac{A H_0^2}{a\ell^2}.              \tag{4}
$$
The continuous normal derivative tends uniformly to $A$ in magnitude in shrinking neighborhoods by continuity of the densities in $L^1$, the inverse-distance bound and symmetry. For a closed or right-trace optimizer $X$ let $X_i$ be the unit-square positions and $g_i=\nabla_{X_i}S$. Then
$$
 q_X=\frac1{n^2}\sum_i g_i\cdot(P(X_i)-X_i)=q(z)+O(e),\qquad
 \max_{P_i\in Q}\frac1{n^2}\sum_i g_i\cdot(P_i-X_i)=q(z)+O(e).
                                                                    \tag{5}
$$
Indeed $g_i/n$ approximates $\nabla V_a$ uniformly to $O(e)$ by MidpointStrip §1. The maximizing sign for each continuous component is the sign of its coordinate by symmetry and convexity. The resulting integrand with absolute values is uniformly Lipschitz. Use the cell spreading and total variation bound of [PopulationThreshold §4](../square/PopulationThreshold.md).

All these estimates hold with $z$ changed by $O(t)$, in which case $q$ changes by $O(t)$ and $D$ by $o(D)$. In particular (5) can always be used with error $o(d^2)$.

## 2. Nearly perfect local strips

Take $R^2$ a large fixed multiple of $d$ and $L=\ell R,H=\ell R^2,G=1+H^2/L$ as in MidpointStrip. Thus $H\asymp H_0$, $G=o(H)$. Use its empirical potential $U$, rectangle $B$, local threshold $\lambda$ and saturated completion at any wall midpoint. In this paragraph $B$ denotes only the rectangle. In physical coordinates, uniformly for $|x|=o(L)$, $0\le y\le C_B H$,
$$
           U(x,y)-\ell\tau_a=A(H_0-y)+o(H).                      \tag{6}
$$
This follows from the continuous derivatives, the tangential quadratic bound and $O(\log n)=o(H)$ in the empirical potential comparison. On $|x|\le\eta L$ the error may instead be taken as $C\eta^2 H+o(H)$.

We claim
$$
                        \lambda=\ell\tau_a+o(H).                 \tag{7}
$$
If $\lambda$ is higher by at least $\epsilon H$, choose a small fixed $\epsilon'>0$ relative to $\epsilon$ and $H_0/H$. A strip of depth comparable to $\epsilon'H$ just above the level in (6), in $|x|\le c_{\epsilon'}L$, has $U-\ell\tau_a$ between $\epsilon'H$ and $3\epsilon'H$. It contains at least $c_\epsilon LH$ old points up to a unit enlargement by the covering estimate of MidpointStrip. They cost at least $c_\epsilon LH^2$ in the negative part of (4) there. If $\lambda$ is lower by at least $\epsilon H$, use the corresponding strip with $U-\ell\tau_a$ between $-3\epsilon'H$ and $-\epsilon'H$. None of the covering points of the completion is old, again costing at least $c_\epsilon LH^2$ in (4) there. Both contradict $G=o(H)$. This proves (7).

### A choice of the cuts

For fixed $c'>0$ and a fixed finite number of cuts we may choose centers $b=o(L)$ separated by distances much larger than $H$. Prescribe for each center finitely many lines $x=b+a_1+a_2 y$ with bounded fixed coefficients, including the vertical if desired. In every fixed-width tube around these lines, for $0\le y\le(1-c')H_0$, the following holds as $n$ tends to infinity.

* There are no added sites. All triangle and outer wall switch errors $\eta_T,b_e$ have sum $o(1)$.
* Uniformly in the tube, bounded sets of old sites are within $o(1)$ of sites of **one translate per set** of the unit triangular lattice with a horizontal edge. For this assertion the set can have any fixed diameter. At depths between $c'H_0$ and $(1-c')H_0$ the local correspondence is complete in both directions, allowing fixed buffers at the edges of the tube.

To prove this, first average the weighted sums in MidpointStrip (4) over $b$ in intervals of length $\eta L$ near zero separated by comparable gaps. Each item is used for a bounded length, so a sum $O(G/\eta)$ suffices per center. By (6)–(7) the weight in the required range is at least $c(c')H$ for small $\eta$. Let $\eta\downarrow0$ sufficiently slowly that $G/(\eta H)\to0$ and $\eta L/H\to\infty$. The tubes may be given any fixed additional buffers, starting the argument with $c'/2$.

To verify the second assertion, connect the relevant Voronoi edges to the outer wall in their tubes as in [WedgeOpening §2](WedgeOpening.md), widening the tubes by a fixed amount according to the slopes. This gives angular error $o(1)$ modulo $\pi/3$ all along the tubes. Each dual edge has length $1+o(1)$, also for a switch by the equality cases of the switch estimate in MidpointStrip §2. In a bounded region any two sites are connected by boundedly many such edges by following the cells on their segment. Thus after an overall translation the limiting local positions are lattice sites. Away from the wall all lattice sites in any smaller fixed ball occur. For instance every interior star with complete unit buffers has exactly six neighbors when the errors are small, since its angles are $\pi/3+o(1)$. Iterate from a nearest site, available by saturation, taking the buffers large enough for the given ball. This proves completeness.

## 3. Losing a fraction of a step

Suppose $z$ increases by $h=t u_n$ with $0<u_n\to u<\infty$. We first prove
$$
 \limsup\frac{\Phi_n(z)-\Phi_n(z+h+)-h q(z)}{2tD(z)}
                       \le P_+(u).                                 \tag{8}
$$
Here $z+h+$ denotes a right trace. Split $u$ into a finite list of strictly positive numbers $u_i<1$. We will obtain $\sum_i p(u_i)$ in place of $P_+(u)$. Taking pieces arbitrarily close to one with a final remainder, using $p(0)=0$, then gives (8).

Use the four passages. At each wall take one wedge per piece, in order along the wall, with the cuts of §2 and shape
$$
                       |x-b_i|<4+y/\beta,\qquad 1<\beta<s .
$$
Use the wedges for $0\le y\le C_B H/2$. There are no sites near the artificial deep ends by (6), and the wedges are disjoint. In the shallow strip $|x|\le L$ assign each intervening group an anchor on the wall. In unit tangential coordinates the anchors start at $-1/2$ and increase by $u_i/u$ across wedge $i$, ending at $1/2$. Give the wedge itself the mean of its adjacent anchors. Outside the strips assign the nearest corner. This prescription agrees with it at either tangential end. Pairs of bounded physical distance with different anchors can occur only at the sides of wedges, since all four midline strips are empty away from their two passages.

Move wedge $i$ inwards by a physical distance
$$
  w_i>\sqrt{u_i-u_i^2/4}
$$
chosen arbitrarily close to the indicated value and less than one. Use this move up to depth $(1-c')H_0$ and a move of five at greater depths. Leave all other points unmoved at this stage. Now expand each group about its own anchor by $\exp(h)$. In original unit coordinates the result for a site $X_j$, an anchor $P_j$ and a physical move $v_j$ is
$$
                  X'_j=P_j+\exp(h)(X_j+v_j/\ell-P_j).
$$
The square contains the result. Sites with corner anchors are in the corresponding half-squares up to $o(1)$ in unit coordinates, and sites with noncorner anchors are near the midpoint of the corresponding wall. Normal displacements there are inward.

### Checking the cuts

After dividing differences by the expansion factor, in physical lengths a crossing pair suffers a tangential change of magnitude
$$
             D_i^{\rm cut}=\ell(1-\exp(-h))\frac{u_i}{2u}
                                         \ \longrightarrow\ u_i/2.
$$
Across a given side write $r_x$ for the absolute old tangential difference and $v$ for the outside depth minus the inside depth. Then $v\le\beta r_x$. To threaten separation one needs $r_x\le1+D_i^{\rm cut}$ and $|v-w|\le1$ for the shift $w$. The move of five is therefore safe. For a small shift all such pairs lie in fixed tubes about the two sides. Their limiting difference is a triangular lattice vector by §2. Write $D_i=u_i/2<1/2$. The only limiting possibilities for $r_x$ are $0,1/2,1$. If zero, $v\le-s$ since the vector is nonzero. If $1/2$, then $v\le-\alpha$ since $\beta<s$. If one, $v\le0$ for the same reason. In the last two cases the limiting squared distances are bounded below respectively by
$$
         (1/2-D_i)^2+(\alpha+w_i)^2,\qquad
         (1-D_i)^2+w_i^2 ,
$$
both strictly greater than one. This excludes even sequences of violating pairs. Distances on the same wedge do not decrease before expansion since the inward move is nondecreasing with depth. Distances of all other pairs with equal anchors are unchanged before expansion. Consequently the final configuration has the required separation.

### Score

The anchors differing from nearest corners affect (5) by $o(d^2)$. Indeed they differ only tangentially within $|x|\le o(L)$, $y\le C H$, where the tangential component of $g_i/n$ is $o(R)$ by symmetry and the empirical potential estimate. The affected fraction is $o(RH/\ell)=o(R^3)$. The score is convex in the whole tuple, so its loss is at most the negative first-order change. The anchor part therefore costs at most $h q(z)+o(td^2)$ after normalization, since $h^2=o(td^2)$.

Per wedge there are at most
$$
                   H_0^2/(\alpha\beta)+o(H_0^2)
$$
small shifts by the area of the triangle and the packing cells. By (6) and the lower potential bound for old sites, no site in the wedge has $y>H_0+o(H_0)$. Thus there are at most $O(c'H_0^2)+o(H_0^2)$ large shifts. The normalized inward force per site is $(A+o(1))/n$. By (4) the small shifts in one wedge cost at most
$$
 \frac{\exp(h)(A+o(1))w_i H_0^2}{n\ell\alpha\beta}
               =\left(\frac{w_i}{\beta}+o(1)\right)tD(z).
$$
The large shifts cost $O(c'tD(z))+o(tD(z))$ per wedge. Use four copies, let $c'\downarrow0$, $\beta\uparrow s$ and take the infimum of each $w_i$. This yields $\sum_i p(u_i)$ in (8). For the right trace carry out this comparison at increases $h'>h$ with $h'-h=o(td^2)$ and take monotonicity. This proves (8). The bound with zero on the right for $u_n\to0^+$ follows as well by using a single wedge with a fixed arbitrarily small positive shift and $D_i=0$. In that case the same lattice test works, since $v\le0$ at $r_x=1$ and the small shift is positive.

## 4. Gaining a little more than one step

Take $u=1+\epsilon$ with $0<\epsilon<1/10$ fixed, $h=tu$. We show
$$
 \liminf\frac{\Phi_n(z)-\Phi_n(z+h)-h q(z)}{2tD(z)}\ge1.          \tag{9}
$$
Start with the closed optimizer at $z+h$. In this section quantities for that optimizer carry primes if needed. Its physical side is $\ell'=\ell\exp(-h)$, so $\Delta=\ell-\ell'=1+\epsilon+o(1)$. Place the four corner groups without change of physical scale at the corresponding corners of the larger square. In each passage use a vertical cut at $b=o(L')$ (in local wall coordinates) for assigning the two groups. That is, in unit coordinates shrink about the selected corners by $\exp(-h)$. At a cut, old pairs on opposite sides gain $\Delta$ in tangential separation. All pairs with different translations that might be close are of this type, by the empty central regions. Thus separation is preserved. By convexity and the estimate for changing the anchor in §3, the gain so far is at least $h q(z)+o(td^2)$. Without inserting any sites this same argument, using the exact midlines, gives the lower bound **zero** in place of one in (9) for every bounded nonnegative $h/t$.

We insert one site per horizontal row in most of each cut. The small extra space $\epsilon$ will handle the vertical staggering. Fix $0<c'<1/4$ and $0<\xi<1/100$, arbitrarily small. Use §2 with vertical tubes at the four walls, at physical depths
$$
                c'H_0'\le y\le(1-c')H_0' .                       \tag{10}
$$
We can in addition take the number of old sites within tangential distance $\xi$ of a cut, within these depths enlarged by ten, to be at most $C\xi H_0'$ per passage. Indeed for an averaging interval of length $\eta L'$ from §2, only $O(\eta L'H_0')$ old sites can contribute, each for a length at most $2\xi$. Use the two nonnegative averages simultaneously. Avoid exact ties.

In the old configuration mark every pair straddling $b$ at these depths with horizontal difference in $[.9,1.1]$ and vertical difference of magnitude at most $.1$. Use midpoint depth for the depth test. The marked pairs have counting density $1/\alpha+o(1)$ in the following sense. In each subinterval with length a fixed positive fraction of $H_0'$ the count equals its length divided by $\alpha$ up to $o(H_0')$. To check this even when the cut runs arbitrarily close to sites, use the complete local matching from §2. In a fixed box of height $K$ about the cut, the matching rows have strictly ordered horizontal coordinates. Each row has exactly one pair across the cut, and no pair between different rows can pass these tests. The count differs from $K/\alpha$ by $O(1)$ with an absolute constant once $n$ is large depending on $K$. Divide into such boxes, then let $K$ tend to infinity. This also gives the corresponding Riemann sums for continuous functions of $y/H_0'$.

Discard marks within five in depth of any old site at tangential distance at most $\xi$ from the cut. This costs $O(\xi H_0')$ marks by separation. At each retained mark with old midpoint $(m,y)$ insert a point in the expanded passage at
$$
                      (m+\operatorname{sgn}(m-b)\epsilon/4,\ y). \tag{11}
$$
Tangential coordinates here are centered both before and after the placement, so old sites shifted by $-\Delta/2$ on the left and $\Delta/2$ on the right. Normal coordinates still start at the wall.

Here is the full local distance test for (11). Any possible collision is in a fixed buffer where §2 gives a horizontal triangular lattice in the limit. No old site at any relevant row is on the limiting cut, since we discarded the nearby marks. In the row of a retained mark let the old left endpoint be at $b-r$, with $0<r<1$. In the ideal lattice $m-b=1/2-r$ and the adjacent rows have $r$ changed by $1/2$ modulo one. The discard rule keeps $r$ away from $0,1/2,1$ in the limit, so (11) has a definite sign. On its own row distances to old sites are at least $1+\epsilon/4$. If $r<1/2$, in either adjacent row the left and right old endpoints before shifting are $b-r-1/2,b-r+1/2$. After the shifts the nearer horizontal difference from (11) is $1/2+\epsilon/4$. The case $r>1/2$ follows by reflection. Consecutive new sites have horizontal difference $1/2+\epsilon/2$ since the signs alternate. In both comparisons the vertical difference is $\alpha$. More distant rows have vertical difference at least $2\alpha$. All required distances are strictly greater than one in the limit, proving feasibility for large $n$.

### Returning to the prescribed population

There are $O(H_0')=o(\ell')$ insertions. Remove that many old sites with original unit-square empirical potential at most $\tau_{a'}+O(e)$. To justify availability, the upper level-band count by packing cells in [PopulationThreshold (8), (10)](../square/PopulationThreshold.md) bounds the number above $\tau_{a'}+C t'$ for the **continuous** potential by $n-c\ell'$ for large $C$. Then use the empirical approximation. The placement of the old sites changes that potential by $O(t)$, and this also bounds the effect of the horizontal shifts of the new sites when evaluating the original unit-square potential. Quadratic terms from the replacements divided by $n^2$ are $O((H_0'/n)^2)=o(td^2)$.

By (6) the net contribution per inserted point, after charging one deletion, is bounded below by
$$
           \frac{A(H_0'-y)}{n\ell'}+o(d/n)
$$
uniformly in (10). The Riemann sum and the discarded count give per passage at least
$$
       \frac{A(H_0')^2}{2\alpha n\ell'}
                      (1-O(c'+\xi)+o(1))
           =\tfrac12 tD(z)(1-O(c'+\xi)+o(1)).
$$
Here $H_0'/H_0\to1$ by the Lipschitz dependence of the potential, and (4) applies. Use the four passages, then let $c',\xi\downarrow0$ to obtain (9).

## 5. Passage to limits

For any bounded real sequences $x_n\le y_n$ with $y_n-x_n\to u$, (8) and the corner placement without insertion imply
$$
 0\le\liminf[B_n(y_n)-B_n(x_n)]
      \le\limsup[B_n(y_n)-B_n(x_n)]\le P_+(u).                   \tag{12}
$$
Indeed recenter at $z+t x_n$, whose own separation has ratio tending to one to $t$. The change in $q$ costs $O(t^2)=o(tD)$ by (1). Increasing the spacing by an arbitrarily small positive amount gives the same estimate at right traces, including $u=0$. Equivalently one can use [WedgeOpening (1)](WedgeOpening.md) for the vanishing single jumps. Since $P_+$ is continuous and vanishes at zero, diagonal extraction on rational arguments and (12) give locally uniform subsequential convergence to a continuous nondecreasing function $B$.

At $u=1$ the upper bound is one. At $u=1+\epsilon$ the lower bound is one by (9) with an arbitrary recentering, since the side increment still tends to $1+\epsilon$. Letting $\epsilon\downarrow0$ shows $B(x+1)-B(x)=1$. Applying the upper bound to the complementary interval gives (3), and concavity with $p'(1)=1/3$ gives the linear lower bound. $\square$

In particular the limiting loss measures on this scale have no atoms and dominate one third of Lebesgue measure. A sequence of many small jumps can itself have such a limit, as can a sequence of continuous functions. Distinguishing those possibilities needs information beyond the one-step law.
