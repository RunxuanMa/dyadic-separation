# A bound on the compression of complete rows

This note concerns *every* sufficiently large population. Use the quantities of [TurningPaths](TurningPaths.md) and [OuterResonance](OuterResonance.md). Work at separation one in a square of side $\ell$ and compute scores after rescaling to the unit square. Put
$$
 s=\sqrt3,\qquad \alpha=s/2,\qquad a=\alpha n/\ell^2,\qquad
 d=1+\big((\mathcal B_n(\ell)-S(X))/n\big)_+ .
$$
Here $\mathcal B_n$ includes the sharp weighted boundary term. Consider integers $m,k$ with a small positive mismatch $g=m-\alpha k$. Write $\sigma=m-\ell$.

**Theorem.** Fix $0<\epsilon<1$. Take $1-\delta_\epsilon\le a\le1$ for a sufficiently small constant $\delta_\epsilon>0$. For sufficiently large $m$, if
$$
       0<g\le m^{-\epsilon},\qquad 0\le\sigma\le m^{-\epsilon},
       \qquad d\le m^{1-\epsilon},
$$
then every packing satisfies
$$
                        2\sigma/g^2<1.38 .                         \tag{1}
$$
In the opposite direction there is an explicit deformation of the whole triangular grid in $[0,m]\times[0,\alpha k]$ to side $\ell$ with
$$
       2\sigma/g^2\ \longrightarrow\
          1+5\left(\frac{\sqrt7-2}{3}\right)^2>1.2316.             \tag{2}
$$
It works for both parities. For $a$ in a fixed closed interval below one and sufficiently close to one, the $n$ highest-potential sites selected as in OuterResonance give a score $\mathcal B_n(\ell)+O(n(1+mg))$ on this deformation.

**Consequence.** For every sufficiently large $n$ and $1\le r\le c_\epsilon n^{(1-\epsilon)/2}$ there are $r$ disjoint interior intervals
$$
  \left[\frac1{m-.6158g^2},\ \frac1{m-.69g^2}\right]             \tag{3}
$$
each with loss $\gg_\epsilon n^{(3-\epsilon)/2}$. Here $m,k$ vary from interval to interval, $0<g\le C_\epsilon r/m$ and $m\asymp_\epsilon\sqrt n$. In particular the scale $g^2$ of the compression barrier in TurningPaths is necessary. A row having a single vertical jump of size $g+o(g)$ and negligible remaining squared increments could achieve at most $2\sigma/g^2\le 1+o(1)$. The construction (2) already exceeds that value.

The new estimate uses the smaller of the vertical displacements at consecutive sites. Summing its changes between rows bounds the horizontal variation of the vertical displacement after any increasing Lipschitz reparametrization. We use this freedom to give a higher weight to the middle part of the vertical displacement interval. The argument applies to a single configuration at a time. The loss in (3) includes any continuous change of the optimum.

## 1. Displacements and the exceptional regions

By TurningPaths, $\sigma=O_\epsilon(g^2)$ since $g\gg1/m$ by the nonzero integer $4m^2-3k^2$. Fix a small $\tau>0$, say $\tau<.001$. Choose the constants of TurningPaths so the final center disks have normalized radius at most $\tau^2$. In particular we can take its initial radius $r_0$ smaller by any fixed factor and then decrease $\delta_\epsilon$. All estimates with $o(1)$ are for fixed $\epsilon,\tau$. Use the generic perturbation $\ell\le\ell'\le\ell+O(m^{-4})$ and the projected, reflected labels of that note. We now **divide the displacements by $g$**, writing
$$
       Z_{ij}=(i/2,\alpha j),\qquad Z_{ij}+g(U_{ij},V_{ij}),
                        \qquad i+j\equiv e\pmod 2 .
$$
Use normalized coordinates $(i/(2m),j/k)$ to measure clearance from the center. Apart from the center disks and exceptional disks of total unnormalized radii $O(m^{1-\gamma})$ for some $\gamma>0$, we have
$$
        |(U,V)|\le C_{\epsilon,\tau},\qquad
        g\sum_{\rm usable\ edges}|\Delta(U,V)|^2=o(m).             \tag{4}
$$
Indeed (11) of TurningPaths gives a bound $O_{\epsilon,\tau}(m^{1-3\epsilon/4})$ on the latter expression. On the real edges in the physical square away from the dense horizontal mirrors,
$$
                 v\cdot\Delta(U,V)\ge -g|\Delta(U,V)|^2/2          \tag{5}
$$
for the unit reference direction $v$. Diagonal edges meeting a mirror also obey this estimate. In the physical square no horizontal edge joining two images of the same site across a vertical mirror is needed.

Only rows with $j\equiv e\bmod2$ have the two end labels on the vertical mirrors. Call these the full-width rows, including in this terminology rows with exceptions still to be treated. In the two bands of heights
$$
         \tau\le j/k\le 1/2-\tau,\qquad
                  1/2+\tau\le j/k\le 1-\tau                     \tag{6}
$$
all but $o(m)$ full-width rows have no exception and satisfy, at **every** vertex,
$$
                       -o(1)\le V\le 1+o(1).                     \tag{7}
$$
This is the final signed fan estimate of TurningPaths §4, with the following choice of sizes. Use the reflected paths of [ReflectedFans §2](ReflectedFans.md) to the actual lower and upper mirrors. For the lower band take the initial and final short blocks of total length at most $\tau^2 k/100$, still comparable with $k$ for fixed $\tau$, and the two independent cut distances in $[\tau k/20,\tau k/16]$ with the required parity. Both target distances are at least $\tau k$. The internal cuts stay within $\tau k/6$ of the target mirror. The upward choices at the half level have abscissas differing by $(k-2j)/(2m)$ before the short-block perturbation, between $\tau$ and $.59$, so one sign gives clearance at least $\tau/2$ there before the perturbation. This also works on the reflected final segment. The descending path has no half level to cross. The estimates on point probabilities, cut probabilities, and disks in TurningPaths §2 hold with constants depending on $\tau$. With unscaled tolerance $g m^{-\epsilon/4}$ they discard $o(m)$ starting rows as there. Reflection treats the other band. The signed upper endpoint is $(\ell'-\alpha k)/g=1+o(1)$. This proves (7).

Set the displacement to zero inside all removed disks, including the center disk. In any region of (6) all edge tests (5) now hold with nonnegative errors $e_{ij}$ in place of $g|\Delta(U,V)|^2/2$, with
$$
                             \sum e_{ij}=o(m).                    \tag{8}
$$
On edges incident to the filled region one pays a bounded amount per crossing edge, and zero on edges inside. There are $O(m^{1-\gamma})$ crossings since each disk of radius at least one contributes at most a constant times its radius. This argument uses (6) to stay away from the center disk. At the two ends of full-width rows in (6) on the vertical mirrors, $U$ is zero at the left and $(\ell'-m)/g$ or zero at the right. The latter values are all $o(1)$ and their positive parts are $O(m^{-4}/g)$. An arbitrary row incident to an exceptional disk need not satisfy (7).

## 2. Small horizontal bends cannot carry a fixed fraction of the energy

For horizontal differences $D=\Delta V$ we have, in particular,
$$
       \#\{|D|>u\}\le C_{\epsilon,\tau}m/u,\qquad
                         \sum D^2\le C_{\epsilon,\tau}m.          \tag{9}
$$
To prove this take the filled field in the whole lattice rectangle and zero outside, and linearly interpolate on unit equilateral triangles. On all edges in each of the three directions the signed changes projected along the edge sum to zero by telescoping. The sum of the negative parts is $O_{\epsilon,\tau}(m)$ by (4)–(5) and the $O(m)$ edges crossing the boundary of the rectangle, crossing the disks including the center, or lying on a horizontal mirror. The absolute sum has the same bound. On a triangle the three projected changes determine the symmetric gradient with bounded inverse. Hence its integral norm is $O_{\epsilon,\tau}(m)$. Apply the compactly supported weak $L^1$ gradient estimate (10) of OuterResonance. Each edge difference is bounded by the gradient on either incident triangle, proving the first bound. Layer integration up to the fixed supremum in (4) proves the second.

In particular for any fixed $0<\mu<.01$,
$$
 \sum_{\rm horizontal}\left[D^2-(|D|-2\mu)_+^2\right]
                   \le C_{\epsilon,\tau}\mu\log(2/\mu)\,m .       \tag{10}
$$
Integrate (9) against the derivative $2\min(u,2\mu)$ of the truncated difference. The use of the weak bound matters here. A bounded sum of squares alone does not exclude an aggregate effect of very small increments.

## 3. Vertical motion between two full-width rows

In a band (6) take two successive full-width rows and the intermediate row. Index their physical abscissas by $i,i+1/2,i$, respectively, with $0\le i\le m$ for the two outer rows and $0\le i<m$ for the intermediate row. Denote the corresponding displacements by
$$
              (U_i,V_i),\qquad (u_i,v_i),\qquad (U_i',V_i').
$$
We use $j$ to index a comparison by its bottom row. All sums over $j$ below include the intervening comparisons even when one or more rows meet exceptional disks. Errors $e\ge0$ can change at each occurrence, with total $o(m)$ by (8) and bounded multiplicities.

First, over the full-width rows,
$$
                    \sum_j\|U\|_\infty=o(m).                     \tag{11}
$$
Indeed $U$ starts at zero and ends at most $O(m^{-4}/g)$. Its negative variations sum to $o(m)$ by the horizontal tests. This proves (11) and the same bound for the sum of variations.

Use each of the two upward steps from one outer row to the other through a common intermediate site. The paths with a turn give
$$
 \begin{aligned}
 V_i'-V_i&\ge (U_i+U_i'-2u_i)/s-e &&(0\le i<m),\\
 V_i'-V_i&\ge (2u_{i-1}-U_i-U_i')/s-e &&(0<i\le m).
 \end{aligned}                                                   \tag{12}
$$
At $i=0,m$ add these inequalities and sum over the band. The left side telescopes to $O_{\epsilon,\tau}(1)$, and (11) applies to the ends. Hence $\sum_j(u_{m-1}-u_0)\le o(m)$. Since horizontal negative variations of $u$ sum to $o(m)$ by (8), it follows that
$$
                    \sum_j\sum_{i=1}^{m-1}|u_i-u_{i-1}|=o(m).
$$
Averaging (12) at each interior column now gives
$\sum_j\sum_{i=1}^{m-1}(V_i-V_i')_+=o(m)$. At each of the two particular columns $1,m-1$, the positive parts of $V'_i-V_i$ also sum to $o(m)$ by telescoping. Apply the second inequality of (12) at $1$ and the first at $m-1$. Together with (11) they show that $\sum_j [(u_0)_++(-u_{m-1})_+]=o(m)$. The two outermost inequalities in (12) therefore give the same negative-part bound at the endpoints. In total,
$$
                       \sum_{j,i}(V_i-V_i')_+=o(m).              \tag{13}
$$
This is why horizontal tests on the intermediate rows suffice even though those rows do not have two mirror endpoints.

The straight two-step paths give, without the intermediate displacements,
$$
 V'_{i+1}\ge V_i+(U_i-U'_{i+1})/s-e,\qquad
 V'_i\ge V_{i+1}+(U'_i-U_{i+1})/s-e .                              \tag{14}
$$
We use these estimates only on increments above a fixed threshold. Estimating the $U$ errors on every edge separately could multiply (11) by $m$.

## 4. A weighted variation estimate

Let $\psi:[0,1]\to[0,W]$ be increasing, piecewise linear with slopes in $[1,H]$, $\psi(0)=0$, $\psi(1)=W$. Extend it by constants. Put $w_i=\psi(V_i)$ and similarly $w'_i$. For fixed $\mu$ as in (10) define
$$
 M_\mu(a,b)=\min\big((a+b)/2,\ \min(a,b)+\mu/2\big),\qquad
 P_j=\sum_{i=0}^{m-1} M_\mu(w_i,w_{i+1}).
$$
This function of the two arguments is nondecreasing and Lipschitz. A transition always satisfies
$$
 P_{j+2}-P_j\ge -2H\sum_i(V_i-V_i')_+ .
$$
Indeed each lower-row entry maps to the corresponding upper-row entry up to the indicated error. Here $j+2$ is the original row index of the upper row.

By (11) there is a sequence $\xi_m\to0$ such that for all but $o(m)$ comparisons both outer rows have $\|U\|_\infty\le\xi_m$. On these comparisons restrict attention to the edges $|w_i-w_{i+1}|>\mu$. There are $O_{\epsilon,\tau,H,\mu}(m)$ of them in all by (9). By (13)–(14), both values $w'_i,w'_{i+1}$ are at least $\max(w_i,w_{i+1})$ up to errors with sum $o(m)$ on these edges. Their increase in $M_\mu$ is thus at least $|w_i-w_{i+1}|-\mu$ up to those errors. Add these inequalities and the ordinary monotone estimate for the other edges. On any subband of consecutive comparisons we get
$$
  \sum_{j\ \mathrm{retained}}\sum_i (|w_{i+1}-w_i|-\mu)_+
                       \le P_{\rm last}-P_{\rm first}+o(m),       \tag{15}
$$
retaining only the comparisons with the stated small horizontal error and with no exception on their bottom row and (7) there. We may discard more comparisons on the left. The telescope uses **all** comparisons, by (13), so it does not incur the cost of restarting at a cut.

We join the two bands with a single estimate. Choose the last row $j_-$ in the lower band at a normalized height between $1/2-2\tau$ and $1/2-\tau$, and the first $j_+$ in the upper band between $1/2+\tau$ and $1/2+2\tau$. Require (7), no exceptions on either, $\|U\|_\infty=o(1)$ and $\sum_i (\Delta V)^2\le C_{\epsilon,\tau}$. Such rows exist by (9), (11) and the row counts. On each such row
$$
                   P_j=\sum_{i=0}^m w_i+o(m),
$$
since the difference is bounded by $W$ plus $H$ times the variation of $V$, which is $O_{\epsilon,\tau}(\sqrt m)$ by Cauchy–Schwarz.

From the bottom of this central gap send parallel straight up-right paths to its top. There are at most $C\tau m$ unavailable initial labels from leaving the right side, $O(\tau^2m+1)$ from hitting the center disk and $o(m)$ from hitting exceptional disks by the sum of their radii. The constants of the first two counts are absolute. Each remaining path has
$V_{\rm top}\ge V_{\rm bottom}-o(1)-e$ by projection, with $\sum e=o(m)$ by (4). The $o(1)$ uses only $U$ at the two ends. The final labels are distinct. Therefore
$$
                 P_{j_+}\ge P_{j_-}-C W\tau m-o(m) .
$$
In particular the coefficient of $\tau m$ does **not** involve the displacement bound $C_{\epsilon,\tau}$. Applying (15) on the two sides, using $0\le P_j\le Wm$, gives
$$
 \sum_{j\ \mathrm{retained}}\sum_i (|w_{i+1}-w_i|-\mu)_+
                \le W(1+C\tau)m+o(m).                             \tag{16}
$$
The number of retained rows is at least $(1-C\tau)m/s-o(m)$, since $k/2\sim m/s$. Again $C$ is absolute. This is the estimate for a general increasing weight.

## 5. The numerical bound on compression

Use
$$
 A=1919/5000,\quad B=1861/1000,\quad
 \psi'(v)=1+B\mathbf1_{[A,\,1-A]}(v)\quad(0<v<1),\qquad
 W=1+B(1-2A).
$$
The least possible $\psi$-increase on a subinterval of length $h$ of $[0,1]$ is
$$
              c(h)=h+B\max(0,\min(h,1-A)-A).
$$
Indeed the overlap with the middle interval is minimized by placing the subinterval at either end. On retained rows let $h_i=(|V_{i+1}-V_i|-2\mu)_+$. By (7), clipping $V$ to $[0,1]$ removes at most $\mu$ from any difference for large $m$. Since the slope is at least one there, $0\le h_i\le1$ and
$$
                  c(h_i)\le(|w_{i+1}-w_i|-\mu)_+ .
$$
Let $R_j=\sum_i[(V_{i+1}-V_i)^2-h_i^2]$. Average $\sum_i c(h_i)+\mu^{-1/2} R_j$ over the retained rows. By (10) and (16) some row satisfies
$$
     \sum_i c(h_i)+\mu^{-1/2} R_j
       \ \le\ sW(1+C'\tau)+C_{\epsilon,\tau}\sqrt\mu\log(2/\mu)+o(1).
                                                                    \tag{17}
$$
Choose $\tau$ sufficiently small and then $\mu$ sufficiently small. The right side is at most $1.7321 W$ for large $m$, and $R_j$ is less than $.00005$.

For any finite list of lengths $h_i\in[0,1]$ we have the implication
$$
      \sum_i c(h_i)\le1.7321 W\quad\Longrightarrow\quad
                       \sum_i h_i^2<1.3799.                      \tag{18}
$$
Here is the complete reduction to rational comparisons. Add unused cost if necessary on extra coordinates to reach equality. For each cost take the closed segment of affinity of $c^{-1}$ containing it, with endpoints in $\{0,A,W-A,W\}$. The sum of squared inverse values is convex on the product restricted to the prescribed sum. At a vertex all but at most one of the costs are endpoints. Ignore zeros, enumerate the multiplicities of the three other endpoints up to the integer part of the total budget divided by that cost, and use the remaining cost if it is between zero and $W$. The 13 possibilities all pass (18), as checked by [bending.py](../../scripts/weighted_flux/bending.py) with fractions.

On this complete physical row the horizontal increments are positive. Its $m$ unit lower bounds on the edge lengths give
$$
 \ell'\ge\sum_i\sqrt{1-g^2(V_{i+1}-V_i)^2}
      \ge m-\frac{g^2}2(1+O(g^2))\sum_i(V_{i+1}-V_i)^2.
$$
We used (7). The change in $\ell$ of order $m^{-4}$ is $o(g^2)$. Equations (17) and (18) prove (1). The order of choices is fixed $\epsilon$, then $\tau$, then a sufficiently small initial hole and $\delta_\epsilon$, then $\mu$ and finally the population threshold.

## 6. A deformation in two stages

We now use physical, unscaled displacements. Put
$$
  A_0=(\sqrt7-2)/3,\qquad H(t)=1-\sqrt{1-t^2}.
$$
Thus $1+5A_0^2=2(1-A_0)^2$. Choose $\Delta>0$ and $\sigma>0$ by
$$
  A_1=A_0-10\Delta,\qquad
  \sigma=H(\Delta)+5H(A_1\Delta),\qquad
  \Delta+\sigma=g .
$$
The last left side as a function of $\Delta$ vanishes at zero with derivative one, giving a unique small solution. Set
$$
 A_2=1-\frac{\sqrt{\sigma-\sigma^2/4}}{\Delta},\qquad
                 2H((1-A_2)\Delta)=\sigma .
$$
In fact $A_2=1-\sqrt{(1+5A_1^2)/2}+O(\Delta^2)$, so $A_2-A_1\ge9\Delta$ for small $g$. Both tend to $A_0$ and $\sigma<\Delta^2$. This proves the asymptotic in (2) once we realize the deformation.

Use $x=i/(2m)$ and the new time coordinate $y=j/(2m)$, so the two upward diagonals move with speed one in either direction. In particular $0\le y\le k/(2m)<1/s<.5774$. Take $b=.16$, $w=.002$. Assign to each vertex a height factor $h$ as follows.

* For $0\le y\le b$, give the left interval $x\le y+w$ height 1. Give the two intervals $|x-i_0/3|\le y+w$, $i_0=1,2$, and the right interval $x\ge1-y-w$ height $A_1$. The gaps have height zero.
* For $b<y\le k/(2m)$, keep the left interval with height 1 and give $x\ge1-y+b-w$ height 1 as well. Give the gap height $A_2$.

Every row has all seven plateaus in the first stage or all three in the second, for either parity and sufficiently large $m$. Indeed $6(b+w)<1$ and $2\cdot.5774-b+2w<1$, with fixed positive initial widths. Set the vertical displacement to $\Delta h$. Give the first plateau horizontal displacement zero, subtracting $H(\Delta(h'-h))$ from the displacement on passing from each plateau of height $h$ to the next of height $h'$. The last horizontal displacement is exactly $-\sigma$ in both stages. The sites are in $[0,m-\sigma]^2$ since the horizontal steps are positive, the extreme abscissas are zero and $m-\sigma$ or inset by $1/2$, and $\alpha k+\Delta=m-\sigma$.

All horizontal lattice edges have length one. Along any upward diagonal the height either stays the same on a plateau with the same horizontal displacement, or increases by at least $9\Delta$. Indeed in each stage the nonzero outer plateaus of height 1 expand at speed one, as do the two inner islands and the right plateau in the first stage. An edge between the stages starting in the left interval ends there. Everywhere else that transition increases the height. Within a stage two different gaps or two different islands are separated by a fixed positive margin. In the increasing case the vertical displacement increases by at least $9\Delta^2$ while the horizontal displacement changes by at most $\sigma<\Delta^2$. Projection onto the upward diagonal therefore increases. All remaining pairs have reference distance at least $\sqrt3$ and displacements tending uniformly to zero. This proves the construction.

For $a$ in a fixed closed interval below one and sufficiently close to one, apply [OuterResonance §4](OuterResonance.md) at mesh $1/\ell$ to the undeformed sites, then move the retained sites by the deformation. More explicitly the undeformed row endpoints differ in the horizontal direction from the intended endpoints by $O(\sigma/\ell)$ and the missing vertical height is $\Delta/\ell$. One may use the same sites at mesh $1/m$ in the quadrature with the test function $f_a$ held fixed, then change the mesh and deform. All position changes in this calculation are $O(g/m)$, costing $O(mg)$ in the sum of $f_a$. The same bound holds for the change of the main term, and the top strip costs $O(mg)$ as in [TurningPaths §5](TurningPaths.md). The convex sublevel count discrepancy is still $O(m)$ and the level band argument costs $O(1)$ after selecting the highest $n$ values of $V_a$. Centered fundamental cells at mesh $1/\ell$ change the boundary discrepancy by $O(1/m)$ in area, and the positions of the selected sites relative to these cells change by $O(g/m)$. The same potential estimate as in OuterResonance gives $|\mathcal E(\nu)|=O(m^{-2})$. Thus the score differs from $\mathcal B_n(\ell)$ by $O(n(1+mg))$. This reasoning works also at the slightly larger side $m-.6158g^2$, using the same packing there and selecting at the new value of $a$.

## 7. The intervals and the checks

Use the blocks of TurningPaths §5, with the smaller $\delta_\epsilon$ fixed here. The possible $a$ for the selected integers and sides stay in a fixed closed interval below one. On the left of (3) §6 gives score at least $\mathcal B_n-Cn(1+r)$. On the right, (1) forces $d>m^{1-\epsilon}$, including at equality $2\sigma/g^2=1.38$. The bulk term cannot increase and the boundary term can increase by at most $O_\epsilon(n r/\sqrt m)$ by the square-root bound of OuterResonance §5. Take $c_\epsilon$ sufficiently small. This proves the stated loss at all $r$ intervals. They are disjoint because the reciprocals stay within $o(1)$ of distinct integers, and strictly feasible since $a$ stays below one. $\square$

From the repository root run

~~~sh
python3 scripts/weighted_flux/bending.py
~~~

The script uses rational arithmetic for (18), the limiting constant in (2), and the two spatial clearances. The additional checks on two sample grids verify the indexing of the adjacent rows for both parities. The proof for all large grids is in §6. The two constants in (1)–(2) leave a gap. Even determining the optimal compression to leading order would still require a separate argument about *scores* to yield a right drop.
