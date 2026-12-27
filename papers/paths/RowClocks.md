# Arrival times of the height levels of a bent row

We narrow the gap between the construction and the obstruction in [RowBending](RowBending.md). The main steps are a reduction to a **finite table** with exact inequalities, and a bound on how often two changes of height can share part of their ranges. There is also a shorter proof of the lower bound in [SecondBend](SecondBend.md).

## 1. The compression interval

Take $s=\sqrt3$, $\alpha=s/2$. Use unit lower separation in a square of side $\ell$ and compute the score after division by $\ell$. Use $a=\alpha n/\ell^2$ and $d=1+((\mathcal B_n(\ell)-S(X))/n)_+$ from [OuterResonance](OuterResonance.md). For integers $m,k$ put
$$
       g=m-\alpha k,\qquad \sigma=m-\ell,\qquad E_m=2\sigma/g^2.
$$
Define
$$
 h=\frac{6-\sqrt{11}}5,\qquad
 E_-=1+h^2=6(1-h)^2=1.2880201006\ldots,\qquad
 E_+=2077/1600=1.298125.
$$

**Theorem 1.** Fix $0<\epsilon<1$. For some $\delta_\epsilon>0$ and all sufficiently large $m$, every packing with
$$
  1-\delta_\epsilon\le a\le1,\quad 0<g\le m^{-\epsilon},\quad
             0\le\sigma\le m^{-\epsilon},\quad d\le m^{1-\epsilon}
                                                                  \tag{1}
$$
has $E_m<E_+$. In the other direction there are explicit deformations of the *entire* triangular grid of either parity in $[0,m]\times[0,\alpha k]$ to a square with $E_m\to E_-$. For $a$ staying in a compact interval sufficiently close to and below one, selecting the $n$ highest-potential sites as in RowBending gives $d=O(1+mg)$.

In particular the intervals in RowBending (3) can be replaced by
$$
        \left[\frac1{m-.64401g^2},\ \frac1{m-.6490625g^2}\right] .    \tag{2}
$$
Here $.64401<E_-/2$. For every sufficiently large $n$ and $1\le r\le c_\epsilon n^{(1-\epsilon)/2}$ one obtains $r$ disjoint interior intervals of width $O_\epsilon(r^2/n^2)$ with global loss $\gg_\epsilon n^{(3-\epsilon)/2}$ in each. Use [TurningPaths §5](TurningPaths.md) for the choice of integers and the comparison in RowBending §7. One may use the same deformation at the left endpoint since its actual separation after rescaling is strictly larger. The loss still includes continuous variation.

## 2. Exact finite tables

A table has $N$ rows and $m+1$ columns, values $p_{j,i}\in[0,1]$, and satisfies
$$
     p_{j+1,i}\ \ge\ p_{j,i'}\qquad (|i'-i|\le1),\quad
     1\le j<N,\quad 0\le i,i'\le m.                                 \tag{3}
$$
The energy of a row is the sum of the squares of its $m$ adjacent differences.

**Reduction.** Along any sequence as in (1) with $a\to1$, for some tables with $N/m\to1/s$ every row has energy at least $E_m-o(1)$. The rows are obtained from full-width rows in their original order by discarding $o(m)$ of them and changing the clipped heights by $o(1)$ uniformly. We may work on a subsequence.

We detail the reduction, in particular the use of exact inequalities when two selected rows are close. Let $t$ be the original lattice row number divided by $2m$, so that full-width rows are $1/m$ apart. Write $T=1/(2s)$. Work first on compact bands inside $0<t<T$ and $T<t<2T$ and with slightly enlarged bands. The center disks of RowBending can be taken arbitrarily small since $a\to1$. Divide the physical projected displacement by $g$ and use the original upward coordinates throughout. In particular the height on an upper row is the original $V$, with no reversal. Put $v=\min(1,\max(0,V))$ on the full-width rows.

The regular rows of [SecondBend §1](SecondBend.md) and the bounds (4)–(6), (9) of [BendingScore](BendingScore.md) apply here. For clarity, their row estimates use (1) directly via RowBending §§1–4. They use neither the additional hypothesis $d=O(mg)$ in the score comparison nor $mg\to\infty$. Indeed $g\gg 1/m$, $\sigma=O(g^2)$ by TurningPaths, and the sums of projection errors and of row suprema of the horizontal component are $O(m^{1-\gamma})$ with some $\gamma>0$ on each band by RowBending (4), (8), (11)–(14), including the stated power savings there. The weak difference bound is RowBending (9). The regularity tests discard $o(m)$ rows on each fixed band. On the remaining rows the range before clipping is $[-o(1),1+o(1)]$, and
$$
  \sum_i(\Delta V)^2\ge E_m-o(1),\qquad
  \frac1m\sum_{j,i}\left((\Delta V)^2-
                  (|\Delta v|-\mu)_+^2\right)\le C\mu\log(2/\mu)       \tag{4}
$$
for fixed small $\mu>0$ and large $m$. Here $\Delta$ is horizontal, the second sum is over regular rows of the bands, and $C$ may depend on the bands. A generic side enlargement $O(m^{-4})$ has negligible effect since $g\gg1/m$.

For each fixed $\eta>0$ and each two regular rows at integer distance $D>0$ we have the uniform comparison
$$
   v_{\rm later}(i')\ge v_{\rm earlier}(i)-o(1)
       \quad\text{if}\quad |i'-i|\le (1-\eta)D.                      \tag{5}
$$
For any fixed bound on $D$ this holds also at $|i'-i|\le D$. Here are the details covering the three possible scales of a failing sequence.

* At bounded $D$ use a path of diagonal and vertical steps. The first regularity test of SecondBend bounds the sum of errors and horizontal components on all intervening rows by $o(1)$.
* For $D\to\infty$, $D=o(m)$ take the two families of paths of SecondBend §1, from the two ends towards each other. Use $H=2^l-1$ comparable to $\eta D/20$ and no larger than this, with a common horizontal offset of the same sign, of size between $H/4$ and $H/2$. Choose the sign towards available space for both ends, possible since the two columns are $o(m)$ apart. All but a vanishing fraction of offsets cost $o(1)$ in total on these paths, by the dyadic probability bound and the two regularity tests there. Join by a run of $|i'-i|$ diagonal steps and vertical steps, with the spare length distributed on its two sides. Choose the start of the run so the horizontal supremum on both turning rows is $o(1)$. This follows by averaging over $\gg_\eta D$ choices using the first test. The join stays between the shifted columns and all its translates are disjoint at each row. Its average projection error is $o(1)$ by the first test divided by the number of offsets. The horizontal terms telescope between turns. This proves (5) on this scale.
* At positive limiting $D/m$, the two limiting vertices are strictly ordered in time by more than their horizontal separation. The forward and backward cone conclusions of SecondBend §1 within the respective halves give the comparison directly in one half. For different halves take two intermediate Lebesgue points in the respective strict cones, one in each half, strictly ordered in the same sense and so that the segment between them avoids the center. Such pairs form a nonempty open set before the Lebesgue-point condition, by a small perturbation of interior points of the original segment. The two intermediate values are ordered by BendingScore (7) across the middle. Its compactness argument on any fixed exterior again uses just the row bounds and the projection estimates, so applies here. This last argument permits opposite sides of the vertical midline.

All comparisons can be imposed on a finite exhaustion at a time, extracting on a countable exhaustion. The center disks can shrink after fixing each exterior. In particular the comparison errors in (5) are uniform, by taking a violating sequence of pairs if necessary.

Use (4) to discard a further vanishing fraction in the successive limits $m\to\infty,\ \mu\downarrow0$, so that on each remaining row even the variation truncated by $\mu$ has squared sum at least $E_m-o(1)$. For example discard errors larger than $\sqrt{C\mu\log(2/\mu)}$. From the resulting ordered list take entries with indices $\lfloor(1+3\eta)j\rfloor$, $j=1,2,\ldots$, for $0<\eta<1/10$. For two entries $d'$ apart on this last list, $D\ge (1+3\eta)d'-1$ in the original full-width rows and $D\ge d'$. Consequently (5) works for *all* column separations at most $d'$, using the bounded-$D$ version when $d'>(1-\eta)D$.

At each entry now take the maximum of its own clipped height and all earlier clipped heights within column distance at most the difference of indices on the last list. This enforces (3) by the triangle inequality. The change is uniformly $o(1)$ by (5), at most $\mu/2$ for sufficiently large $m$. Thus the truncated lengths still give lower bounds for the new absolute differences. Taking bands exhausting both halves, $\mu$ sufficiently small for each choice of bands, $\eta\downarrow0$ and diagonalizing proves the reduction. This use of time thinning avoids any accumulation of the errors in (5).

## 3. Arrival times and a parity correction

Fix a table. At a particular spatial edge $[i,i+1]$, the open intervals between the two heights in successive rows have disjoint interiors by (3). In particular if $P$ is nonnegative, nondecreasing and superadditive on $[0,1]$, with $P(0)=0$, then
$$
                        \sum_{j,i} P(|\Delta p_{j,i}|)\le m P(1).
                                                                      \tag{6}
$$
We next relate **different** spatial edges.

Fix a band $0<u<v<1$. Choose as marked edges any subset of the horizontal edges whose height interval contains $[u,v]$. Let $k_j$ be their number in row $j$. Let $b_j=1$ if $k_j$ is odd and there is a further, unmarked edge whose open height interval meets $(u,v)$, and zero otherwise. Then
$$
                          \boxed{\ \sum_j(k_j+b_j)\le m.\ }           \tag{7}
$$

To prove this use a height $\lambda\in(u,v)$ different from all table values. At column $i$ let $T_\lambda(i)$ be the first row of height above $\lambda$ there, minus $1/2$, using $N+1$ for an absent first row. By (3) this is 1-Lipschitz, and it remains so by linear interpolation. Each edge crossing $\lambda$ in row $j$ has endpoint times $j-1/2,j+1/2$ in some order. Hence on each marked edge **all** these clocks agree and cover the same unit time interval, in the same direction.

If there are marked edges, denote by $p,q$ their common clock values at the leftmost and rightmost ends of the marked set. An interior gap of spatial length $d$ with common endpoint times $a,b$ can have values only in
$$
                  [(a+b-d)/2,\ (a+b+d)/2]
$$
over *all* the clocks, by 1-Lipschitz continuity. This costs length $d$. At the two outer gaps of lengths $d_0,d_1$ the corresponding intervals are $[p-d_0,p+d_0]$ and $[q-d_1,q+d_1]$. Intersecting with the interval between $p$ and $q$ reduces their lengths to at most $d_0,d_1$.

For $b_j=1$, at every time in $(j-1/2,j+1/2)$ the additional edge supplies a clock value in a gap. Outside the interval between $p$ and $q$ we can always use an **interior** gap. Indeed join the marked pieces by linear interpolation on the interior gaps. Almost every such horizontal level outside the endpoint range is crossed an even number of times. The marked pieces give exactly $k_j$ crossings, an odd number. Thus there is a crossing in a joining gap. This argument needs no assumption on which clock supplied the additional edge. The union of all the unit time intervals with $b_j=1$ therefore costs at most the total length of the gaps, since the exceptional horizontal levels have measure zero. The remaining length is $\sum k_j$ by disjointness of the marked edge interiors in space. When there are no marked edges both counts vanish. This proves (7).

In particular at most $m/2$ rows can have a step spanning the band together with another step meeting its interior. The factor $1/2$ is sharp, for instance with a binary peak spreading from the middle of an even-width table. The parity correction in the proof is needed even when the two endpoint columns have quite different arrival times.

## 4. A certificate on lists of arbitrary length

Here $M=40$, $H=M/2$, $K=2077$, and the height scale is multiplied by $M$. Define $P,L$ by linear interpolation at the integers using the lists in [row_clocks.py](../../scripts/weighted_flux/row_clocks.py). The first list gives $P$, the second the successive increments of $L$ from $L(0)=0$ to $L(H)$, with constant extension up to $M$. Both functions are nonnegative and nondecreasing. The integer superadditivity checks imply superadditivity of $P$ on $[0,M]$ since the lines where either argument or their sum is integral divide the triangle of admissible pairs into triangles with integer vertices. Write
$$
 W(x)=P(x)+L(H)-L(M-x).
$$
For a row let $x_1\ge x_2\ge\cdots$ be the lengths $M|\Delta p|$ sorted in decreasing order, padding with zeros as needed. Charge this row
$$
 \mathcal C(x)=W(x_1)+P(x_2)+
          (L(x_2)-L(M-x_1))_+ +\sum_{i\ge3} W(x_i).               \tag{8}
$$
The total charge is at most $m W(M)$. Indeed the $P$ part follows from (6) by rescaling. For $0<r<H$ mark all edges with $x_i>M-r$ in the band $[r/M,1-r/M]$. The height interval of each such step contains the band. A further step of length $x_2>r$ meets its interior if only one edge was marked. Thus $k_j+b_j$ is at least
$$
 \mathbf1_{x_1>M-r}(1+\mathbf1_{x_2>r})+
                           \sum_{i\ge3}\mathbf1_{x_i>M-r}.
$$
Integrate (7) against $dL(r)$ to obtain the rest of (8).

The finite inequality verified below is
$$
    \sum_i x_i^2\ge K\quad\Longrightarrow\quad
               \mathcal C(x)\ge 17330000>\sqrt3\, W(M),\qquad
                               W(M)=9999994 .                       \tag{9}
$$
It applies to every finite list in $[0,M]$. Here are the certificate details to make the reduction to small computations reproducible.

**Linear pieces.** Replace $z^2$ in the hypothesis by its linear interpolant $R(z)$ between successive integers. This weakens the hypothesis. For a fixed length, keep the largest coordinate $x$, the second largest $y$, and the remaining entries in $[0,y]$ in any order. Subdivide at all integer coordinates and at $x+y=M$. On every piece (8) and the interpolated energy are affine. Indeed in the case $x\ge H$ the sign choice for the positive part is valid on each side of that line, also when $y\ge H$ by constancy of $L$ there. When all coordinates are at most $H$ the charge is just the sum of $W$.

A minimum with $\sum R\ge K$ can be taken at a vertex. At such a vertex, if there are fractional entries they have at most one independent parameter *before* the energy constraint. This follows by keeping all tight equalities of the piece fixed, since the one energy inequality could otherwise leave a line through the vertex. The only possible ties among nonintegral entries use $z_i=y$ for a remaining entry, $x=y$, or $x=M-y$. In the last two cases both relations cannot hold at once for fractional $y$. In particular the vertices prior to the energy constraint have integer coordinates.

**The two tables.** For each $j$ let $D_j(k)$ be the minimum cost in $W$ to reach energy at least $k$ using only integer entries in $[0,j]$. Let $G_j(k)$ be a lower bound for the analogous minimum allowing one fractional entry with energy $R$. Use $0\le k\le K$ integral. For $j=0$ use zero for $k=0$ and infinity otherwise. The sentinel in the script exceeds all relevant costs. The update is
$$
       D_j(k)=\min\{D_{j-1}(k),\, W(j)+D_j((k-j^2)_+)\}.
$$
For $G_j$ use the same update with $G$ on the right, also minimizing with $D_j(k)$ and
$$
  W(j-1)+\left\lfloor
    \frac{(W(j)-W(j-1))(e-(j-1)^2)}{2j-1}
        \right\rfloor + D_j(k-e)
       \qquad ((j-1)^2< e <j^2,\ e\le k).
$$
This covers a fractional entry in the newest cell. It suffices to use integral $e$, since after fixing all integral entries the least additional energy needed is integral and cost is nondecreasing. Rounding price down is safe. The update proceeds in increasing $k$.

**Enumeration.** If all entries are at most $H$, ignore their ordering. The test is $G_H(K)$, since there is at most one fractional coordinate at a vertex of the box with the energy cut. Now take $x\ge H$. For $y\le1$ use $P(H)+(K-M^2)P(1)$ since $R(z)=z$ on $[0,1]$. Otherwise check the following cases.

1. For $x=i$, $y=j$ integral, use $G_j$ on the remaining entries. If $y=j$ is integral and $x$ fractional, use the segment $x\in[i,i+1]$ and $D_j$ on the remaining entries.
2. Let $j<y<j+1$, $j\ge1$. If $q$ counts the copies of $y$ including the second entry, all remaining entries apart from $x$ and these copies are integers at most $j$. Take $x=i$ fixed, $i>j$, or $x=y$ with $j\ge H$, or $x=M-y$ with $j<H$. Use each corresponding segment between consecutive grid values of $y$, and $D_j$ for the rest. These are all the possibilities by the vertex description. It suffices to take $1\le q\le\lceil K/j^2\rceil$. More copies can be reduced to this many at $j$ with $x$ reduced to $\max(H,j)$, giving sufficient energy and no greater price. Stop also at $qP(j)$ reaching the target price.

Each segment has endpoint data consisting of an integer energy and price, using the first entry and $q$ copies of the second (one copy in case 1). Check the endpoints with the needed $D_j$ value. Sort the endpoints as $(u,p),(v,r)$ in increasing energy, breaking ties by increasing price. If $p\ge r$ the second endpoint suffices. Otherwise for every nonnegative integer energy $k$ of the remaining entries with $u<K-k<v$, check
$$
       (v-u)D_j(k)+p(v-K+k)+r(K-k-u)\ \ge\ (v-u)17330000 .
$$
This is exactly the linear interpolation test. Endpoint checks suffice at equal energies and outside that strict range. The checker uses integer arithmetic for the whole of (9), including 27,798 groups in case 2 and 10,433,805 strict interpolation checks over both cases.

If the row energy in the original scale is at least $E_+-o(1)$, its charge is at least $17330000-o(1)$. Indeed one may append a single entry of size $o(1)$ to reach the threshold in (9). The effect on the charge is $o(1)$ uniformly in the list length by (8), since all but the largest two entries use the same additive charge and both largest entries change by $o(1)$. The reduction in §2 and $N/m\to1/s$ contradict the total charge bound. This proves the obstruction for sequences with $a\to1$. If the uniform claim (1) failed, taking $\delta_\epsilon\downarrow0$ and $m$ arbitrarily large at each stage would yield such a sequence. This proves the upper bound in Theorem 1.

## 5. Lifting a fixed table to an actual grid

In this section call the number of horizontal steps of the fixed table $w$, reserving $m$ for the physical grid. Suppose $w/N<s$ and each table row has energy at least $E_0>0$. Then sides with $E_m\to E_0$ are realizable on the entire grid for $g\to0^+$, $m\to\infty$.

Use coordinates $x=i/(2m)$, $t=j/(2m)$ on the lattice sites of parity $i+j\equiv e\bmod 2$ as in RowBending §6. The time interval has length $k/(2m)<1/s$. Give each table row one time interval of length $u=1/(sN)$, using all $N$ intervals in order, truncating the last one at the top of the grid. Number these rows $l=1,\ldots,N$. Replace each value $p$ by
$$
                  p'=(1-\eta)p+\eta l/N,\qquad \eta=\sqrt g .
$$
Choose $\sigma$ by
$$
            2\sigma=(g-\sigma)^2(1-\eta)^2 E_0,\quad 0<\sigma<g,
                      \qquad \Delta=g-\sigma .
$$
The solution is unique and $\sigma\sim E_0g^2/2$.

At elapsed time $0\le v\le u$ within a stage, prescribe the heights $p'$ of its row at the nodes $x_i=i/w$. In each interval $[x_i,x_{i+1}]$ of unequal values, change from the left to the right value at $x_i+\rho+v$ for a descending step and at $x_{i+1}-\rho-v$ for a rising step. Here $0<2\rho<1/w-u$. At the change point use the higher value. In an interval of equal values take the common value. Each node therefore has a fixed neighborhood, truncated at the ends, with its assigned height. Every physical row has every step for either parity when $m$ is sufficiently large.

Give a site of height $p'$ vertical displacement $\Delta p'$. The horizontal displacement starts at zero. At each step between heights $p'_1,p'_2$ subtract
$$
             1-\sqrt{1-\Delta^2(p'_2-p'_1)^2},
$$
capping the *total* subtraction at $\sigma$. The uncapped total is at least $\Delta^2(1-\eta)^2 E_0/2=\sigma$. Thus every horizontal edge has length at least one and the final displacement is $-\sigma$. All sites fit in the square, using $\alpha k+\Delta=m-\sigma$.

Within a stage a single upward lattice diagonal has $|\Delta x|=\Delta t=1/(2m)$. The higher interval expands at speed one, and distinct steps have a fixed positive separation. The height therefore either stays fixed on one plateau of constant horizontal displacement or increases by at least a fixed positive amount for all large $m$. At a stage change, the old and new values are taken from table columns at most one apart. Indeed two abscissas in a single node interval have this property. Abscissas straddling a node are both in its fixed neighborhood in their respective stages. Thus (3) gives an increase of at least $\eta/N$ in $p'$. The vertical gain in physical displacement then dominates the possible horizontal change $\sigma$, so projection onto the unit diagonal increases. Nonneighbor pairs start at distance at least $\sqrt3$ and all displacements tend uniformly to zero. The score estimate follows by the site selection argument of RowBending §6.

For $E_0=E_-$ take $w=12$, $N=7$. In row $j+1$ for $j=0,\ldots,5$, use $j+1$ entries of height one, $11-2j$ zeros and $j+1$ entries of height $h$ in that order. The final row begins with six ones followed by
$$
                             1,h,1,h,1,h,1 .
$$
The first six rows have energy $1+h^2$, the last has energy $6(1-h)^2$, and (3) holds across the transition including the central column. Since $12^2<3\cdot7^2$, the lifting applies. This proves the construction and completes Theorem 1. $\square$

The two directions of the table argument use $w/N<s$ for a fixed construction and a limit of ratios equal to $s$ for the necessary condition. We make no assertion about continuity of an extremum as the ratio passes through $s$.

## 6. A shorter lower bound for the fourth-root loss

Use (1) of BendingScore with $E_m\to1+\delta$, $0<\delta<.01$ fixed. The goal is the lower bound $C_0+C_1+c\delta^{1/4}$ on the limiting scaled loss of arbitrary configurations. Restrict to a subsequence with finite limiting scaled loss, so the compactness and score comparison of that note apply.

Use §2 to take exact tables. For large $m$ all rows have energy at least $1+\delta/2$. Put $r=\sqrt\delta/20$. At most $m/2$ rows have both a step of length greater than $1-r$ and a further step with open height interval meeting $(r,1-r)$, by (7). In any remaining row with a step longer than $1-r$, all other steps are in the two tails of height $r$. Their squared sum is at least $\delta/2$. In a fixed spatial edge interval the total length of steps confined to these tails is at most $2r$, by (3), so their total squared sum over the table is at most $2r^2m$. This costs at most $4r^2m/\delta=.01m$ further rows.

Thus at least $.065m$ rows have largest step $z\le1-r$. Their total absolute variation is at least $1+\sqrt r/2$. For $z\le1/2$ use the quotient of the energy by $z$, and otherwise minimize $z+\sqrt{1-z^2}$ on $[1/2,1-r]$ by concavity. Every other row has variation at least one.

In the lower half let $P_j$ be the sum over horizontal edges of the smaller endpoint height. The next value $P_{j+1}$ is at least $P_j$ plus the row variation, directly by (3). In the upper half reverse time and subtract heights from one, with the same estimate. At almost every $t\in(T-.01,T-.005)$ the two inward prefixes up to $t$ omit at most $.021m$ rows in total for large $m$, because only $o(m)$ rows were discarded. Each prefix has $mt+o(m)$ rows. The two final row sums of heights, divided by $m$ and then added, are therefore at least $2t+.02\sqrt r-o(1)$, using only prefix rows strictly before the two final ones.

Passing to the limit yields $M_-(t)+M_+(t)\ge2t+.02\sqrt r$ for almost every such $t$, with the notation of BendingScore. Indeed one may use a row just after the inward cutoff in each half. Its mean converges at every continuity time of the corresponding limiting monotone mean, by squeezing between nearby time averages. The uniform perturbation on retained rows and omission of $o(m)$ rows preserve the local integral convergence from BendingScore §2. At the top the difference of the two reversal constants is $o(1)$. The means computed with all $m+1$ columns rather than $m$ change by $O(1/m)$.

Use (10) and (13) of BendingScore with $A=1$, keeping this extra contribution to the terms with weight $w(0,t)$. That weight has a positive minimum on the stated closed time interval. We obtain the claimed lower bound. The matching order and the exact continuation at full height remain as in SecondBend §5. This proof needs the regularity and cone tests of SecondBend §1 but avoids the near-equality analysis of its §§2–4. $\square$

## 7. Replay and scope

From the repository root run

~~~sh
python3 scripts/weighted_flux/row_clocks.py
~~~

The test includes (9), the seven-row table and a small exhaustive check of (7) on heights in $\{0,1/3,2/3,1\}$ for $[u,v]=[1/4,3/4]$. The exhaustive sample is a check on the formulation. The proof of (7) for arbitrary real heights and unbounded dimensions is in §3.

The result concerns the ordering of heights, the required compression and the global score. It does not decide if any point of (2) is a genuine right drop. In particular lifting a fixed table gives feasible competitors without certifying their optimality, and the row reduction has errors that vanish with the population rather than with a spacing change at fixed population.
