# Dyadic powers of the global score loss from a central hole

For every sufficiently large population there are many intervals of separations where the loss of the **global** optimum has a prescribed dyadic power, up to constant factors. Every sufficiently small power $2^{-J}$ occurs. The integer $J$ is determined by two widths of the continuously optimal hole. The comparison includes the strict right trace. The powers are on scales varying with the population. They do not assert a Puiseux exponent at an individual spacing for fixed population.

The construction moves the sites in successive sets, starting from a connected region of omitted sites. Two lattice lines meeting the preceding set suffice to move a site in the next set. The estimate for arbitrary competitors propagates small displacement bounds in the opposite direction. Taking two different error tolerances at each step preserves the power **without** logarithmic factors or an arbitrarily small change in the exponent.

## 1. Parameters and statements

Put $\alpha=\sqrt3/2$. Use the continuous optimum of [WeightedSurface](WeightedSurface.md) at area parameter $1-b$, and denote its centered convex hole by $K_{1-b}$. Write
$$
       Y_1=y,\qquad Y_2=\alpha x-y/2,\qquad
       Y_3=-\alpha x-y/2 .
$$
These are signed distances from the three lattice lines through zero. They sum to zero. For fixed small $b>0$ set
$$
 \begin{split}
 A_0(b)&=\max_{K_{1-b}}|Y_1|,\qquad
 B_0(b)=\max_{K_{1-b}}|Y_2|=\max_{K_{1-b}}|Y_3|,\\
                 A_{i+1}&=2B_i,\qquad B_{i+1}=A_i+B_i .
 \end{split}                                                       \tag{1}
$$
We assume $A_i\ne1/2$ for every $i$ and define
$$
             J_*=\min\{i:A_i>1/2\},\qquad \rho=2^{-J_*}.          \tag{2}
$$
The subscript distinguishes the integer in (2) from the jump count $J(n)$. We can and do take the range of $b$ so small that $J_*\ge3$ and $.99<A_i/B_i<1.01$ for all $i$. Indeed $A_0,B_0\sim\sqrt{b/\pi}$ by [HoleWidth §2](HoleWidth.md), and $r\mapsto 2/(1+r)$ preserves the ratio interval.

Use integers $m,k$ tending to infinity and let
$$
       g=m-\alpha k,\qquad \ell=m-\sigma,\qquad
          1-\alpha n/m^2\longrightarrow b .
$$
As in [OuterResonance](OuterResonance.md), $\ell$ is the side at required distance one. Define
$$
    \mathcal B_n(\ell)=\tfrac12 n^2\mathcal E(\rho_a)
               +n(1+1/\sqrt3)\ell B_a,\qquad a=\alpha n/\ell^2,
    \qquad d=1+\big((\mathcal B_n(\ell)-S(X))/n\big)_+
$$
with $S$ computed in the unit square. Here $\rho_a$ is the optimal continuous density and $B_a$ the integral of its positive excess potential on one wall. In this notation $B_a$ with an area subscript is separate from the recurrence (1).

**Theorem 1.** Fix $0<\epsilon<1$ and $C_1>0$. There are positive constants $c,C,C_0$, depending only on these choices and the range of $b$, such that if
$$
               g\ge -C_1\sigma,\qquad
                    C_0g^2\le\sigma\le m^{-\epsilon},             \tag{3}
$$
then for all sufficiently large $m$
$$
 \boxed{\quad
 c\,nm\sigma^\rho\ \le\
       \mathcal B_n(\ell)-F_n(1/\ell)
       \ \le\ \mathcal B_n(\ell)-F_n((1/\ell)+)
       \ \le\ C\,nm\sigma^\rho .
 \quad}                                                           \tag{4}
$$
The constants and thresholds are uniform when $1-\alpha n/m^2$ stays in a compact subinterval of one of the open ranges in (2). The lower bound uses only $|g|\le\sqrt{\sigma/C_0}$, so it also holds without the first inequality in (3). For $g>0$ we can replace $\mathcal B_n(\ell)$ in (4) by $F_n(1/m)$ and change the constants.

**Theorem 2.** Every sufficiently large integer $j$ occurs as $J_*$ in a nonempty open interval of $b$. For any fixed finite list of such integers, at **every large $n$**, and for $1\le r\le c_\epsilon n^{(1-\epsilon)/2}$, there are $r$ different integers $m$ **per interval**, with $g\asymp r/m>0$ for the appropriate $k$. For any one of these $m$ and $\rho=2^{-j}$, uniformly on $C_0g^2\le\sigma\le m^{-\epsilon}$,
$$
                  F_n(1/m)-F_n(1/(m-\sigma))
                               \asymp nm\sigma^\rho .             \tag{5}
$$
The same estimate applies with the strict right trace at the second argument. All spacing intervals for different $m$ are interior and disjoint. In particular at $\sigma=C_0g^2$ each interval has width $\asymp r^2/n^2$ and loss
$$
                               \asymp n^{3/2-\rho}r^{2\rho}.
$$
Here and below the constants can depend on the fixed finite list. The two-sided estimates include continuous variation. Even for very small $\rho$, (5) does not imply a right jump.

## 2. A finite triangular lattice operation

We first give a construction on a triangular lattice of unit step $\Lambda$ in the plane. Label its six unit directions in cyclic order by $d_i$ with $i$ modulo six. For a nonempty finite set $S$ of lattice sites connected by unit edges, and a vertex $v$ outside it, consider the three unoriented lattice lines through $v$. Call $v$ reached if at least two of the lines meet $S$.

For a consecutive pair $d_i,d_{i+1}$ mark $v$ with $i$ if **every** infinite walk from $v$ taking just these two steps meets $S$. The following are equivalent.

1. The vertex is reached.
2. It has at least one mark.

For the implication from 2 to 1 use the two constant-direction walks. In the reverse direction take a path in $S$ between points of two different lines through $v$. Its polygonal interpolation misses $v$ and has a continuous argument about $v$ along the path. The starting and ending arguments are distinct multiples of $\pi/3$ modulo $\pi$ and hence pass over some consecutive pair of multiples of $\pi/3$. Restrict to a subarc joining those rays and lying in their closed sector, by taking the first hit of the far ray and the last preceding hit of the near one. It can be taken simple by starting with a simple lattice path. The subarc and the two radial segments enclose the part of the sector near $v$ by the Jordan curve theorem. A directed walk using the two steps lies in the sector, with bisector projection tending to infinity, and must meet the subarc. This also holds if it follows a boundary ray, since to leave on that ray it must pass its intersection with the subarc. Equivalently one may move the walk slightly into the open sector on a finite initial segment ending beyond the arc and use closedness. The triangular mesh has no crossings, so any intersection with the path in $S$ includes a site of $S$. This proves the equivalence.

For each mark $i$, both neighbors $v+d_i,v+d_{i+1}$ lie in $S$ or carry that mark, by prepending a step. Following one of the directions reaches $S$ by a straight path of marked sites. If we work in a closed rectangle and use only reached vertices in that rectangle, with $S$ contained in it, the latter path stays inside by convexity. Thus adjoining all those vertices preserves connectivity.

At a newly reached site put
$$
                 w(v)=\sum_{\text{marks }i}3^i(d_i+d_{i+1}),
                                \quad 0\le i\le5 .                 \tag{6}
$$
Use zero at the remaining sites outside $S$. There are absolute constants $0<c_2<C_2$ with $c_2\le |w(v)|\le C_2$ at every newly reached site, since the largest power exceeds the sum of all smaller ones. At a wall of the rectangle each marked pair points strictly inward in sum. Indeed both individual rays hit $S$, and two nonparallel rays cannot both be tangent. With the fixed horizontal lattice direction the inward normal component is bounded below by an absolute constant. This works at corners as well.

For each original unit edge **both** of whose sites are outside $S$, the change of its projection in its original direction under $w$ is nonnegative. For one summand of (6), only the two listed directions have positive scalar product with $d_i+d_{i+1}$. If a site carrying the summand has a neighbor in one of those directions outside $S$, that neighbor carries it too. Adding the separate inequalities proves the claim.

Begin now with omitted sites $S_0$ and repeatedly adjoin all reached sites in the rectangle to obtain $S_i$. Suppose $S_L$ contains all labels. Give the sites first added at step $j$, $1\le j\le L$, displacement $t_j w$ computed from $S_{j-1}$, where
$$
                    t_1=t,\qquad t_{j+1}=c_3 t_j^2 .              \tag{7}
$$
Here $c_3>0$ and $t>0$ are sufficiently small absolute constants, with $t$ permitted to tend to zero. Within a class the unit lengths do not decrease. An edge from a new site to a later one initially has squared length at least $1+c_2^2t_j^2$ when only the new site has moved. The later move is at most $C_2c_3t_j^2$, so choosing $c_3$ small retains length at least one. Nonunit pairs originally have distance at least $\sqrt3$ and are safe. All sites on a wall move inwards by at least $c_2t_L$ after reducing $c_2$ if necessary. Additional omissions are allowed after the moves.

## 3. How many steps fill the rectangle?

Take the full labels of one parity
$$
     (I/2,\alpha J),\qquad 0\le I\le 2m,\quad 0\le J\le k,
                  \qquad I+J\equiv e\pmod2
$$
in the rectangle $[0,m]\times[0,\alpha k]$. For this section center the rectangle and divide both coordinates by $m$. Its half widths are $1/2$ and $1/2+o(1)$. The projections onto the three $Y_i$ are on translates of $(\alpha/m)\mathbb Z$. The projections of a connected set include every intermediate lattice level, since each step changes the value by zero or $\pm\alpha/m$.

Choose $S_0$ connected, lying in a fixed compact subset of the interior of $K_{1-b}$, with projections reaching within arbitrarily small fixed errors of both endpoints of the three limiting projections. For example, shrink the six extreme points slightly towards zero and join nearby lattice sites to a common central lattice vertex by lattice paths staying within $O(1/m)$ of the six segments. Such paths are obtained by expressing a segment between two labels in two adjacent directions and rounding their relative counts along it. Convexity gives the required clearance.

We claim all labels are in $S_{J_*+1}$. The errors in the initial projections are chosen sufficiently small depending on the fixed margins, and $m$ is sufficiently large. Up to $j=J_*-1$ the projections of $S_j$ cover
$$
         [-A_j,A_j],\qquad [-B_j,B_j],\qquad [-B_j,B_j]
$$
on the corresponding lattice levels, allowing arbitrarily small fixed inward changes of the endpoints. Indeed use (1) for lower estimates with both initial values shrunk slightly. For the $Y_1$ extrema at the next step choose $x=0,\ y=\pm 2 B_j$, where $|Y_2|=|Y_3|=B_j$. For a $Y_2$ extremum choose $Y_1=-A_j,\ Y_3=-B_j$, giving $Y_2=A_j+B_j$ and $x=(B_j+A_j/2)/\alpha$. Use the opposite point and reflection for the remaining extrema. When $A_{j+1}<1/2$, $B_j<.25$ and $A_j<.26$, so these choices are interior to the rectangle with fixed margin. Move strictly inside the two available projection intervals before rounding to the lattice. By §2 the vertices are reached or were already present. Connectivity fills intermediate levels. Only a fixed number of rounds is used, so all rounding and inward errors can be taken to fit the prescribed margins.

At $j=J_*-1$ we have $B_j>.25$ and $A_j>.24$. On the actual top and bottom rows take a label closest to $x=0$. Both other projections are at most $.25+o(1)$, so both extreme rows are attained at step $J_*$. Also $Y_1=Y_3=-.23$ gives $Y_2=.46$ and $x=.345/\alpha<.4$. With reflections and rounding, both nonhorizontal projections now cover at least $[-.45,.45]$. At every label
$$
       \min(|Y_2|,|Y_3|)
             =\big|\alpha |x|-|y|/2\big|\le \alpha/2+o(1)<.45 .
$$
Since all horizontal levels are available, the last step reaches every remaining label. This proves the claim including wall truncations.

Use (7) with $L=J_*+1$ and $t=C_4\sigma^\rho$. Choosing $C_4$ sufficiently large depending on $J_*,C_1$ gives $c_2 t_L>(2+C_1)\sigma$. All sites not on a given wall in the initial rectangle are inset by at least $1/2$ from it. Thus after the moves the labels outside $S_0$ fit even in the concentric square of side $m-2\sigma$, since $g\ge-C_1\sigma$. Any $n$ retained labels give a competitor for the **strict right trace** at $1/(m-\sigma)$.

Keep the $n$ highest-potential labels on the original rectangular mesh, using the parameter $a=\alpha n/\ell^2$ from §1 on the normalized square. The count and level-band argument of [OuterResonance §4](OuterResonance.md) shows that this choice avoids $S_0$ for all large $m$. It gives deficit $O(1+m(|g|+\sigma+t))=O(m\sigma^\rho)$ in the resulting packing. In detail, the mesh rescaled to the unit square has cell count differing from $\ell^2/\alpha$ by $O(m(|g|+\sigma))$, and the potential trapezoidal errors and the correction of the population cost $O(1)$ in the raw sum. The quadratic discrepancy costs $O(n)$ in the distance sum by the centered-cell bound there. Passing from these mesh positions to the moved sites divided by $m-2\sigma$ moves each unit-square site by $O((|g|+\sigma+t)/m)$, so the score change is $O(nm(|g|+\sigma+t))$. Here $|g|\gg1/m$ by the integer norm and $\sigma\ge C_0 g^2$, hence $m\sigma^\rho\to\infty$. This proves the last inequality of (4).

## 4. Uniform estimates from a small exceptional area

For the reverse bound we use the reflected labels of [ReflectedFans §1](ReflectedFans.md) and [TurningPaths §§1–3](TurningPaths.md). We include the details of the changes in the argument because a loss of a small power at each step would change (4).

For now work in a fixed bounded system of reflected cells, with fixed buffers. Lattice labels and their parity are as in §3. A full-width row is one with both end labels on the vertical mirrors, that is $J\equiv e\bmod 2$. The displacement at the label is $u=(U,V)$ in the large square after projecting the shallow wall sites to the mirrors. At a vertical mirror the horizontal displacement is the difference of the corresponding wall coordinates. Reflection in a horizontal mirror of label level $j_*$ changes $V$ to $2(j_*/k)(\ell'-\alpha k)-V$, where $\ell'=\ell+O(m^{-4})$ is the generic perturbation. We have
$$
              G=|g|+\sigma\gg1/m,\qquad
           |\ell'-m|+|\ell'-\alpha k|=O(G).
$$
On all retained diagonals and on retained horizontal steps of full-width rows off the horizontal mirrors,
$$
                v\cdot\Delta u\ \ge\ -|\Delta u|^2/2               \tag{8}
$$
for the unit reference direction $v$. This also holds for other horizontal steps except those crossing vertical mirrors between two images of a deep site or lying on horizontal mirrors. Only $O(m)$ horizontal steps in the fixed system have these exceptions. We use $\sum |\Delta u|^2$ for the sum over retained neighboring pairs, including the latter steps. All disk radii below are at least one in the large square. A bound by $O(m^{1-\gamma})$ with some fixed $\gamma>0$ will be called a power saving. The exponent may decrease at each of a fixed finite number of operations.

Here and below a buffered exterior excludes a polygon about each center, with the estimates needed on a region at fixed positive normalized distance from the excluded polygons. We may use a slightly larger exterior for initial estimates and then narrow it by an arbitrarily small fixed amount. This convention also applies to the system of periods. Distances divided by $m$ are uniformly comparable with distances in normalized coordinates $(I/(2m),J/k)$.

**Local estimate.** Suppose (8) holds off disks of total radii with a power saving. Let $\lambda\ge c/m$ and suppose $\sum|\Delta u|^2/\lambda$ has a power saving there. Given the fixed buffer, there exists $\eta_0>0$ such that if
$$
                     |u|\le C\lambda
$$
except on at most $\eta_0 m^2$ vertices of the full-width rows of the buffered region, then throughout the smaller exterior $|u|\le C'\lambda$ off new disks of total radii with a power saving. We may count vertices in the old disks as exceptions.

*Proof.* Use the measure of [TurningPaths §3](TurningPaths.md), with the old radii charged at their centers and $|\Delta u|^2/\lambda$ at retained edge midpoints. It has mass $O(m^{1-\gamma})$ for some $\gamma>0$. Exclude vertices $x$ for which
$$
                \mu(B(x,R))>m^{-\gamma/3}R
                          \quad\text{for some }1\le R\le20m .
$$
As there, triples of greedily selected disjoint balls cover them with total radii $O(m^{1-2\gamma/3})$. Include the old disks and the bounded number of reflected copies. Estimates for the new remaining points use only the **old** disks for the paths.

Take the tree of turns of that proof. Its final length is $L_*=\lfloor c_5m\rfloor$ with $c_5$ fixed small enough that ten such lengths fit in the buffer. Start in a diagonal direction whose scalar product with $u(x)$ is at least $|u(x)|/2$. Begin with length $\lfloor m^{\gamma/8}\rfloor$ and increase by factors at most $2m^{\gamma/8}$ to $L_*$ as in that proof. A segment must avoid the old disks, use (8), and cost at most $\lambda$ in squared changes. The first segment qualifies by the local mass bound. From a segment of length $L$ choose a turning vertex uniformly in its middle third and continue in both directions at angle $\pi/3$, requiring the appropriate parity and avoiding horizontal mirrors at a turn to a horizontal direction. As the two new directions add to the old one, the two resulting projection bounds give a bound in the old direction. For length $L'$ the probability of hitting a disk plus the expected squared costs divided by $\lambda$ is at most
$$
                  C\mu(B(x,12L'))/L=O(m^{-\gamma/3}L'/L)=o(1).
$$
This is the parallel-line estimate of TurningPaths. A disk reaching from beyond that ball is excluded by the local mass bound at a radius comparable with the distance to its center.

Take one extra turn from each final segment with $L=L'=L_*$. On each of its two children choose an endpoint uniformly between half and full length, with full-width parity. If a child is horizontal this parity holds by the choice of the turn. Each endpoint has point probabilities at most $C/L_*^2$ because the two successive directions are nonparallel and both choices have order $L_*$. Thus the sum of the probabilities of exceptional endpoints is at most $C\eta_0/c_5^2$, less than $1/2$ by choice of $\eta_0$. Both children can satisfy the required conditions and the endpoint bounds. The finite tree has size bounded independently of $m$. Summing (8) along each segment costs at most $\lambda/2$ in the scalar comparison. Adding at the turns proves the local estimate. $\square$

We also use the following elementary consequence of a uniform bound. If $\sup |u|\le C H$, with $H=o(1)$, on such an exterior off disks with a power saving, then, on a slightly smaller exterior,
$$
                  \sum|\Delta u|^2\le C' m H^2,\qquad
                  \sum|\Delta u|\le C' m H\log(2+m).             \tag{9}
$$
To see this, fill disks by zero and extend by zero across the boundaries of the working polygons and period system. Write $E$ for the squared sum of this filled field. There are $O(m)$ cut edges and exceptional horizontal steps. Telescoping the three signed projections using (8) bounds the sum of their absolute differences by $C(E+mH)$. The symmetric gradient of the affine interpolant therefore has integral at most $C(E+mH)$. The compactly supported weak $L^1$ estimate of [OuterResonance (10)](OuterResonance.md) gives at most $C(E+mH)/a$ differences exceeding $a$ for every $a>0$. Integrating up to $2CH$ gives $E\le C'H(E+mH)$. Absorb the first term and integrate again, using also the $O(m^2)$ count, to obtain (9).

### 4.1 Starting scale

For $A,B>0$ denote by $P(A,B)$ the polygon
$$
               |y|\le A,\qquad \alpha |x|+|y|/2\le B             \tag{10}
$$
in coordinates $(x,y)=(I/(2m)-1/2,J/k-1/2)$, repeated at the integer translates of the origin. This normalization differs from the one in §3 by $o(1)$ on fixed regions. Use first the exterior of $P(A_0,B_0)$ with fixed positive buffers. The weight is bounded below there since the polygon contains the limiting hole. We can use slightly enlarged polygons throughout.

Assume for the moment $G\le C m^{-\beta}$ and $d\le m^{1-\beta}$ for some fixed $\beta>0$. Put
$$
                              H_0=G+d/m .
$$
On the initial exterior, after choosing the order of axes, the labels with (8) exist and
$$
                         \sup |u|\le C H_0                        \tag{11}
$$
off disks with a power saving. Indeed start with the estimates of [ClearChannels §3, (7)](ClearChannels.md), taking any sufficiently small $\nu>0$ with $2\nu<\beta$. The only property of its disk clearance needed for these initial estimates is a fixed positive lower bound on the weight on the buffered region. They give initial disks with a power saving, $\sup|u|\le m^\nu d/m$, and
$$
              \sum|\Delta u|^2\le 2m^{1+3\nu/2}(d/m)^2 .
$$
The lattice period identifications hold because the mismatch and comparison errors tend to zero. On the retained vertices $\sum |u|^2=O(d^2)$ by the first paragraph of [CutScore §2](CutScore.md), using [PhaseRigidity](PhaseRigidity.md). That argument bounds the real displacement by the phase error on each retained triangle since the rough supremum is $o(1)$, and applies with $d$ as here. The fraction with $|u|>C H_0$ is therefore arbitrarily small for $C$ sufficiently large. The initial squared sum divided by $H_0$ has a power saving, so (11) follows by the local estimate. In particular (9) now holds at $H_0$.

## 5. One propagation step

Suppose $A,B\le .26$ and $2B<1/2$. Outside $P(A,B)$ with buffers suppose $\sup|u|\le C H$ and (9) hold, $G\le H\le C m^{-\beta}$, with disk exceptions having a power saving. Then outside
$$
                           P(2B,A+B)                              \tag{12}
$$
with buffers we have the same assertions, with new disk exceptions having a power saving, at
$$
                          H'=G+H^2 .                              \tag{13}
$$
Use here $A/B$ between $.99$ and $1.01$ as in (1). In the argument we can slightly enlarge $A,B$ to absorb initial clearances. We give the details for a fixed positive margin in (12), first taking the margins of the input estimate sufficiently small. The polygon in (12) contains the preceding one with a positive margin.

### 5.1 Selecting lines

Work first with $\lambda=K H'$ for a large constant $K$ to be fixed. Alternatively use $\lambda=m^\nu H'$ for a small fixed positive $\nu$. A line in one of the three lattice directions is good if it misses the old disks in the fixed system and its squared cost on the working exterior is at most $\lambda$. Lines may meet the polygon itself. Only portions outside with the required clearance will be used. By (9) the number of bad lines per direction is at most
$$
                     C m H^2/\lambda+O(m^{1-\gamma})              \tag{14}
$$
for some $\gamma>0$. We may include the bad lines of reflected copies, so lines used after reflection are good as well. For $K$ sufficiently large the excluded fraction is arbitrarily small. For $\lambda=m^\nu H'$ there is a power saving in the count.

On any good full-width row with $|y|>A$ and fixed small clearance, off the horizontal mirrors, $|U|\le C\lambda$ everywhere, by (8) and the vertical mirror endpoint values. This applies across successive cells by reflection. For the moment consider vertices on such full-width row parity with all three lines good, also requiring fixed small clearance from the horizontal mirrors. We will allow the row to meet $P(A,B)$ in §5.3.

### 5.2 Comparing to a single wall

On a row in the upper part $y>A$ with the above clearances we have $V\le C\lambda$. On a row in the lower part $y<-A$ we have $V\ge-C\lambda$. For a proof, send a path to the reflection of the vertex in the corresponding near horizontal mirror. All parts of the path stay between the row and its reflection, where there is full horizontal clearance from the polygons.

Here are the indices, as in [ClearChannels §4.1](ClearChannels.md). Let $T$ be the integer row distance to the near mirror and $h_0$ a sufficiently small fixed constant with $T>10 h_0 k$ on the rows being tested. Choose independent $a_1,a_2$ of the parity of $T$ in $[h_0 k,1.2h_0 k]$. Write $e'=T\bmod2$. Take four diagonal blocks toward the reflection, with horizontal signs $+,-,+,-$ and lengths
$$
                   T-a_1,\quad a_1+a_2,\quad a_1+e',
                            \quad T-a_1-a_2-e'.
$$
When $e'=1$ take one additional leftward horizontal step after an even number of diagonal steps in $[.3h_0 k,.4h_0 k]$ of the second block. All cuts are on full-width rows off the mirrors. The first and last diagonals are on good lines by reflection. Each internal cut row or intermediate diagonal line has maximum probability $O_{h_0}(1/m)$ under uniform choices, by the nonparallel turns. For the two portions of the second block the line depends on $a_1$ with just a fixed shift for the second portion. The third line varies with $a_2$ for fixed $a_1$. Thus we can require all lines and rows used to be good by (14). The optional step has point probabilities $O_{h_0}(m^{-2})$ by the independent choices of $a_1$ and the step location. Its expected absolute change on retained edges is $O_{h_0}(H\log(2+m)/m)=o(1/m)$ by (9), so its vertical change can simultaneously be made at most $\lambda$. These probability bounds require $K$ large enough after fixing all clearances.

Projecting on each diagonal block costs at most $\lambda/2$ by (8). Each horizontal component at a cut has size $O(\lambda)$ as already shown. Thus, in the upper part, $V_{\rm end}\ge V_{\rm start}-O(\lambda)$, where $V_{\rm end}=2(\ell'-\alpha k)-V_{\rm start}$ in the original cell. This gives the asserted upper bound. The lower part follows by the downward sign.

### 5.3 Leaving the influence of the polygon

We now prove $|u|\le C\lambda$ on full-width parity at all vertices outside (12) with a fixed margin, three good lines and a fixed small clearance from horizontal mirrors. Take the margin so that either $|y|>2B+\delta$ or $\alpha|x|+|y|/2>A+B+\delta$ for some fixed small $\delta>0$. Fix $0<\tau<\delta/10$ sufficiently small. All geometric comparisons below have fixed positive margins. Thus the finite slope $k/(2m)=1/\sqrt3+o(1)$ and rounding by boundedly many mesh steps are harmless.

**Near the middle.** If $|y|\le A+\tau$, the second alternative holds, since $A/B$ is close to one. We have
$$
        \alpha |x|-|y|/2>B+\delta-\tau,\qquad
        \alpha |x|+|y|/2\le\alpha/2+(A+\tau)/2<\alpha-B .
$$
The last inequality uses $A,B\le .26$ and sufficiently small $\tau$. Thus both diagonal lines through the vertex have offsets $\alpha x\pm y/2$ at distance greater than $B$ from $\alpha\mathbb Z$. They miss the polygons throughout the strip between the two horizontal mirrors. In each direction go both upward and downward to endpoints with $.35<|y|<.40$ in their respective halves. We can require full-width rows and three good lines there. Indeed on the incoming line every bad line of either other family excludes at most one point, and there are a fixed positive fraction of $m$ choices. At the upper endpoints $V\le C\lambda$, at the lower ones $V\ge-C\lambda$, and $|U|\le C\lambda$ at all endpoints. In each diagonal direction (8) therefore bounds the projection at the initial point from both sides. This gives the vector bound.

**Away from the middle.** Suppose $|y|>A+\tau$. We can reflect to $x\ge0,\ y>0$ when choosing the geometry, reflecting the signs and estimates as appropriate. Thus $|U|\le C\lambda$ at the start and we have the upper bound on $V$ from §5.2. Go down-left to an intermediate full-width row at height $y'$ between $A$ and $y$, then down-right to the lower part. The constant offset $\alpha x'+y'/2$ of the second line is
$$
                       \alpha x+y'-y/2+o(1).
$$
Its range in the limiting geometry has upper endpoint $\alpha x+y/2>B+\delta/2$ by either alternative above. Its lower endpoint is at most $\alpha/2+A/2<.57$, whereas $\alpha-B>.60$. The range has length at least $\tau$. Therefore a subinterval of choices of fixed positive length stays strictly inside $(B,\alpha-B)$, away from the two ends of the permitted range of $y'$. The second line clears every polygon through the strip, even if it crosses a vertical mirror. The first segment has row clearance. The cut row and second line can be chosen good since both vary with $y'$ and (14) excludes a sufficiently small fraction. Choose an endpoint with $-.40<y<-.35$ as in the first case. We have $|U|\le C\lambda$ at the start, cut and end, and $V\ge-C\lambda$ at the end. Projecting the two downward segments yields $V\ge-C'\lambda$ at the start. This completes the direct comparison.

### 5.4 Removing the power loss

First use $\lambda=m^\nu H'$ with $0<2\nu<\beta$. By (9), $\sum|\Delta u|^2/\lambda$ has a power saving. The failure fraction in the direct comparison is arbitrarily small. In counting it, first fix the buffer required for the local estimate, then take the horizontal mirror strip omitted in §5.3 sufficiently narrow, then use (14). The local estimate thus gives the supremum bound $C m^\nu H'$ off new disks of total radii with a power saving, on a slightly smaller exterior. By (9) there the squared cost is at most $C m^{1+2\nu}(H')^2$.

Now $\sum|\Delta u|^2/H'$ on this exterior has a power saving since $H'=O(m^{-\beta})$. Apply the local estimate again, at scale $H'$, using the direct comparison **with constant $K$ from the old exterior** for its small exceptional area. Newly removed disks have area $o(m^2)$, and all retained displacements are the same original values. The two applications can be given separate fixed buffers. This gives $\sup |u|\le C H'$ and then (9) at $H'$. This proves the propagation step.

## 6. Completing the global lower bound

We may suppose $d\le m\sigma^\rho$, since otherwise the claimed bound below on $d$ is already true. Thus with any sufficiently small fixed $0<\beta<\epsilon\rho$ the hypotheses of §4.1 hold by (3) with $C_0\ge1$. Apply §5 precisely $J_*-1$ times. In each step $A_j,B_j<.26$ since $2B_j=A_{j+1}<1/2$ for the steps used. The constants and buffers can be chosen in advance. Indeed the number of steps is fixed and all desired strict inequalities have positive margins. At the last stage leave a full horizontal strip above $A_{J_*-1}$ and below $1/2$. In each of the earlier stages choose the initial clearance sufficiently small for the next one. The exponent in the disk estimates stays positive through finitely many steps.

On the final strip we thus have (9) with
$$
     H_{J_*-1}\ \le\ C\left(G+(d/m)^{\,2^{J_*-1}}\right).
$$
This follows by iterating (13) from $H_0=G+d/m$. The exception disks meet only $o(m)$ rows, so there are $\gg m$ full-width rows with every edge available. One has total squared displacement differences at most $C H_{J_*-1}^2$. Its $m$ horizontal projections are positive and its two endpoints are on the vertical mirrors. The lengths are at least one by (8) and the actual separation tests. Thus
$$
       \ell'\ge\sum_{\rm row}\sqrt{1-(\Delta V)^2}
              \ge m-C H_{J_*-1}^2 .
$$
Here the last estimate uses the vertical component of the physical displacement. The perturbation $O(m^{-4})$ is $o(\sigma)$ by $|g|\gg1/m$ and (3). We obtain
$$
                       \sigma\le C_6\big(g^2+\sigma^2+(d/m)^{2^{J_*}}\big)
                                                        +o(\sigma) .
$$
The constant is independent of $C_0\ge1$. Take $C_0>4C_6$ in (3). Then $d\ge c m\sigma^\rho$. Since $m\sigma^\rho\to\infty$ this proves the first inequality in (4) for all competitors.

For $g>0$, [OuterResonance §4](OuterResonance.md) and the weighted bound give $F_n(1/m)=\mathcal B_n(m)+O(n(1+mg))$. The slight extension there to $g=o(1)$ follows also from the count in §3 above without any movement and with the unshrunk rectangle in the square. At fixed limiting $b>0$ the area parameter changes by $O(\sigma/m)$, so $\mathcal B_n$ changes by $O(nm\sigma)$ by [HoleWidth §2](HoleWidth.md). Both errors are $o(nm\sigma^\rho)$ because $g=O(\sqrt\sigma)$ and $\rho<1/2$. This proves the remaining statement of Theorem 1.

## 7. Area intervals and populations

For all sufficiently small $b$, $A_0,B_0$ are continuous and strictly increasing by the radial comparison of [HoleWidth §2](HoleWidth.md). The same holds for every term of (1). Uniformly in $i$ as $b\downarrow0$,
$$
                  A_i(b),B_i(b)=(1+o(1))2^i\sqrt{b/\pi}.
$$
Indeed the two entries divided by $2^i$ stay between the minimum and maximum of the initial entries by (1). For every sufficiently large $i$ there is a unique $b_i$ in this small range with $A_i(b_i)=1/2$, and
$$
                    b_i\sim \frac{\pi}{4^{i+1}} .
$$
Here the subscript refers to (1), independently of the records of HoleWidth. The roots strictly decrease since $A_{i+1}>A_i$. Thus $J_*=i$ for $b_i<b<b_{i-1}$. In particular the powers in (4) are comparable to the radius of the limiting hole as the intervals approach saturation. The estimates for any fixed compact subinterval are uniform, by the strict margins or by subsequence extraction.

Choose a nondegenerate compact subinterval of each requested range. There are $\asymp\sqrt n$ consecutive integer $m$ per subinterval with $1-\alpha n/m^2$ in it. Divide these integers into $r$ consecutive blocks. The translated convergent grid of [OuterResonance §5](OuterResonance.md) applied to $m/\alpha$ in each block gives an $m$ with $g=m-\alpha\lfloor m/\alpha\rfloor\asymp r/m$. For example in a block of length $L$ the largest circular gap is $O(1/L)$, so use an interval just to the right of zero of length larger than that bound and with lower endpoint a positive multiple of $1/L$. For $r\le c_\epsilon n^{(1-\epsilon)/2}$ the condition $C_0g^2\le m^{-\epsilon}$ holds for large $n$. All the spacings are interior by $b>0$ and lattice translation averaging, and the reciprocal intervals have widths $o(1)$ at distinct integers. Applying Theorem 1 gives Theorem 2. $\square$

## 8. What the powers control

The estimate at $\sigma=C_0g^2$ and monotonicity give a bound $O(nm g^{2\rho})$ for any individual jump on the first interval from $1/m$ through $1/(m-C_0g^2)$, including the latter endpoint by the trace bound. The total decrease is of that same order. Neither estimate rules out one large jump or a large continuous contribution. The varying value of $J_*$ as $b$ changes describes the dependence of a spatial estimate on hole size. It is not a count of true jumps of $F_n$.

The finite checks in [hole_rounds.py](../../scripts/weighted_flux/hole_rounds.py) use the line rule and independently compute the sets of marks by directed recursion. They test the boundary velocities, all original unit contacts, the projection growth and the number of steps on two parities. The uniform arguments for actual optimal values are in §§2–7.
