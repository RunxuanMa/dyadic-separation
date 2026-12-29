# A finite length bound for two rows of a rigid core

All lengths in this note are in units of the minimum separation. Write $\alpha=\sqrt3/2$. We use a rigid core in $[0,L]^2$, $L>2$, meaning a subpacking of at least two sites whose first-order contact and wall inequalities admit only zero velocity. All references to sites, contacts and paths are within that core. No optimality assumption or asymptotic threshold is used.

**Main bounds.** Every full-height strip of integer width $13\le q<L$ contains at least $q-12$ sites of the core farther than $\sqrt3$ from both horizontal walls. Section 5 applies this to exclude genuine jumps for 120 sites through $t=1/24$.

## 1. Setup

Use an open vertical strip avoiding the vertical walls. Take a component of its induced contact graph, and the upper envelope of the left-to-right contact paths passing through the component, as in [the strip count, §§1–2](../square/J120-support-zh.md). Throughout §§1–3 assume that the component misses the top wall. The directions of the chain edges, oriented right, strictly increase. Every vertex over the open interval is retained. The graph contains no crossing contact edges. For a contact from a chain vertex to a site below the chain, its angle $\phi$ can be taken in
$$
                 \theta_- -120^\circ\le\phi\le\theta_+-60^\circ,       \tag{1}
$$
where $\theta_-,\theta_+$ are the incoming and outgoing directions of the chain. This follows from the lower sector at the vertex and the minimum $60^\circ$ angle between contacts. Each interior chain vertex off the wall has at least one such contact. No chord skipping a chain vertex can be a contact. We call a contact from the chain to a site below it a rung.

We use the following rank test. Select $b>0$ core sites and fix all other velocities at zero. There must be at least $2b+1$ active constraints incident to the selected sites. Otherwise their matrix has a nonzero kernel, or is square and invertible and admits a velocity with all selected inequalities strict.

## 2. An ascending arm

**Lemma 1.** There cannot be nine consecutive chain sites $B_i=(x_i,Y_i)$, $0\le i\le8$, with
$$
              \alpha\le Y_0\le Y_1\le\cdots\le Y_8\le2\alpha .
$$

*Proof.* Suppose otherwise. Write $E(\theta)=(\cos\theta,\sin\theta)$ and $B_{i+1}-B_i=E(\theta_i)$. Then
$$
 0\le\theta_0<\cdots<\theta_7<60^\circ,\qquad
                 \theta_6<30^\circ,                              \tag{2}
$$
since $\sum\sin\theta_i\le\alpha$ and $2\sin\theta_6<\alpha$.

**The lower row.** Within this component, the other sites in $[x_0,x_8]$ are below the chain. Over any $[x_i,x_{i+1}]$, choose the nearer abscissa of the two endpoints. The horizontal difference is at most $1/2$, so the vertical difference is at least $\alpha$. The site is on the lower side of that endpoint, since the rise of the chain on this edge is less than $\alpha$. Its height is at most $Y_{i+1}-\alpha$, and strictly less than $\alpha$ even for the last edge since $\cos\theta_7<1$. All sites of height in $[0,\alpha)$ have pairwise horizontal spacings greater than $1/2$. Their mutual contacts can only be between consecutive sites in horizontal order.

Select $B_2,\ldots,B_6$. Each rung from $B_i$ among them has its lower end in
$$
 [x_i-1/2,\ x_i+c_i],\qquad c_i=\cos(60^\circ-\theta_i)<\alpha           \tag{3}
$$
by (1). In particular the rung lies over $[x_0,x_7]$. Take the smallest closed horizontal interval containing all these lower ends, and select all lower sites of the component in it. Write $a$ for their number. They have heights at most $Y_7-\alpha$.

Here are details accounting for all contacts at this cut.

* The selected lower sites are more than one unit to the right of $x_0$, since $2\alpha-1/2>1$. They lie strictly to the left of $x_7$, hence more than $1/2$ to the left of $x_8$. None touches $B_8$, since the vertical difference exceeds $\alpha$. Any neighbor to the right of $x_8$ has horizontal difference less than $1/2$ from $B_8$, so it has height less than $\alpha$ or greater than $Y_8+\alpha$. The latter is impossible by the height bound on the selected sites. Thus even possible contacts beyond the strip on the right are counted in the row of sites of height less than $\alpha$.
* Within $[x_0,x_8]$ a neighbor belongs to this component. Contacts from selected lower sites to the chain can only reach $B_1,\ldots,B_7$. A lower site touching $B_1$ has abscissa at most $x_1+c_1$, and one touching $B_7$ has abscissa at least $x_7-1/2$, by (1). The respective overlaps with (3) have length less than $1/2$, since $c_j<\alpha<\cos\theta_j$ for $1\le j\le6$. Thus any such selected site is the first or last selected lower site and already has a rung to a selected $B_i$. A lower site with two rungs touches consecutive vertices, by [the projection lemma](../square/J120-support-zh.md) (the proof only uses (1) and strict turning). For clarity, if it touched $B_i,B_j$ with $j\ge i+2$, project onto the bisecting direction of $\theta_i,\theta_{j-1}$. With $b=(\theta_{j-1}-\theta_i)/2$ the difference of the two putative lower ends would have projection at least $(j-i-1)\cos b+\sqrt3\sin b>1$. Therefore there are at most two rungs. When there are two, the lower site is exactly
$$
 D_i=B_i+E(\theta_i-60^\circ),\qquad 1\le i\le6.                   \tag{4}
$$
Its height $Y_i-\sin(60^\circ-\theta_i)$ is positive by (2).

**Wall rungs.** A selected lower site on the wall with a rung must touch a selected vertex $B_i$. We claim it has the form
$$
 W_i=(x_i+r_i,0),\qquad r_i=\sqrt{1-Y_i^2},\qquad 2\le i\le6,
 \quad 0<r_i<1/2 .                                                 \tag{5}
$$
Indeed $Y_i>\alpha$. Suppose instead that $W=(x_i-r_i,0)$ is present, allowing $r_i=0$. Since $Y_i\le1$, $\sin\theta_{i-1}\le1-\alpha$ and $\cos\theta_{i-1}>.99$. The site $W$ cannot also touch $B_{i-1}$ by (4). Its required left neighbor $V$ is a lower site over $[x_{i-2},x_i]$, since $x(W)-1>x_{i-2}$ and no earlier chain site can reach it. Choose a rung at $B_{i-1}$ ending at $U$. By (1), $x_{i-1}-.5\le x(U)\le x_{i-1}+\alpha<x_i$. Both $U,V$ have heights at most $1-\alpha$, so their horizontal distances from $W$ exceed $.99$. The displayed bound for $x(U)$ rules out $U$ to the right of $W$. Thus $U,V$ both lie horizontally in $[x_{i-1}-.51,x_{i-1}+.01]$, forcing $U=V$ by separation and their height bounds. The unit quadrilateral $B_{i-1} B_i W U$ is a rhombus, yielding $y(U)=-\sin\theta_{i-1}<0$. This proves (5).

**Counting.** Call an index $i\in\{1,\ldots,6\}$ marked when $D_i$ or $W_i$ occurs among the selected lower sites. The two are mutually exclusive at one index. At $B_i$ their directions would be $\theta_i-60^\circ$ and $-\arcsin Y_i$ with difference less than $60^\circ$. Marks occur in the open slots $(x_i,x_{i+1})$ and hence in index order.

We show that consecutive marks $i,i+1$ require a missing contact between consecutive lower sites somewhere between the two marks, counting the marked sites themselves as possible endpoints. Two $W$ marks are impossible since $r_i>r_{i+1}$ would give horizontal distance less than one. A $D_i$ followed by $W_{i+1}$ would give two directions at $B_{i+1}$, namely $\theta_i-120^\circ$ and $-\arcsin Y_{i+1}$, differing by less than $60^\circ$.

For the other two cases the second mark is $D_{i+1}$. Put $c=c_{i+1}$, $d=y(D_{i+1})$, $s=60^\circ-\theta_{i+1}$. Every lower site between the marks, and the marks themselves, have height at most
$$
 H=Y_{i+2}-\alpha\le \alpha-\sin\theta_{i+2}
             <\sin(60^\circ-\theta_{i+1})=\sin s .
$$
The strict inequality uses $\sin u+\sin(60^\circ-u)\ge\alpha$ for $0\le u\le60^\circ$. Consequently a lower site strictly between the marks has horizontal distance greater than $c$ from $D_{i+1}$, so it lies to the left of $x_{i+1}$ and has height at most $Y_{i+1}-\alpha<d$.

* If the first mark is $D_i$, there is no room for this intermediate site since $x_{i+1}-x(D_i)\le1/2$. The two marked sites do not touch. Their distance is $\cos b+\sqrt3\sin b>1$ for $b=(\theta_{i+1}-\theta_i)/2$, by (4).
* If the first mark is $W_i$, then $x(D_{i+1})-x(W_i)=\cos\theta_i+c-r_i>1$, using $\cos u+\cos(60^\circ-u)\ge1.5$ on $[0,60^\circ]$. If the first intermediate site touched $W_i$, its height $y\in[0,d]$ and abscissa $x=x(W_i)+\sqrt{1-y^2}$ would give
$$
 |(x,y)-D_{i+1}|^2\le(c+1-\sqrt{1-y^2})^2+(d-y)^2 .
$$
The right side is convex in $y$ after expansion. Its endpoint values $c^2+d^2$ and $(c+1-\sqrt{1-d^2})^2$ are both less than one, since $d<\sin s$ and $c=\cos s$. This contradicts separation.

Let $p$ count the marks and let $g$ count the missing contacts between consecutive selected lower sites. The intervals between consecutive marks used above are disjoint in their lower-row edges. Hence $p-g$ is at most the number of runs of marks, at most three on six indices.

Finally the five selected chain sites have six chain edges incident to them. The lower row contributes at most $a+1-g$ edges including both ends. The rungs and wall constraints together contribute at most $a+p$, by (4) and (5). Thus at most
$$
                     6+(a+1-g)+(a+p)\le 10+2a
$$
constraints meet the $5+a$ sites. This violates the rank test. $\square$

## 3. Joining the two arms

**Lemma 2.** At most twelve consecutive chain vertices have height at most $2\alpha$.

*Proof.* Take a block $B_0,\ldots,B_{n-1}$ of $n\ge13$ such vertices. There can be no bottom vertex in the block. Indeed, from a bottom vertex in either direction the first positive rise is followed by an edge with angle greater than $30^\circ$ above the horizontal if the first angle was at most $30^\circ$, by [the depth estimate, §2](../square/J120-support-zh.md). All subsequent rises are greater than $1/2$. Even allowing two bottom vertices gives at most $2+2\cdot4=10$ vertices.

Call heights below $\alpha$ low and all others high. There are at most two low vertices, contiguous, by the same depth estimate. In detail, at a vertex with incoming and outgoing angles $\theta_-,\theta_+$ put $d=\max(-\theta_-,\theta_+)$. If $d\le60^\circ$, (1) gives height at least $\sin(60^\circ-d)$, so the higher neighbor is at height at least $\alpha$. For $d>60^\circ$ the rise alone suffices. Thus three consecutive low vertices are impossible, and the low vertices form an interval by convexity.

Choose a central pair of consecutive vertices containing a minimum and all low vertices. If two vertices attain the minimum take those two. Leave some freedom in this choice in the unique minimum case. The $a$ sites on the left and $b$ sites on the right of the pair are high and rise outwards, with $a+b=n-2$. Lemma 1 on each side gives $a,b\le8$, so $a,b\ge3$.

**The cut and its slots.** Select $B_2,\ldots,B_{n-3}$ and all lower sites between the extreme ends of their rungs, inclusive. The following details allow the rank count of §2 on the joined block.

1. The two outermost edges on each side lie between high vertices. On either side in outward coordinates their angles satisfy $0<\theta_{\rm inner}<30^\circ$ and $\theta_{\rm outer}<60^\circ$, by the total rise bound $\alpha$. Thus in the original orientation $|\theta_i|<30^\circ$ for $1\le i\le n-3$, and all block edges have absolute angle less than $60^\circ$. Every lower site over the block in this component has height less than $\alpha$, by the nearest-abscissa argument with the larger endpoint height.
2. The lower ends of all selected rungs lie in $(x_1,x_{n-2})$, since their horizontal offsets have magnitude less than $\alpha$ by (1), whereas the intervening edges project more than $\alpha$. The same terminal argument as in §2 applies at both ends. For instance, the selected lower sites are more than $1/2$ to the left of $x_{n-1}$ and have height at most $Y_{n-2}-\alpha$ if they are over the right arm. For the terminal test only sites within one horizontal unit of $x_{n-1}$ matter. These lie over the last part of the right arm, since the final two edges project more than one. Hence they do not touch $B_{n-1}$, and any neighbor beyond $x_{n-1}$ has height less than $\alpha$. A selected lower site touching $B_{n-2}$ is within $1/2$ to its left by (1) and the positive incoming angle. It must be the last selected lower site, already incident to a selected rung. The reflected tests hold on the left. Thus the lower row still contributes at most $m+1-g$ edges for $m$ selected lower sites and $g$ missing consecutive contacts. All rungs incident to a selected site have their lower end selected, and at most two rungs meet there, with two possible only at $D_i$ for $1\le i\le n-3$.
3. Count one mark for each double rung $D_i$ and one for each selected lower site on the wall with at least one rung. A wall double gets two marks. A double is in the open slot between $B_i,B_{i+1}$. A wall site with a single rung attaches to $B_j$ for $2\le j\le n-3$, in one of its two adjacent slots by (1). If directly below $B_j$, assign it to either adjacent nonhorizontal slot. Such a slot exists by strict turning. The slots used are $1,\ldots,n-3$.
4. A slot carries at most one marked site. Two wall sites are excluded by the slot width, with the horizontal equality excluded by the assignment rule. To check a double versus a wall site, reflect so $0\le\theta_i<30^\circ$. At $B_i$ the directions $\theta_i-60^\circ$ and $-\arcsin Y_i$ differ by less than $60^\circ$ whenever the latter exists, since $Y_i>0$. At $B_{i+1}$ existence of the double gives $Y_{i+1}\ge\sin(60^\circ+\theta_i)$. The directions $\theta_i-120^\circ$ and $-180^\circ+\arcsin Y_{i+1}$ again differ by less than $60^\circ$. Hence the only slot with two marks is one whose double is itself on the wall.

Write $p$ for the number of marks. The $N=n-4$ selected chain sites have $N+1$ chain contacts, and the rungs and walls contribute at most $m+p$ rows. The rank test therefore requires
$$
                    n-5=N-1\le p-g.                               \tag{6}
$$

**Outer slots.** On each arm use outward coordinates. There are $a-2$ and $b-2$ available slots joining high sites on the respective arms, since the outermost edge on each side is not used. The estimates of §2 show that within each such string the number of marks less the gaps between its marked sites is at most the number of runs, hence at most the ceiling of half its length. Here are the hypotheses for applying those estimates.

* A slot $i$ in outward order has $0<\theta_i<30^\circ$ and an earlier edge with angle $\ge0$. The left end of the slot has height at least $\alpha$. Thus its double is off the wall. The wall-rung argument excluding a wall site to the left of the right endpoint applies, using the preceding edge and the rung at the left endpoint. That argument needs the preceding rise to be nonnegative and the left endpoint to be high. It does not require the vertex preceding the left endpoint to be high. In particular (when the right endpoint has height at most one) the two edges project more than $.99$ each, and the three relevant heights are at most one. The only wall mark possible is therefore on the right of the left endpoint, allowing zero horizontal offset at that endpoint.
* The tests on consecutive slots in §2 only need the next edge after the pair to have angle larger than the second and less than $60^\circ$, and its terminal height at most $2\alpha$. The arguments for right wall marks still hold for a zero offset. For a wall mark following a double the shared vertex is strictly above $\alpha$ and the direction difference is strictly less than $60^\circ$.

**Central slots.** Three slots remain, joining the central pair to one another and to the nearest high vertex on either side. We show their net contribution is at most three, using gaps between their own marks only, with one horizontal exception treated separately.

A wall double on a nonhorizontal edge makes its lower endpoint low and its higher one strictly above $\alpha$, by (4) in outward orientation. It therefore occurs on a transition out of the low vertices. If both central vertices are low, there is no lower site over their intervening slot, by the nearest-abscissa argument. Each transition contributes at most two marks. If both carry wall doubles, the distance between them is greater than two. Indeed their edge directions differ by $2u$ with $0<u<30^\circ$, and the projection along the angle bisector is at least $2\cos u+\sqrt3\sin u>2$. All lower sites between them have height at most $1-\alpha$ because all four endpoints have height at most one. A lower contact would project more than $.99$, whereas the doubles are horizontally at most $1+2\alpha<2.97$ apart. Thus they cannot be connected by consecutive lower contacts and a gap can be subtracted.

With exactly one low vertex, if a wall double occurs, choose the central pair to consist of that vertex and the high endpoint of a wall double. This choice is allowed by the bounds $3\le a,b\le8$ above. The next slot outwards on this side joins high vertices. It has no mark or costs a gap next to the wall double. Indeed the left-wall exclusion for that next slot uses the nonnegative preceding rise, and the tests $D_i,D_{i+1}$ and $D_i,W_{i+1}$ in §2 use only $\theta_i>0$ and $Y_{i+1}>\alpha$ at this transition, with $D_i$ now on the wall. If the other transition also carries a wall double, the two doubles at the low vertex have distance $\cos u+\sqrt3\sin u>1$ where $0<u<30^\circ$ is half the direction change. Their horizontal distance is less than $2\alpha$ and the lower sites between them have height at most $1-\alpha$. As before, two consecutive lower contacts would require more horizontal room, so there is another gap. This proves the claimed bound of three. Without wall doubles the bound holds immediately.

The remaining case of a horizontal wall double forces both central heights to equal $\alpha$, a shared minimum. Count its two marks. On each side the slot immediately adjoining the minimum can now be included in the outer string. Its left endpoint in outward coordinates is high, and the preceding edge is horizontal. All the outer-slot tests still apply, including the possibility of a wall contact at offset $1/2$ at that minimum. The first rising edge has strictly positive angle.

Consequently, in the ordinary case
$$
 p-g\le\lceil(a-2)/2\rceil+\lceil(b-2)/2\rceil+3\le n/2+1 .
$$
In the horizontal exception the upper bound is
$\lceil(a-1)/2\rceil+\lceil(b-1)/2\rceil+2\le n/2+1$.
Both contradict (6) for $n\ge13$. $\square$

## 4. A strip theorem

**Theorem 3.** In an arbitrary rigid core at unit separation, each full-height closed vertical strip of integer width $13\le q<L$ contains at least $q-12$ core sites with
$$
                        \min(y,L-y)>\sqrt3 .                         \tag{7}
$$
The rotated assertion holds as well.

*Proof.* Work first with an open strip whose bounding lines contain no sites and avoid the vertical walls. Choose any component of the graph it induces on core sites. If the component meets both $y\le2\alpha$ and $y\ge L-2\alpha$, a path between these sets has a portion with its endpoints in the respective sets and all its internal vertices outside them. This portion has at least $\lceil L-4\alpha\rceil-1\ge q-4$ internal vertices. Otherwise, after reflection the component misses $y\ge L-2\alpha$. Its upper envelope has at least $q$ vertices over the open strip since the horizontal projection of a contact has length at most one and both terminal portions have projection less than one. The vertices with $y\le2\alpha$ are consecutive by convexity and there are at most twelve by Lemma 2. This proves (7). Approximate an arbitrary closed strip by the strips just used. There are finitely many sites, and the strict height test is independent of the strip position, so the same count holds. $\square$

In particular, for any packing in the unit square with separation $t<1/13$, a single full-height closed strip of width $13t$ in which all sites lie within $\sqrt3\,t$ of the horizontal walls rules out a rigid core. For an optimizer this precludes a true jump at that spacing by [Paper II](../polytopes/SeparationPolytopes.tex#L163). Compare [the earlier two-row theorem](TwoRows.md), which used width $10^5t$. The estimate concerns the positions of actual sites. A prediction based only on a limiting density would not suffice.

## 5. Application to 120 sites

**Theorem 4.** Every global optimizer with 120 sites in the unit square at $0<t\le 1/24$ can be approximated by configurations of separation strictly greater than $t$. In particular $F_{120}(t)=F_{120}(t+)$ there.

*Proof.* The interval up to $1/25$ was settled in [the strip count](../square/J120-support-zh.md). We give the comparison for $24\le L=1/t\le25$.

Use the notation of [§5 there](../square/J120-support-zh.md), with $u=\min(x,1-x)$, $v=\min(y,1-y)$, $w=\min(u+v,1/2)$, $b_k=(1-kt)/2$ in unit-square coordinates. Keep the same corner bounds $r_0,\ldots,r_{13}$ and $h=r_{13}t$. This time use $C(0)=0$ and $C(k)=C_{24}(k)$ from [Theorem 1](../square/J120-support-zh.md) for $1\le k\le17$. In particular $C(17)=30$. The new table $A(t)$ has four copies of each $r_it$ for $0\le i\le12$, eight copies of $h$, and $2(C(k)-C(k-1))$ copies of each $b_k$. There are 120 entries, with $b_{17}\ge h$. Form $\nu$ from $A(1/24)$ by putting mass $1/8$ on each of the eight square images of each entry on the bottom edge, counting multiplicity. Set
$$
 V(z)=\int |z-z'|\,d\nu(z'),\quad W(z)=V(0,0)-V(z),\quad
 f(u)=W(u,0),\quad p=f(h).
$$

Split the comparison into the following two closed intervals.

|$L$|$d_1$|$d_2$|upper bound before depth|trial lower bound|
|---|---:|---:|---:|---:|
|$[24,97/4]$|2.08|3.48|5467.329|5391.59|
|$[97/4,25]$|2.00|3.30|5466.953|5398.45|

For a row with right endpoint $B'$ put $h_0=r_{13}/B'$ and $z_0=.866/B'$. The [integer certificate](../../scripts/check_j120_layers.py) verifies
$$
\begin{aligned}
 V(u,0)-V(u,jz_0)&>d_j\qquad (j=1,2,\ h_0\le u\le1/2),\\
 V(u,0)+V(v,0)-V(u,v)-V(h_0,0)&>2d_2\qquad (h_0\le u,v\le1/2).
\end{aligned}
$$
Define $P(u,v)$ to vanish unless $u\ge b_{17}$ and $v\ge\alpha t$. In this region it equals $d_1$ for $v\le2\alpha t$, and $d_2$ for $v>2\alpha t$. Then
$$
 W(u,v)\ge\min(f(w),p)+(f(u)-p)_++(f(v)-p)_+
                           +P(u,v)+P(v,u).
$$
Indeed, if both coordinates are below $h$, use convexity and symmetry as in the earlier comparison. If only $u$ reaches $h$, the first three terms sum to $f(u)$ and the first certificate inequality pays for $P(u,v)$ by coordinate monotonicity. The reversed case is identical. When both coordinates reach $h$, the second inequality pays for both prices since $h\ge h_0$.

If there is a rigid core, the earlier depth bound at width 17 gives at least 15 qualifying sites for the first price in each direction, including the sites eligible for the higher price. Theorem 3 gives at least five for the higher price. Summing the preceding inequality, using the corner and strip bounds to price the first three terms exactly as in the earlier comparison, and applying [conditional negative definiteness](../square/J120-small-spacing-zh.md), gives
$$
 S(X)\le \sum_{z\in A(t)} V(z,0)-\tfrac12\int V\,d\nu-2(10d_1+5d_2).
$$
The first two terms together are convex in $t$. The table gives their joint upper bounds by checking the three endpoints. The deductions are $76.4$ and $73$, respectively. In each case this puts the entire rigid-core class strictly below a feasible trial at the smallest $L$ in the interval. The trial remains feasible for all larger $L$ in the interval. This rules out a rigid core in every optimizer, as required. $\square$

**Trial and arithmetic.** At the left endpoint of each interval take $a=.866026$ in separation units. The lower-left sites are
$$
 (0,j)_{j=0}^9,\quad(a,j+1/2)_{j=0}^4,\quad(2a,j)_{j=0}^3,
 \quad(2a+j,0)_{j=1}^7,
$$
together with $(2a+1,1),(2a+2,1),(2a+1,2),(2a+3.5,a)$. Reflect in both midlines and divide by the side length. The certificate tests all 7140 squared distances with integer coordinates in millionths of a separation unit. Lower bounds on the score are respectively
$$
 \frac{129398244424481868}{24000000000000},\qquad
 \frac{130912524456906116}{24250000000000}.
$$

For the potentials use coordinate denominator $\operatorname{lcm}(24000,25000,97000,8192)$ and evaluate distances between integer numerators by bounding $10^6\sqrt d$ by its integer floor and that floor plus one, with $d$ the squared distance. For an interval or square the positive terms are evaluated at the coordinatewise largest arguments, the negative terms at the smallest, using monotonicity. Subdivide in halves if this test fails, with a hard failure if an integer box cannot be halved. Symmetry allows the half $v\le u$ in the second test. Only closed cells disjoint from the test region are omitted. The upper bounds before the depth deductions, in increasing order of $L$, have common denominator $119193600000000000$ and numerators
$$
 651670522343986635388,\quad651625758855042122420,\quad
 651515258923653586964.
$$

To reproduce the application, first run the earlier checks in [§6 of the strip count](../square/J120-support-zh.md), then run the following from the repository root.

~~~sh
python3 -B scripts/check_j120_layers.py
~~~

The remaining interval $(1/24,T_{120})$ is not decided by these estimates.
