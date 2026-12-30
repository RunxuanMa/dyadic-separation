# Six shallow vertices and a slope threshold in a rigid passage

Work at unit separation in a square of side $L>2$. In a [rigid core](../polytopes/SeparationPolytopes.tex), take an open vertical strip avoiding the side walls, and a component of the induced contact graph that misses the top wall. Use the upper envelope of the strictly rightward contact paths through this component, as in [the envelope lemma](../square/J120-support-zh.md). Retain every contact vertex.

**Theorem.** If seven consecutive envelope vertices in the strip have heights at most $3/2$, some one of their six edges has absolute vertical increment at least $1/2$.

**Corollary.** At most **six** envelope vertices have height at most $6/5$. In particular every full-height closed strip of integer width $q<L$ contains at least $q-6$ core sites of depth $\min(y,L-y)>6/5$. Both statements apply with the axes exchanged.

This strengthens the [seven-site estimate](SevenSites.md). The two ingredients are a restriction on changes of offset between two rows of contacts, and a dependence among rows of the rigidity matrix at a horizontal minimum. The result applies to any core size. It does not assume optimality of the distance sum. The [independent arithmetic check](../../scripts/peak_paths/shallow_turns.py) verifies the rational margins and computes the rank of the horizontal configuration.

## 1. A cut with five upper vertices

Suppose the theorem fails. Write the seven vertices as $B_i=(x_i,Y_i)$ for $0\le i\le6$ and
$$
 B_{i+1}-B_i=E(\theta_i),\qquad E(u)=(\cos u,\sin u),\qquad
 -30^\circ<\theta_0<\cdots<\theta_5<30^\circ .
$$
Strict turning follows from the single-site velocity test at the upper envelope. Throughout, $\alpha=\sqrt3/2$ and all terminating decimals are rational.

Any upper vertex off the wall needs at least one contact other than its two chain edges. Such contacts are called rungs. Their directions from the upper vertex satisfy
$$
                      \theta_- -120^\circ\le\phi\le\theta_+-60^\circ,       \tag{1}
$$
using the incoming and outgoing directions, by separation and the envelope property. Hence at an internal vertex off the wall, $Y_i>1/2$. In fact there is no wall vertex in this block. There can be at most two, necessarily adjacent. The first step out of the wall group on its longer side would reach an internal vertex at height less than $1/2$. The end heights are also greater than $1/2$ if they are at least the adjoining height. For the other end heights we will only use nonnegativity.

All component sites over $[x_0,x_6]$ other than the seven are below the envelope. Call them lower sites. In their slot $[x_i,x_{i+1}]$ they are within horizontal distance $1/2$ of an endpoint. They must be below this endpoint by at least $\alpha$, since the rise or fall across the slot is less than $1/2$. Thus their heights are bounded by the larger endpoint height minus $\alpha$, in particular by
$$
          H_0=3/2-\alpha<.634,\qquad
          \sqrt{1-H_0^2}>.773 .
$$
Only consecutive lower sites can touch each other. A rung from $B_1,\ldots,B_5$ ends strictly between $x_0,x_6$, with horizontal offset of absolute value less than $\alpha$ by (1). No lower site touches two nonconsecutive upper vertices by the [projection lemma](../square/J120-support-zh.md#3-两个单点列之间的支撑点). A double rung ends at
$$
                      D_i=B_i+E(\theta_i-60^\circ)
$$
in the open slot $i$.

Select $B_1,\ldots,B_5$ and all $a$ lower sites between the extreme lower ends of their rungs, including those ends. A selected lower site touching $B_6$ is the last selected one. Indeed its horizontal distance to $B_6$ is at most $\cos(60^\circ+\theta_5)$ by (1) at $B_6$ applied to a leftward rung. If $\theta_5\ge0$ this is at most $1/2$, and otherwise $|\sin\theta_5|\le1/4$ by the total fall over six edges, giving a bound less than $.71$. Thus such a site already touches a selected upper vertex. The other end is symmetric.

### External lower contacts

Apart from rungs, all contacts of the selected lower sites over $[x_0,x_6]$ go to lower sites, since their neighbors there are in the same component. We show that at the right cut there is at most one lower contact leaving the selected row, including possible neighbors beyond $x_6$.

Consider a selected lower site $U$ with $x_6-x(U)\ge.773$. If it has a contact $R$ with $x(R)>x_6$, then $x_6-x(U)<1$ and $x(R)-x_6\le.227$. Hence $|y(R)-Y_6|>.973$. The nearer of $B_5,B_6$ in abscissa is within $1/2$ of $U$, and $y(U)\le Y_6+1/2-\alpha$. For clarity, if $U$ is just to the left of $B_5$, its horizontal distance from $B_5$ is less than $1-\alpha$ and the same height bound follows in the preceding slot. Thus $R$ is below $B_6$, at height less than $.527$. Sites of height below $\alpha$ have mutual horizontal spacings greater than $1/2$. Consequently such a contact cannot skip another selected lower site. From the rightmost selected site at this margin there can be at most one lower contact to the right, whether or not it passes $x_6$.

Only the last selected site can have margin less than $.773$. It is then to the right of $B_5$ and has a rung to $B_5$, since a rung from an earlier vertex cannot reach it. Write $U=B_5+E(\phi)$ and $\theta=\theta_5$. Then $-90^\circ<\phi\le\theta-60^\circ$. Any rightward contact from $U$ other than to $B_6$ has direction $\psi\le\theta$. Indeed the unit circles about $U,B_6$ intersect at $B_5$ and $U+E(\theta)$, and the open arc in directions $(\theta,\phi+180^\circ)$ from $U$ is inside the disk about $B_6$. If $\theta<0$ the bound $y(U)<.634$ already leaves less than $60^\circ$ for such contacts. If $\theta\ge0$, then
$$
 y(U)\le3/2-\sin\theta-\sin(60^\circ-\theta)
       =3/2-\sin(60^\circ+\theta)<\sin(60^\circ-\theta),
$$
since $\sqrt3\cos\theta>3/2$. Hence $\psi>\theta-60^\circ$, again allowing at most one. This proves the claim, and reflection handles the left cut.

### Marks and rank

Let $g$ count missing contacts between consecutive selected lower sites. Mark each selected double and each selected wall site with a rung, giving a wall double two marks. Let $p$ be the number of marks. The number of constraints incident to the selection is at most
$$
             6+(a+1-g)+(a+p)=2a+7+p-g.                               \tag{2}
$$
Here the first term counts chain edges, the second lower contacts, and the third rungs and wall constraints. Fixing all other velocities, the only solution to the remaining homogeneous inequalities is zero. This requires at least $2(a+5)+1$ rows by the [rank test](ShortPassages.md). In particular
$$
                               p-g\ge4.                               \tag{3}
$$
If equality holds, the matrix must have full column rank with precisely one more row than columns. There can be no dependence on a proper subset of its rows. In fact the row cone must be the whole space by separation, so there exists a dependence with every coefficient positive, and the dependence space has dimension one.

## 2. Ordering the rungs and the marks

Assign a double to its slot. Assign a marked wall single to the slot containing it, using an adjacent rising slot in the outward orientation if it is directly below its vertex. It has a rung to a selected vertex, and only slots adjoining that vertex are possible by (1). In any slot there is at most one marked site. Two wall sites could share a slot only at both ends of a horizontal slot, excluded by the convention. A double and a different wall site cannot share a slot either. After reflecting to $\theta_i\ge0$, a wall site connected to $B_i$ on the right has rung direction between $-90^\circ$ and $\theta_i-60^\circ$, less than $60^\circ$ from the double rung. At $B_{i+1}$, existence of the double gives $Y_{i+1}\ge\sin(60^\circ+\theta_i)$. The direction to a wall site in the slot from that endpoint would lie between $\theta_i-120^\circ$ and $-90^\circ$, again too close.

All incidences of rungs are ordered. In fact an inversion with distinct lower ends would force two segments to cross, or one can use the horizontal spacings directly. For consecutive upper vertices the possible reversed displacement is at most
$$
  \cos(60^\circ-\theta_i)+\cos(60^\circ+\theta_i)-\cos\theta_i=0
$$
by (1), and the nonconsecutive case follows from the offset and edge bounds. At the endpoints only the directions into the block need to be considered.

Consider the increasing string of slots with $\theta_i>0$, and treat the negative string in the outward orientation by reflection. An ordinary mark on this string is a double (one mark) or an outward wall single
$$
                 W_i=(x_i+r_i,0),\qquad r_i=\sqrt{1-Y_i^2},
$$
touching $B_i$ in slot $i$. In either case $Y_i\ge\sin(60^\circ-\theta_i)>1/2$ and $Y_{i+1}\ge\sin(60^\circ+\theta_i)>\alpha$. For a double on the wall, $Y_i=\sin(60^\circ-\theta_i)<\alpha$, so it occurs only on a transition from below $\alpha$ to above it.

An inward wall single $W$ touching $B_{i+1}$ in slot $i$ is impossible when $\theta_{i-1}\ge0$. To check this, $Y_{i+1}\le1$ and $B_i$ has a rung to some $U$ with $x_i-1/2\le x(U)<x_{i+1}$. All lower sites over the two slots have height at most $1-\alpha$. If $Y_i<\alpha$, both $U$ and $W$ lie more than $1/2$ to the right of $B_i$ in abscissa by separation from that vertex, forcing equality. If $Y_i\ge\alpha$, then $\cos\theta_i>.99$ and $x_i+.49<x(W)<x_i+1$. At $W$ a left contact $V$ is required. It lies over the two slots and is a lower site since $W$ has a single rung. Both $U,V$ have horizontal distances greater than $.99$ from $W$, and $U$ cannot be this far to the right. Both are in $[x_i-.51,x_i+.01]$, so they coincide. The rhombus $B_i B_{i+1} W U$ gives $y(U)=-\sin\theta_i<0$, impossible.

Thus each string has at most one extra mark, an inward single in its first slot, or a wall mark on a double. They cannot coexist. A wall double leaves all earlier slots of the string with both heights below $\alpha$, which allows no lower site.

## 3. A change of offset can occur at most once

Take consecutive ordinary marks in the positive string, at slots $i<j$, and put $m=j-i\le5$. We prove there must be a lower gap between the marked sites. The proof also works for $\theta_i=0$ when the first mark is a double, with the exception specified below.

First suppose the second mark is $D_j$. If the lower contacts were unbroken, at least $m+1$ steps would be needed. For $\gamma=(\theta_i+\theta_j)/2$ and $\beta=(\theta_j-\theta_i)/2$ we have
$$
                  (D_j-D_i)\cdot E(\gamma)
               \ge m\cos\beta+\sqrt3\sin\beta>m .
$$
Use the expression for each double as the midpoint of its edge plus $\alpha E(\theta-90^\circ)$, and $m\tan(\beta/2)<\sqrt3$. When the first mark is $W_i$, the same projection bound holds because both coordinates of $D_i-W_i$ are nonnegative by (1), using the formula for $D_i$ whether or not it exists.

List rung incidences in order, starting with the last incidence of the first mark and ending at the first incidence of $D_j$. Thus the upper indices run from $i+1$ for a double, or $i$ for a single, to $j$. Every intermediate upper index occurs. Include all intermediate rungs. No intermediate lower site has two rungs, since that would give another ordinary mark. The lower indices therefore advance strictly, and the upper index advances by zero or one.

Write $r=x(U)-x_k$ for the horizontal displacement of each listed rung $B_k U$. The bounds in (1) give
$$
             -1/2\le r\le c=\cos(60^\circ-\theta_j)<\alpha.
$$
If both indices advance by one, the unit quadrilateral is a rhombus and $r$ stays constant. If the upper index stays fixed, the lower index advances by only one since $1/2+\alpha<2\cdot .773$. The two rungs then differ by $60^\circ$. The first displacement is negative and the second positive, since both directions lie between $-120^\circ$ and $\theta_j-60^\circ<-30^\circ$.

The remaining change advances the upper index by one and the lower by at least two. Every strictly intervening lower site has no rung, by ordering. It must be on the wall, since at most two lower contacts are available. Three or more steps are impossible because their span would be greater than $2\cdot .773+1>1+1/2+\alpha$. Thus exactly two steps occur, through a wall site. The change in $r$ is greater than $2\cdot .773-1>1/2$, so the new displacement is positive.

**The initial displacement of this two-step change is strictly negative.** Write $B_k U,B_{k+1}V$ for the two rungs, $r,r'$ for their displacements, and $J(y)=\sqrt{1-y^2}$. Put
$$
    s=\sin\theta_j,\qquad u=1/2-s,\qquad q=\sin(60^\circ-\theta_j),
    \qquad z=3/2-\sin(60^\circ+\theta_j).
$$
Here $0<u<1/2$. If $r\ge0$, then $0\le r<r'\le c$, and $Y_k,Y_{k+1}\le Y_j\le3/2-s$. Consequently
$$
 y(U)\le u+1-J(r),\qquad y(V)\le z .
$$
Since $|J'|<1$ on $[0,H_0]$ and $1-J(r)\le r$, we have $r+J(y(U))\ge J(u)$. The two lower links through the wall would require
$$
                 1+c\ge \cos\theta_k+r'=r+J(y(U))+J(y(V))
                        \ge J(u)+J(z).
$$
Yet $q-z=\sqrt3\cos\theta_j-3/2=3u(1-u)/(\sqrt3\cos\theta_j+3/2)>.45u$ and $q+z=1+u$. Hence
$$
 J(z)-c=\frac{(q-z)(q+z)}{J(z)+c}>.225u(1+u)>.54u^2>1-J(u).
$$
This contradiction proves the strict sign.

Thus every change other than a rhombus takes a negative displacement to a positive one and costs exactly one extra lower step. From a double there are at most $(m-1)+1=m$ lower steps. From a wall single the initial displacement is nonnegative so there are at most $m$ steps as well. This contradicts the required $m+1$.

### When the second mark is a wall single

Here the end height $Y_j$ is at most one. From the first mark onwards the total rise is at most $1/2$, so $x_j-x_i\ge m-(1-\alpha)$ by convexity of $1-J$. The span between marks exceeds $m-1$, since the first offset is strictly less than $\alpha$.

For a first mark $D_i$ put $h=Y_j-\alpha$. Unless $\theta_i=0$ and $j=i+1$ with $Y_j=\alpha$, we have $0<h\le1-\alpha$. Every lower site between the marks, including the ends, has height at most $h$. Indeed no other lower site fits between $x_j$ and $x(W_j)$ since $r_j\le1/2$. The span is at most
$$
             m+r_j-1/2\le m-\sqrt3 h<mJ(h),
$$
by concavity and $m\le5$. This precludes the required $m$ steps. The exception is an immediately adjoining horizontal wall contact.

For a first mark $W_i$ the span is less than $m$ since $r_i>r_j$. Intervening lower sites have heights at most $1-\alpha$ over the slots up to $x_j$, and none fits between $x_j$ and $x(W_j)$ since $Y_j>\alpha$. Each step spans more than $.99$, so there are exactly $m$ steps. All intermediate upper vertices have rungs and none share a lower end by the absence of an intervening double. Ordering forces exactly one rung per intermediate vertex, in matching order. Successive rhombi keep the displacement vector constant, inconsistent with different heights $Y_i,Y_j$.

These gap bounds use disjoint intervals. On either strict string the ordinary marks, less the gaps within their span, contribute at most one.

## 4. The join and the dependence

First suppose there is no horizontal slot with a mark. The bound so far is $p-g\le4$. To attain four both strings must have an extra mark and at least one ordinary mark. In each string the extra lies at its innermost marked site. There cannot be a lower gap between these two sites. They are both wall sites.

Recall that at most two consecutive upper vertices can have heights below $\alpha$. Indeed, at any internal vertex of height $y<\alpha$ at least one incident edge rises outward by at least $R(y)=\alpha\sqrt{1-y^2}-y/2$ by (1), reaching height at least $\alpha$. A sublevel is contiguous by convexity. Thus the two wall sites with extra marks have the following possibilities. All the intervening lower sites have heights at most $1-\alpha$ because the slots between and including the marked ones have endpoints of height at most one. An inward single in a rising slot can occur here only at a strict minimum with no intervening horizontal edge.

* Two wall doubles are on the transitions out of one or two low vertices. In the first case their distance is greater than one by the midpoint projection with $m=1$, and less than $2\alpha$ since both touch the minimum with offsets less than $\alpha$. In the second it is greater than two by the projection with $m=2$ and $\beta<30^\circ$, and less than $1+2\alpha$. Steps projecting more than $.99$ cannot connect the marks in either case.
* Suppose the right extra is an inward single and the left one a wall double. With minimum at $B_c$, the right site is strictly more than $r_c$ to its right, where $r_c=\sqrt{1-Y_c^2}>1/2$. This follows by separation and the single rung condition. It lies less than one unit to the right. If the double touches $B_c$, their distance is strictly between $1$ and $1+\alpha<1.98$. Otherwise the double touches $B_{c-1}$, also low, and lies $r_{c-1}>1/2$ to its left. Their distance is then greater than
$$
   r_c+\cos\theta_{c-1}+r_{c-1}\ \ge\ 2.
$$
Indeed $r_c-1/2\ge\alpha-Y_c\ge Y_{c-1}-Y_c\ge1-\cos\theta_{c-1}$ since $1/2<Y_c<\alpha$. But the distance is less than $2+\alpha<2.97$. Neither case allows an unbroken row.
* Suppose both extras are inward singles. The minimum $B_c$ has a rung to a strictly intervening site by ordering and the single rung condition. At most two lower steps fit, so there would have to be just one intermediate site connected to both marks. Its rung to $B_c$ and the right mark's rung to $B_{c+1}$ form a rhombus, giving the negative height $Y_c-Y_{c+1}$ for the intermediate site.

Thus $p-g\le3$ in this case.

If a horizontal slot carries a mark, it has height at least $\alpha$. Both rising strings then lack extra marks, since an inward single is excluded by the preceding horizontal and no wall double occurs on a strict rise. Equality in (3) requires a horizontal wall double, and each rising string must again contribute one. Apply the gap argument of §3 starting at the horizontal double on each side. To avoid another gap, the nearest ordinary site on each side must be the immediate wall single adjoining the double. The two upper vertices and three wall sites are now all selected. They have ten constraints among themselves, one upper edge, four rungs, two lower edges and three wall constraints. These ten rows on ten coordinates admit common horizontal translation in their kernel, hence have a dependence. They form a proper subset of the incident rows, contrary to §1. This finishes the proof of the theorem.

## 5. Removing the slope condition at height $6/5$

If seven heights are at most $6/5$, strict turning and the theorem give a terminal outward rise of at least $1/2$, say $Y_6-Y_5\ge1/2$. There are no wall vertices. From a wall group, three rising steps on one side would reach at least $3/2$ by [the initial rise estimate](SevenSites.md#1-directions-near-the-two-ends), and one side has at least three steps.

Now $Y_5\le.7$. If $Y_4\ge Y_5$, the five nondecreasing steps to the left give
$$
          Y_0\ge Y_5+5S(Y_5)\ge .7+5S(.7)>6/5,\qquad
          S(y)=\tfrac12(\sqrt{1-y^2/3}-y),
$$
by the same estimate. If $Y_4<Y_5$, the right step from $B_4$ ends below $\alpha$, so the left step rises by at least $R(Y_4)$. Hence $Y_0\ge Y_4+4R(Y_4)\ge.7+4R(.7)>6/5$. Both functions used for these comparisons are decreasing on $[0,.7]$. This excludes seven such vertices.

Finally, a component reaching both $y\le6/5$ and $y\ge L-6/5$ gives the required strip count on a path between them, using at least $\lceil L-12/5\rceil-1$ strictly intermediate sites. Otherwise reflect the component to miss the upper neighborhood and use the six-site bound on an envelope with at least $q$ vertices. As usual one first works in strips whose boundaries avoid all sites, and takes limits of the strip positions. This proves the corollary.
