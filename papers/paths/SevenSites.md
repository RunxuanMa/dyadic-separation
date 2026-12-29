# Seven shallow vertices on the upper boundary of a passage

**Theorem.** Work at unit separation in a square $[0,L]^2$, $L>2$. Take a rigid core, an open vertical strip avoiding the two vertical walls, and a component of the induced contact graph missing the top wall. The upper envelope of the left-to-right contact paths through this component has at most **seven** vertices of height at most $6/5$ over the strip.

In particular a full-height strip of integer width $q<L$ contains at least $q-7$ core sites of depth $\min(y,L-y)>6/5$. Indeed, if a component encounters both $y\le6/5$ and $y\ge L-6/5$, a path between them has at least $\lceil L-12/5\rceil-1$ intermediate sites of the required depth (the claim is trivial for $q\le7$). Otherwise use reflection and the theorem. There are at least $q$ vertices on the envelope. Closed strips follow by a limit. These arguments and the theorem apply with axes exchanged.

The proof refines [ShortPassages](ShortPassages.md). A key point is that in a short block one can exclude a whole string of lower contacts between two special lower sites even when their slots are several places apart. All decimal constants are rational. [The arithmetic check](../../scripts/peak_paths/seven_sites.py) uses only integer operations and rational comparisons.

## 1. Directions near the two ends

Use $\alpha=\sqrt3/2$, $H=6/5$, $E(\theta)=(\cos\theta,\sin\theta)$ and angles in degrees. The [envelope argument](../square/J120-support-zh.md) gives strictly increasing directions in $(-90^\circ,90^\circ)$. At a vertex off the bottom wall there is a contact other than the two chain edges. Every such contact (a rung) has direction
$$
              \theta_- -120^\circ\le\phi\le\theta_+-60^\circ          \tag{1}
$$
for the incoming and outgoing directions $\theta_-,\theta_+$. In particular if the height is $y<\alpha$, at least one neighboring edge rises by at least
$$
               R(y)=\alpha\sqrt{1-y^2}-y/2
$$
away from this vertex. Along that edge the new height is at least $\alpha$. This follows from the larger of $-\theta_-,\theta_+$ as in §2 of the envelope argument. Write $R(y)=0$ for $y\ge\alpha$.

Suppose eight consecutive vertices $B_i=(x_i,Y_i)$, $0\le i\le7$, have height at most $H$. The height sublevel is an interval by convexity. From any vertex of height $y$, take $m\ge3$ consecutive nondecreasing steps outwards along the block with first rise $u$ and no wall vertex after the start. Every subsequent rise is at least $\max(u,R(y+u))$, by (1) and strict turning. For $0\le y\le\alpha$ the total rise is at least $mS(y)$ where
$$
                    S(y)=\tfrac12(\sqrt{1-y^2/3}-y).
$$
Indeed $S(y)=R(y+S(y))$ and for $u<S(y)$ one has $R(y+u)\ge S(y)+(S(y)-u)/2$. This proves the bound also when the first step is horizontal off the wall.

There are at most two wall vertices, necessarily adjacent if both present. From the outside of this group three rising steps already give height at least $3S(0)=3/2$, so the eight sites cannot include wall vertices. A minimum in the block has at least four steps on one side. Hence every $Y_i>.65$ by $.65+4S(.65)>H$ and monotonicity of $y+mS(y)$ for $m\ge3$.

At the right end $Y_6>.751$. Otherwise, if $Y_5\ge Y_6$, the six leftward steps give $Y_0\ge Y_6+6S(Y_6)>H$. If $Y_5<Y_6$, the step from $B_5$ to $B_6$ ends below $\alpha$, so the left step from $B_5$ rises by at least $R(Y_5)$. Then $Y_0\ge Y_5+5R(Y_5)>H$. Also $Y_7>.751$, since if $Y_7<Y_6$ we have seven nondecreasing steps to the left. Apply the same argument at the other end. For $B_{i+1}-B_i=E(\theta_i)$ we conclude
$$
     |\sin\theta_i|<.449,\quad \cos\theta_i>.893,\quad
     .0579<\cos(60^\circ\pm\theta_i)<.837.                          \tag{2}
$$
For the sine bound it suffices to consider the two end edges by strict turning. In particular each $|\theta_i|<30^\circ$.

## 2. A cut using all six internal vertices

Every other site of the component with abscissa in $[x_0,x_7]$ is below the chain. Its height is at most the larger of the two heights over its slot $[x_i,x_{i+1}]$ minus $\alpha$. Indeed it lies within horizontal distance $1/2$ of an endpoint, and (2) excludes being above that endpoint by $\alpha$ or more. Call these sites lower sites. They have heights less than $.334$ and horizontal spacings greater than $.942$.

Select $B_1,\ldots,B_6$ and the $a$ lower sites between the extreme ends of their rungs, including these ends. All those ends are in $(x_0,x_7)$ by (1) and (2). We detail the cut since a contact just beyond the strip could affect the rank count.

* Every selected lower site lies more than $.0579$ to the left of $x_7$. For a rung from $B_6$ the margin is at least $\cos\theta_6-\cos(60^\circ-\theta_6)=\cos(60^\circ+\theta_6)$. Earlier rungs have a larger available margin. Any contact neighbor strictly to the right of $x_7$ has horizontal distance from $B_7$ less than $1-.0579$, hence vertical distance greater than $.335$. If $Y_7\ge1$, this neighbor must lie below $B_7$, since it has height less than $1.334$. It then has height below $\alpha$. If $Y_7<1$, we have $\sin\theta_6<.249$, so the margin is greater than $.268$. The vertical distance from $B_7$ then exceeds $.68$. Since $Y_7>.751$, the same conclusion follows. The left end is symmetric.
* All neighbors over $[x_0,x_7]$ are in the component. Any selected lower site with a rung to $B_0$ lies within horizontal distance $.837$ of $x_0$ by (1). It must be the first selected lower site, hence already has a rung to a selected vertex. Similarly at $B_7$. By the [projection lemma](../square/J120-support-zh.md), whose proof uses (1) and strict turning, no lower site touches two chain vertices with indices differing by at least two. A lower site with two rungs is exactly
$$
                  D_i=B_i+E(\theta_i-60^\circ),\qquad 0\le i\le6.
$$
* All edges from selected lower sites other than these rungs meet sites of height less than $\alpha$. Such sites have horizontal spacings greater than $1/2$, so only consecutive ones can touch. A site in the selected lower interval of height below $\alpha$ belonging to another component cannot be a contact neighbor of a selected site. Writing $g$ for the number of missing contacts between consecutive selected lower sites, there are at most $a+1-g$ lower edges, including both ends.

Count one mark for each selected $D_i$ and one mark for each selected wall site with a rung. A wall double thus contributes two marks. Write $p$ for their total. Rungs and wall constraints give at most $a+p$ rows. The selected chain vertices have seven incident chain edges. Therefore the number of constraints touching the selected sites is at most
$$
                  7+(a+1-g)+(a+p)=2a+8+p-g.
$$
Fixing all other velocities, the rank test in [ShortPassages §1](ShortPassages.md) requires at least $2(a+6)+1$ rows. Thus
$$
                              p-g\ge5.                              \tag{3}
$$

## 3. Assigning the marks

Assign a double to its own slot $i$, and a wall site with a single rung to the slot containing it. Such a single rung is to a selected chain site. By (1) and (2) it reaches only an adjacent slot. A wall site directly below its vertex may be assigned to either adjacent nonhorizontal slot, choosing an outward slot on a monotone arm. More explicitly, choose a rising slot leaving the vertex in one of the two outward orientations. Such a slot exists by strict turning. Two wall singles cannot occupy the same slot since their separation is at least one and the horizontal equality is excluded by this convention. No other mark can share a slot with a double except its own wall mark, since the double lies within horizontal distance $.837$ of both ends, smaller than the lower spacing.

Consider the string of positive directions in left-to-right order. The string of negative directions has the same treatment after reflection. For $\theta_i>0$, a wall single assigned to this slot is called outward if it touches $B_i$, so that it is
$$
          W_i=(x_i+r_i,0),\qquad r_i=\sqrt{1-Y_i^2},\quad 0\le r_i<.76.
$$
The last inequality follows from $Y_i>.65$. The remaining possibility is an inward single touching $B_{i+1}$.

**Only the first slot of the string can have an inward single**, and even there it is excluded if the preceding direction is zero. To see this, suppose $\theta_{i-1}\ge0$ and take the inward single $W=(x_{i+1}-r_{i+1},0)$. In particular $Y_{i+1}\le1$. A rung at $B_i$ has lower end $U$ in $[x_i-1/2,x_{i+1})$ by (1) and (2). Its height is at most $1-\alpha$. If $Y_i<\alpha$, then $x(U)>x_i+1/2$ by separation from $B_i$. Also $x(W)>x_i+1/2$ for the same reason, forcing $U=W$, contrary to a single rung.

If $Y_i\ge\alpha$, then $\cos\theta_i>.99$. The position of $W$ is between $x_i+.49$ and $x_i+1$. A left contact neighbor $V$ is required at this wall site by the single-site velocity test. It lies strictly over $(x_{i-1},x_{i+1})$ and cannot be $B_i$, so it too has height at most $1-\alpha$. Both $V$ and $U$ are horizontally more than $.99$ from $W$, hence both on the left. Indeed $U$ cannot lie that far to the right. Both are in $[x_i-.51,x_i+.01]$, forcing $U=V$. The four distinct vertices $B_i,B_{i+1},W,U$ form a unit rhombus. This gives $y(U)=-\sin\theta_i<0$, impossible.

A wall double in the positive string requires $Y_i=\sin(60^\circ-\theta_i)<\alpha$. All earlier slots of the string have both heights below $\alpha$, so have no lower sites by the nearest-endpoint argument of §2. Also $Y_{i+1}=\sin(60^\circ+\theta_i)>\alpha$, excluding all later wall doubles. Thus among inward singles and extra wall marks on doubles the entire string contributes **at most one**. This argument includes a wall double at the first rising slot.

## 4. A gap between each pair of ordinary marks on an arm

The ordinary marks in the positive string are the doubles (one mark each) and outward wall singles. Take two at indices $i<j$ and put $m=j-i\le6$. We prove that the lower row between them cannot consist entirely of consecutive contacts. A string of $s$ such contacts would project more than $.942s$ horizontally and span distance at most $s$.

**Second mark $D_j$.** Put $\gamma=(\theta_i+\theta_j)/2$ and $b=(\theta_j-\theta_i)/2$. Projecting the edge midpoints and their downward normal offsets onto $E(\gamma)$ gives
$$
             (D_j-D_i)\cdot E(\gamma)\ge m\cos b+\sqrt3\sin b>m .
$$
Here $0<b<15^\circ$ and $m\tan(b/2)<\sqrt3$. The formula for $D_i$ may be used even when the first mark is $W_i$. In that case $D_i-W_i$ has nonnegative coordinates by (1) applied to the rightward or vertical wall rung. Hence $s\ge m+1$ in both cases.

If the first mark is $D_i$, the horizontal span is at most $m+.837-.5<.942(m+1)$. For $W_i$ we have $i\ge1$ and $m\le5$. If $Y_i\le.96$, then $r_i\ge.28$ and $m+.837-.28<.942(m+1)$. Otherwise $\sin\theta_j<.24$. For $\sin\theta_j\le.15$ the span is at most $m+.63<.942(m+1)$. For $.15<\sin\theta_j<.24$, the span is at most $m+.71$. But $Y_j<1.05$, and
$$
 y(D_j)\le H-\sin\theta_j-\sin(60^\circ-\theta_j)<.27.
$$
This uses monotonicity of the sum up to $30^\circ$. No intermediate lower site fits between $x_j$ and $x(D_j)$, and all the other sites over $[x_i,x_j]$ in the lower string have height at most $Y_j-\alpha$. Hence all the lower steps project more than $.962$, and $m+.71<.962(m+1)$. This rules out every case with second mark $D_j$.

**First mark $D_i$, second mark $W_j$.** The horizontal distance from $B_i$ to $B_j$ is greater than $m-.064$, since their total rise is at most $.35$ and $1-\sqrt{1-z^2}$ is convex with value zero at zero. Hence the marked span exceeds $m-.064-.837>m-1$, requiring $s\ge m$. The double gives $Y_j\ge Y_{i+1}\ge\sin(60^\circ+\theta_i)>\alpha$. Put $h=Y_j-\alpha\in(0,.134)$. All the intervening lower sites and both marks have heights at most $h$, since none fits in $(x_j,x(W_j))$. But concavity gives $r_j\le.5-\sqrt3 h$. Thus
$$
             x(W_j)-x(D_i)\le m-\sqrt3 h<m\sqrt{1-h^2},
$$
which is too little room for $m$ steps.

**Two outward wall singles.** Now $m-1<x(W_j)-x(W_i)<m$, by the same horizontal estimate and $r_j<r_i<.76$. Therefore $s=m$. Each $B_k$ with $i<k<j$ has a rung to a site strictly between the marks. In fact this site has abscissa at least $x_k-1/2>x_i+.393$ and less than $x_{k+1}\le x_j$. It cannot lie left of $W_i$ by the lower spacing, or equal either single. The $m-1$ rungs chosen in this way must have distinct lower ends. A shared one would be $D_k$ between the wall sites, already excluded by the first case. The $m-1$ lower ends occur in order, since a reversal on adjacent indices would span at most $.837+.5-.893<.942$ in the reversed direction, and a larger reversal is impossible by (2). Thus the two rows are paired in order by unit rungs. Each successive quadrilateral is a rhombus, so all these rungs are translates, contradicting $Y_i<Y_j$.

## 5. Conclusion

For a string with $k>0$ ordinary marks there are at least $k-1$ missing lower contacts, using the disjoint intervals between successive ordinary marks. Thus ordinary marks less these gaps contribute at most one per string. By §3 the extra contribution per string is also at most one. If there is no horizontal slot we obtain $p-g\le4$. If there is a horizontal slot, take at most two marks there. The other two strings each have no inward single by the preceding horizontal edge in outward coordinates. If the horizontal height is at least $\alpha$, they have no wall double either. If it is less than $\alpha$, the horizontal slot is empty and the original per-string bound suffices. In every case $p-g\le4$, contrary to (3). This proves the theorem.
