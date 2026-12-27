# Where a rigid crossing has to leave the wall

[TwoRows](TwoRows.md) rules out a rigid crossing when both passages have depth at most $\sqrt3$ in units of the separation. The first new possibility at slightly larger depth is a third row. In this note we show that the extra sites cannot just sit on the wall. Even an arbitrary choice of gaps between sites of the wall row will not suffice.

**Theorem 1.** There are absolute numbers $L_0<\infty$, $\epsilon_0>0$ with the following property. Let $0<\epsilon\le\epsilon_0$. In a square of side $\ell$ with minimum separation one, consider a strip of abscissas $I$ of length at least $L_0$. Suppose all points in this strip have depth
$$
                d=\min(y,\ell-y)\le\sqrt3+\epsilon .
$$
Then every rigid core has a point in the strip with
$$
                              0<d\le 10\epsilon .                 \tag{1}
$$
The same holds with the axes interchanged. In particular a genuine jump requires such a point in every such strip in **every** optimizer at that spacing, measured after rescaling to unit separation. Disjoint strips give different points.

Only the rigid-core criterion of Paper II is needed to pass to the statement on jumps. It suffices to use the strip hypothesis on the core itself. There is no lower bound in the theorem on how far the point must leave the wall. We do not assume rigidity of all the sites of the optimizer.

## 1. A putative strip without (1)

Write $s=\sqrt3$, $\alpha=s/2$, $\omega=\pi/3$, $E(\theta)=(\cos\theta,\sin\theta)$. Suppose the conclusion fails, with strip lengths tending to infinity and $\epsilon$ tending to zero. Work only with core sites. Use the central face and one of the two wall passages as in [TwoRows §1](TwoRows.md). In coordinates increasing **from the wall towards the face** we obtain arbitrarily long chains
$$
    B_i=(x_i,Y_i),\qquad B_{i+1}-B_i=E(\theta_i),\qquad
                  0<\theta_i<\theta_{i+1},\qquad
                  s<Y_i\le s+\epsilon .                         \tag{2}
$$
Here is the reduction. The large rectangle in the strip between the passages belongs to one face. On a side without a long wall edge of that face its boundary in the middle third is a convex depth graph with strictly turning unit edges. Slopes in the middle quarter tend uniformly to zero. Take the increasing part after reflecting the abscissas if needed, omitting at most one horizontal edge. A long subchain of depth at most $s$ is impossible by the local argument of TwoRows §§1–4, splitting at $\alpha,1$ as there. This leaves (2). All other sites on this side are between the chain and the wall. The opposite passage is too distant to supply contacts.

Take the origin of the abscissas at the center vertex $B_0$. We use the local limit of these strips on the whole line, so $B_i$ tends to $(i,s)$ for each integer $i$. Retain sites, heights, orders, wall incidences, and which pairs are contacts, by subsequences on successively larger bounded intervals. This is possible by separation and the uniform count on bounded intervals. A contact in the argument means an edge present on the chosen subsequence, not an equality created in the limit. In particular we retain the strict signs in (2). Every local contradiction involving a fixed number of sites is applied **before** taking the limit. All counts below on a finite interval permit $O(1)$ end errors bounded independently of its length, by counting the sites in fixed width buffers.

Every other site has depth at most $\alpha+\epsilon$, by comparing to a chain vertex at horizontal distance at most $1/2$. The vertical distance must be at least $\alpha$, and the site is on the wall side by the small slope of the graph. Order these other sites by abscissa. Their horizontal separations are at least $1/2-2\epsilon$ for small $\epsilon$. A site off the wall and without a contact to the chain must have at least three contacts in this list. At least one skips a site. Each skipping contact spans two consecutive intervals, both of width at most $1/2+2\epsilon$. Both vertical differences to the middle point are at least $\alpha-2\epsilon$, so the endpoints are both within $3\epsilon$ of the wall or both at depth at least $\alpha-2\epsilon$. Contacts to $B$ require depth at least $s-1$. By the absence of (1) this gives two lists:

* $C$ consists of sites on the wall.
* $A$ consists of sites at depth at least $s-1$ and at most $\alpha+\epsilon$. A site of $A$ with no contact to $B$ has limiting depth $\alpha$.

In $A$ the horizontal separations exceed $.98$. Contacts within it are between consecutive sites. The same holds within $C$. There are no $BC$ contacts. A site of $A$ has at most two contacts to each of the other two lists. Every $B$ must have a contact to $A$ by single-site blocking.

## 2. The upper contacts

Call an $A$ site active if it touches $B$. The possible limiting positions in $A$ are
$$
 \begin{array}{ll}
     (i+1/2,\alpha) & \text{in slot }i,\\
     (i+r,s-\sqrt{1-r^2}),\quad -1/2<r<1/2
                                     &\text{over vertex }i .
 \end{array}                                                     \tag{3}
$$
Indeed a limiting point of depth $\alpha$ must be at a half-integer by separation from the chain. All other points have a contact and must be over its vertex. There is at most one point over each vertex and it excludes the slots on either side, since the two corners of the available contact arc are the only pair at distance one. In particular the number $m$ of $A$ sites on an interval with $N$ chain vertices is at most $N+O(1)$, by assigning slot $i$ or the point over $i$ to vertex $i$. An $A$ contact is either between consecutive slots or between points over consecutive vertices. In fact a point over $i$ has horizontal distance greater than one from any remaining slot, and the same strict inequality holds for points over nonconsecutive vertices.

An inactive $A$ site has to touch both adjacent $A$ sites. Otherwise all rays to its neighbors are in a semicircle, since $AC$ rays point sharply down and $AA$ rays are nearly horizontal. These two neighbors are active, the left one touching $B_i$ and the right one $B_{i+1}$ if the inactive site is in slot $i$. This follows from (3) and the need for both chain vertices to have supports. In particular inactives cannot be consecutive.

Consider a run of $A$ sites joined successively by contacts, all active. For the sites over vertices every $AA$ contact is parallel to the corresponding $B$ contact by the unit rhombus, so the depths strictly increase. On a slot run let $L,R$ denote contacts to $B_i,B_{i+1}$ respectively, and use $D$ when both are present. Such a $D$ is at the exact lower equilateral apex
$$
                        D_i=B_i+E(\theta_i-\omega).
$$
Its depth is strictly greater than $\alpha$. An $L$ contact has $A_i=B_i+E(\lambda_i-\omega)$ with $\lambda_i\le\theta_i$, and an $R$ contact has $A_i=B_{i+1}-E(\omega+\nu_i)$ with $\nu_i\ge\theta_i$. The angle inequalities follow by separation from the other end of the edge. These offsets tend to zero.

Adjacent contacting sites cannot have a left contact at the first and a right contact at the second. Indeed
$$
          |D_{i+1}-D_i|=\cos b+2\alpha\sin b>1,\qquad
                     b=(\theta_{i+1}-\theta_i)/2 .
$$
Decreasing $\lambda_i$ or increasing $\nu_{i+1}$ from the equilateral choices only increases the distance. The segment is nearly horizontal and the respective endpoint velocities outwards have horizontal components tending to $\alpha$. Thus along the run there are first $R$ sites, then possibly a single $D$, then $L$ sites, allowing empty parts. Between sites with a common letter (count $D$ as both) there is again a rhombus. At a change from $R$ to $L$ the two sites and $B_{i+1}$ form an equilateral triangle. Its base angle to the horizontal lies between $\theta_i$ and $\theta_{i+1}$ by the two angle inequalities. In particular:

1. Every active run has strictly increasing depth, including at a change of letter.
2. An active run starting with an $L$-only site has no $D$.
3. On a constant-letter part the sites are a translate of the corresponding $B$ vertices.

## 3. Counting wall supports

For an $A$ site $a$ let $r_B(a),r_C(a)$ count its contacts to the respective lists. If $r_C=2$ the wall neighbors are consecutive in $C$, and the depth of $a$ is at most $\alpha$. A pair of wall sites can support at most one such common neighbor. Call this a *gap* if their distance exceeds one. Define
$$
       Z(a)=r_B(a)+r_C(a)-2-
                   \mathbf1_{\{r_C(a)=2\text{ over a gap}\}} .
$$
Thus the only positive values are $+1$, either at a $D$ with a wall support or at an active equilateral apex of two touching wall sites. Call the latter an $E$ site, also using $E$ for such an apex when inactive, with the letter distinguished from the vector function by its argument. There is no site with four supports.

Here are the local facts needed to bound the sum of $Z$. If a site with $r_C=2$ has depth $\sin(\omega-u)$, $u\ge0$, its wall supports are at offsets $\pm\cos(\omega-u)$ horizontally. A contacting $A$ neighbor on the right has angle $\psi\ge u$ on the edge to it, by its separation from the right wall support. On the left the incoming angle is at most $-u$. These angle tests follow directly from the minimum angle $\omega$ between contact rays. When $\psi\ge u$ the right neighbor has depth at least $\sin(\omega+u)$ and is horizontally at most $1/2$ to the right of the right wall support. In these claims if such an $AA$ contact occurs then $u$ and $\psi$ tend to zero. For a slot this follows from (3), and over a vertex the angle of the rhombus edge tends to zero, forcing $u\to0$ and excluding the nonslot case. Thus the right neighbor, if higher than $\alpha$, can have a wall contact only to the shared support, requiring $\psi=u$. The reversed assertions hold on the left.

Consequently on an active run an $E$ can occur only first. If it has a successor, that successor has no wall contact since $\psi>0=u$. Thus even if that successor is a $D$, it contributes zero.

In all cases the sum of $Z$ on an active run is at most one. Indeed a first $E$ and a later $D$ are the only possible two positive terms. The successor of the $E$ if distinct from that $D$ then has a single $B$ contact and no wall contact, giving $-1$.

For an inactive $E$ consider the run just to its right. Its first site has an $L$ contact by §2. If the outgoing angle from $E$ is positive this first site has no wall contact. If it is zero the site has depth $\alpha$, and its horizontal step from $E$ is exactly one. It cannot have the $L$ contact: translating back by one from this site to $E$ and by $E(\theta_i)$ from $B_{i+1}$ to $B_i$ strictly shortens the distance. Indeed the horizontal component of the vector from the new site to its chain neighbor is negative near $-1/2$ and increases by $1-\cos\theta_i$, and the positive vertical component decreases by $\sin\theta_i$. Thus the run following an inactive $E$ has sum at most zero, since its first site either is $D$ without a wall contact or is $L$-only without one. All later sites in the run are above $\alpha$.

Every other inactive costs at least one in negative $Z$. Therefore on every component of the $AA$ contacts
$$
                                \sum Z\le1 .                     \tag{4}
$$
To see this, count the first active run at most once. Each further run either has sum at most zero after an inactive $E$ or is paid for by the preceding negative term. The same bound applies on truncated components up to bounded end errors.

## 4. What the rank forces

Write $c$ for the number of $C$ sites on a finite interval, $e_A,e_C$ for the internal contact counts in their respective rows, and $g$ for the number of gaps with a common $A$ neighbor. Freeze the other sites of the core. The rank needed on our $N+m+c$ vertices is twice this number, since a kernel vector extended by zero is a velocity of the core. The $B$ chain contributes $N+O(1)$ constraints, and the wall $c$. The other counts give
$$
  2(N+m+c)\le N+c+e_A+e_C+2m+\sum Z+g+O(1).
$$
Thus
$$
       (N-m)+(m-e_A-\sum Z)+(c-e_C-g)\le O(1).                  \tag{5}
$$
Each term is bounded below independently of the interval. Use (3), then (4) since $m-e_A$ counts components, and finally the number $c-1-e_C$ of gaps for $c\ge1$. In particular each term is bounded above as well. This is why we kept a horizontal degree of freedom at every wall site.

The second term bounds the number of $A$ components with strict deficit in (4). For precision, partition an $AA$ component into active runs separated by individual inactive sites. Each complete run has sum at most one. The first run has a unit of deficit if its sum is at most zero. A further run that follows an inactive other than $E$ has a unit of deficit if its sum is at most zero, by including its preceding term. After an inactive $E$ the reference sum for the run is already zero. All these deficits add, and there is a bounded end allowance on truncated runs. This is valid also if a component has no finite endpoint in one direction.

The third term in (5) shows that there are only boundedly many gaps without a common neighbor, on the entire limiting line. The wall sites must extend to infinity in both directions. Otherwise on arbitrarily long intervals we would have no wall contacts at all. There $r_B\le2$ gives $Z\le0$, with equality possible only at $D$ sites. Two consecutive $D$ sites do not touch by §2, so (4) has a total deficit growing with $m$, contrary to (5).

## 5. Eliminating repeated gaps

Take a tail of the line on which every gap has a common neighbor. We show that only boundedly many gaps can remain on it.

If a site above a gap is inactive, it costs one in negative $Z$. In fact its following active run has sum at most zero. To see this let its depth be $\sin(\omega-u)$ with $u>0$. The neighboring $A$ sites both have depth at least $\sin(\omega+u)>\alpha$ by §3. The one on the right has an $L$ contact. For a positive term in that run it would itself have to be a $D$ with a wall contact. This forces its depth to be exactly $\sin(\omega+u)$. The left neighbor has an $R$ contact to $B_i$, with upward inclination $\omega+\nu$ for some $\nu>0$. Therefore
$$
       Y_i\ge\sin(\omega+u)+\sin(\omega+\nu)
               >\sin(\omega+u)+\sin(\omega-\theta_{i+1})
               =Y_{i+1},
$$
a contradiction. This gives the unit deficit just described.

If the site above a gap is active, it must start its active run because any incoming $AA$ angle is at most $-u<0$. Its own $Z$ is zero. We claim the run again has sum at most zero. Suppose instead that it is positive. The first successor has depth strictly greater than $\alpha$ by §3, hence a later positive term can only come from a $D$ with wall support. The first site must be $R$-only in a slot, since an over-vertex run has no $D$ and an $L$-only start excludes a later $D$. Denote that first slot by $i$. The successor must have a wall contact, even if it is not the $D$, since otherwise a negative term would cancel the only possible positive one. Thus the outgoing angle from the first site is $u$.

If the successor is the $D$, the rhombus gives $u=\theta_{i+1}$, and the right contact of the first site is parallel to the right contact of that $D$. Hence
$$
        Y_{i+1}=\sin(\omega-u)+\sin(\omega+u)=2\alpha\cos u<s,
$$
contrary to (2). Otherwise there is a second successor. Put the abscissa of the shared wall support at zero. The first successor has abscissa $\cos(\omega+u)$ and depth $\sin(\omega+u)$. The second successor therefore has abscissa tending to $3/2$ **from below**, and still greater depth. It cannot touch a wall site at abscissa one or two. For two this follows from the horizontal distance greater than $1/2$. For one, the positive horizontal distance is
$$
               \cos(\omega+u)+\cos\psi-1,
$$
where $\psi>0$ is the next edge angle. Its distance to $(1,0)$ is strictly greater than one. Indeed starting at $(\cos(\omega+u),\sin(\omega+u))$ the relative change is $(\cos\psi-1,\sin\psi)$, whose dot product with the starting vector is positive for small positive $\psi$.

The next wall site after zero must be at one. If it were across a gap, its common neighbor with zero would have to be the first successor, since that site touches zero on the right and no second site in $A$ can do so there. This is impossible at its depth. The site after one is at least at two. Thus the second successor has no wall support. If it is the $D$, there is no positive term. Otherwise its negative term cancels the eventual positive term. This proves the claim.

This active run cannot have been counted already as a run following an inactive $E$: the first neighbor after such a site has depth at least $\alpha$. It also cannot follow an inactive site over a gap, by the same reasoning. Distinct active sites over gaps start distinct runs. We have thus found a separate unit of deficit for every gap on the tail, up to end effects. By (5) this leaves a further tail with no gaps.

## 6. A straight wall row

On this tail the wall sites form a straight chain of unit steps. Positive $Z$ requires either a slot apex $D_i$ touching the wall row, or the apex of a wall edge touching $B$. There are boundedly many of each.

For the first assertion write $D_i=(u_i,v_i)$ and $g_0(v)=\sqrt{1-v^2}$. The two possible wall abscissas are $u_i\pm g_0(v_i)$. For each fixed finite range of indices their differences from $i$ tend to constants of the corresponding sign. Moreover
$$
     D_{i+1}-D_i=(\cos b+2\alpha\sin b)E(a),
     \qquad a=(\theta_i+\theta_{i+1})/2,\quad
                       b=(\theta_{i+1}-\theta_i)/2 .
$$
Here $0<b<a$ and $-g_0'\ge s$ above $\alpha$. Hence $u_i-g_0(v_i)-i$ strictly increases and $u_i+g_0(v_i)-i$ strictly decreases. Indeed the lower bound for the first step before subtracting one is $(\cos b+2\alpha\sin b)(\cos a+s\sin a)>1$. The upper bound for the other is less than one since $\cos b+2\alpha\sin b\le1+s\sin b$ and $b<a$. Thus neither sign can match twice: the two fixed indices would need the same offset modulo one, and their difference of offsets tends to zero but is nonzero.

For the other assertion, the wall apices have abscissas in a single translate of $\mathbb Z$ and depth $\alpha$. Contact to $B_i$ requires one of $x_i\pm g_0(Y_i-\alpha)$. Again the two offsets after subtracting $i$ are strictly monotone in opposite senses by (2), using $\cos\theta_i+s\sin\theta_i>1$ for the increasing sign. This leaves at most two more matches.

After the last positive term, (5) implies boundedly many $AA$ components and boundedly many negative terms on the entire tail. It also implies $m=N+O(1)$ there. Thus we have an unbounded $AA$ chain with $Z=0$ throughout. Inactive sites would be equilateral apices of the straight wall row. But all sites must now have at least one wall contact. In particular the right neighbor of an inactive apex must have outgoing edge angle from the apex zero, which was excluded in §3. Hence the chain is active, with single contacts to each other row. Eventually the letters are constant, or all sites are over vertices. In either case the chain is a translate of the $B$ chain by §2. Its depths tend locally to $\alpha$ in the subsequence, since the wall chain enforces depth at least $\alpha$ and the upper bound tends to $\alpha$. Applying the same two strict monotonicities to its possible wall abscissas leaves at most two contacts, a final contradiction. This proves Theorem 1. $\square$
