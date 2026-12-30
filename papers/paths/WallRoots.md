# Wall contacts and the two possibilities at a corner

Let $n\ge120$. In $[0,L]^2$ take a set $X$ of $n$ sites at mutual distances at least one. Maximize the sum $S$ of the unordered pair distances. Thus $L=1/t$ in the unit-square problem, and $S/L$ is the unit-square score. Use
$$
   F(p)=\sum_{q\ne p}\frac{p-q}{|p-q|},
   \qquad E=\frac{S}{Ln^2},\qquad s=\sqrt{n/120}.
$$
The square is large enough that opposite wall strips of width one are disjoint, for instance by the disk area bound.

**Theorem 1 (computer-assisted).** At every global maximum and at every feasible spacing, if $p$ has depth at most one from a wall with outward unit normal $\nu$, then
$$
                       \nu\cdot F(p)> n/1000 .                         \tag{1}
$$
If $L\le15s$, the stronger bound $n/400$ holds at depths up to $s$ for every feasible set.

**Theorem 2.** The following conclusions hold at every global maximum.

* Every site at positive depth at most one from a wall has a unit contact at strictly smaller depth. Iteration gives a contact path to the wall.
* In the closed strip of width $\sqrt3/2$ along any wall, order the sites by projection onto the wall. Between consecutive wall sites the depths first strictly increase and then strictly decrease, with an optional pair of equal maxima. At most one step between these wall sites can have length greater than one.
* In the open unit quarter disk at each corner, the set of sites is exactly one of
  $$
        \{(0,0)\},\qquad \{(a,0),(0,b)\},\quad a,b>0,\quad a^2+b^2=1
  $$
  in coordinates from that corner. In the second case at least one of the two sites also has another unit contact. If $a,b\ge1/2$, one of them must have a contact projecting strictly farther along its wall away from the corner.

In particular these conditions hold for 120, 1512 and all subsequent populations of the parameter-two sequence, with no assumption on holes, lattice matching, or regularity of the optimum curve. They can be imposed at every parameter used to approach a strict right trace. They leave the jump question open.

Here are two ingredients in the proof. We use [Oler's planar packing inequality](https://doi.org/10.4153/CMB-1961-018-7) in the form
$$
      N\le 1+a+b+2ab/\sqrt3                                      \tag{2}
$$
for a rectangle of sides $a,b$. For sparse sets a separate score comparison is needed to imply (1). The comparison at a corner uses two possible replacements and does not require reflection symmetry of an optimizer.

## 1. The denser range

Take the left wall and write $p=(x,y)$ with $x\le s$. We can suppose $y\le L/2$. Put $j=\min(4,\lfloor y/s\rfloor)$.

For the positive terms in $-F_x$, sort **all** sites in increasing order of first coordinate $\xi$. By (2), the number with $\xi\le us$ is at most $s^2(16+55u/3)$ since $s\ge1$ and $1+30/\sqrt3<55/3$. At rank $k=1,\ldots,n$, the positive part of $(\xi-x)/s$ is at least $v(k/s^2)$ where
$$
                   v(u)=\big[3(u-16)/55-1\big]_+ .
$$
The vertical difference divided by $s$ is at most $15-j$. The function $z/\sqrt{z^2+(15-j)^2}$ is increasing for $z\ge0$. At $z=v(u)$ for $0\le u\le120$, its denominator is at most $16-j$. Hence a lower bound for the sum of the positive terms, divided by $s^2$, is the integral
$$
        P_j=\int_0^{120}\frac{v(u)}{16-j}\,du
            =\frac{3(120-16-55/3)^2}{110(16-j)} .
$$
Indeed the right-endpoint sum dominates the integral, and the site's own rank contributes zero.

For the adverse terms take the other sites with $\xi<x$, now sorting by vertical distance from $p$. For a vertical distance at most $ds$ the rectangle of width $s$ can include $p$. Its height is at most $s\min(2d,d+j+1)$ when $j<4$, and at most $2ds$ always. Subtract $p$ in (2). After division by $s^2$ the bound becomes $1+(13/6)\min(2d,d+j+1)$, omitting the second argument for $j=4$. Over the entire height, the corresponding bound is $1+15\cdot13/6<34$.

Thus at rank $k$ among these other sites, with $u=k/s^2$, the magnitude of the term is at most
$$
      H_j(u)=\frac{1}{\max\{1,\ 3(u-1)/13,\ 6(u-1)/13-j-1\}},
$$
again omitting the last entry for $j=4$. This uses $x-\xi\le s$ and the bound 1 on each directional cosine. As $H_j$ is decreasing in the weak sense, the sum divided by $s^2$ is at most $\int_0^{34}H_j(u)\,du\le\sum_{i=0}^{33} H_j(i)$. For $j=0,\ldots,4$ the following bounds are rounded outwards.

| $j$ | lower bound on $P_j$ | upper bound on the adverse part |
|---:|---:|---:|
|0|12.509|11.542|
|1|13.343|12.886|
|2|14.296|13.595|
|3|15.396|14.027|
|4|16.679|14.560|

The difference is greater than $.3$, so $-F_x>.3s^2=n/400$.

## 2. A force test by the first-coordinate mean

For any feasible set, write $u=\sum_q \xi_q/(nL)$. There is a score bound
$$
                  E\le U(u)=\frac14+\frac{u(1-u)}{\sqrt2}.       \tag{3}
$$
To see this, split each normalized site between the four corners preserving its barycenter. By convexity, each pair has expected distance at least its original distance after independent splitting. Include the nonnegative terms for two separate draws from the same site. This gives the energy of total mass one on the corners, with left and right masses $1-u,u$. For these fixed masses the energy is largest when the two masses on each side agree. Indeed, if the upper masses depart from half the side masses by $a,b$, and the lower ones by $-a,-b$, the change from the balanced value is $-a^2-b^2+2(1-\sqrt2)ab\le0$. The balanced value is (3).

Now take $x\le1,\ 0\le y\le L/2$. Let $B$ be the magnitude of the adverse part of $-F_x$. If $-F_x\le n/1000$, the positive part is at most $B+n/1000$. The distance from $p$ to any site is at most $L D(y/L)$ with $D(z)=\sqrt{1+(1-z)^2}$. Summing the positive horizontal displacements and dropping negative ones gives
$$
           u\le 1/L+D(y/L) B/n+\sqrt2/1000.                     \tag{4}
$$
Below we obtain an upper bound $v<.49$ on the first two terms together. Then (3) and (4) give $E\le U(v)+.001$, since the derivative of $U$ is at most $1/\sqrt2$ on $[0,1]$.

### 2.1. Counting nearby adverse sites

With $q=(\xi,\eta)$, the adverse part has the exact integral
$$
           B=\int_0^x\sum_{q\ne p,\ \xi\le w}\frac{1}{|p-q|}\,dw .
$$
Extend the upper endpoint to 1 and bound the integral by the right-endpoint sum on 64 equal subintervals. At $w=i/64$, sort the other sites with $\xi\le w$ by $|\eta-y|$. The vertical span of the first $k$ is at least
$$
   d_k(w)=\max\left\{(k-1)\sqrt{1-w^2},\
                      \frac{k-1-w}{1+1.155w}\right\}.            \tag{5}
$$
The first term follows from pairwise separation. The second follows from (2) and $1.155>2/\sqrt3$, with a negative bound harmless. If $d_k>L$ there is no such rank. Otherwise the distance at rank $k$ is at least $\max(1,d_k/2,d_k-y)$, as an interval centered at $y$ must contain that vertical span and the sites lie above zero.

### 2.2. A comparison set for many populations

If there are $N\ge n$ sites separated by at least one in a square of side $l\le L$, scale up to $L$ and choose $n$ sites uniformly without replacement. The mean pair distance in the normalized square has unchanged expectation. Thus the global maximum of $E$ is at least
$$
      \frac{n-1}{2n}\ \times\ \text{mean normalized distance over distinct pairs of the test set}.   \tag{6}
$$

We record an analytic version for later use. Put $m=\lceil\sqrt n/2\rceil$ and take four reflected $m$ by $m$ unit grids in the corners, with $L\ge2m-1$. Write $A=(2+\sqrt2)/8,\ C=\sqrt2/24$. Then
$$
  E_{\max}\ge (1-1/n)
       \left[A-\frac{m-1}{L}\left(A-C\frac{m+1}{m}\right)\right].    \tag{7}
$$
Between distinct grids take the distances of the grid centroids as lower bounds on mean distance. The horizontal and vertical separations of neighboring centroids in their respective directions equal $L-m+1$. Within one grid use $(|\Delta x|+|\Delta y|)/\sqrt2$ and the mean absolute coordinate difference $(m^2-1)/(3m)$ for independent draws. These give the expression in brackets for one half of the normalized mean over independent draws from all four grids. Conditioning on distinct draws only increases it, proving (7).

## 3. The sparse range $L\ge L_0(n)=\sqrt{15n/8}$

Here are the finite checks for $120\le n<800$. Use 15 consecutive closed integer blocks $[a,b]$ starting at 120, with right endpoints
$$
 120,124,128,136,144,160,192,240,252,272,304,368,480,656,799 .
$$
For $b\le240$ split $L/L_0(n)$ at $1.03,1.13,1.50$. For the other blocks take the whole range $[1,\infty)$. This gives 39 population and side-length ranges. For a range with ratio bounds $c,d$, use
$$
   l=\lfloor10^6 cL_0(a)\rfloor/10^6,\qquad
   H=(1+\lfloor10^6 dL_0(b)\rfloor)/10^6
$$
for the lower and upper side lengths, with $H=\infty$ allowed.

**Upper bounds from (4).** Use (5) through rank $b-1$. For finite $H$ omit ranks with $d_k>H$. Split $y/L$ into intervals $[j/40,(j+1)/40]$, $0\le j<20$. For each interval use $y\le H(j+1)/40$ in the distance bound and $D(y/L)\le D(j/40)$ to multiply the resulting bound on $B$. Maximize over the 20 intervals. For infinite $H$ keep only $\max(1,d_k/2)$ as the distance bound and take $D\le\sqrt2$. The resulting upper bound on $D B$, divided by $a$ and increased by $1/l$, gives $v$ in §2.

**Lower bounds from (6).** In the lower left corner take points
$$
            (r+(j\bmod2)/2,\ .866026j),\qquad r,j\ge0
                     \text{ integers}.
$$
Require both coordinates to be at most $(l-1)/2$. Choose $\lceil b/4\rceil$ such points and use all four reflections. The row spacing is at least $\sqrt3/2$, and different corner sets are separated by at least one in a coordinate. For reproducibility, in millionths of a unit, order the allowed $(x,y)$ by
$$
             (x+y-\lfloor 3\lfloor\sqrt{x^2+y^2}\rfloor/5\rfloor,\ x,\ y).
$$
The program checks the count and uses the initial segment. Use $a$ in place of $n$ in the prefactor in (6). In each of the 39 ranges the lower bound exceeds $U(v)+.001$, a contradiction. All square roots in upper and lower bounds are enclosed by integer arithmetic. Rounding down the two span bounds in (5) also preserves the nondecreasing order in $k$.

**All $n\ge800$.** With $H=\infty$ the rank terms for each $w$ are nonincreasing. The mean through rank $n-1$ is bounded above by that through rank 799. Use the latter, $D\le\sqrt2$ and $1/L\le1/\sqrt{1500}$. The check gives $v\le.058414$ and $U(v)<.289$. In (7) use $(m-1)/L\le1/\sqrt{7.5}$ and $1-1/n\ge799/800$. This gives $E_{\max}>.292$, also a contradiction. This finishes Theorem 1.

## 4. Contacts in the strip

At positive depth at most one, a site with no unit contact at smaller depth can move a short distance normally towards the wall. This preserves separation from every contact and strictly increases the score by (1). Thus every such site has a contact at smaller depth. Iteration ends on the wall since the depths decrease strictly.

In the strip of width $\sqrt3/2$ the projections of any two sites differ by at least $1/2$. A contact skipping an intervening site would have projection length at least one, so its endpoints would have equal depths. Hence a strictly shallower contact must be an immediate neighbor in projection order. Between two consecutive wall sites every intermediate depth is positive and exceeds at least one neighbor. A weak decrease into an intermediate site forces a strict decrease out of it. The first and last steps of a nonempty excursion have opposite signs, yielding the stated shape. Each intermediate site selects an incident unit edge to a shallower site. Two selections cannot use the same edge, which proves the length assertion.

There is a force version whenever nonnegative contact loads $\lambda_{ij}$ and wall reactions $b_{iw}$ are given with balance
$$
      F(p_i)+\sum_j\lambda_{ij}(p_i-p_j)
                    -\sum_w b_{iw}\nu_w=0 .
$$
Here loads are supported on unit contacts and reactions on active walls. The shallower contact can be chosen to have positive load. Also, if $N_h$ sites have depth at most $h\le1$ from a given wall, the total reaction on that wall is at least $N_h n/1000$. Sum the outward components over those sites, using cancellation on internal edges and nonnegative terms from edges to greater depth. Neither theorem requires existence of these loads.

## 5. A corner cannot be vacant to unit distance

Use coordinates from the lower left corner $O$. The bottom and left walls each have a site, since otherwise moving an extreme site outwards strictly increases distances to every other site. Suppose every site is at distance at least one from $O$. Take $p=(a,0)$ and $q=(0,b)$ nearest to $O$ along their respective walls. All sites $(x,y)$ satisfy
$$
                   x/a+y/b\ge1 .                                  \tag{8}
$$
Indeed if the linear functional had a smaller minimum, a minimizing site would be interior and moving it a short distance down the negative gradient of this functional would strictly increase all its distances.

Replacing either $p$ or $q$ by $O$ is feasible. For another site $z=(x,y)$ use
$$
      \frac{|z|-|z-p|}{a^2}\ge\frac{2x/a-1}{2|z|},
$$
by the tangent bound for the square root at $|z|^2$. Use the analogous inequality for $q$. Write $R=\sqrt{a^2+b^2}$, and let $d_z$ be the distance to the line of equality in (8). Neither replacement can increase the score. Adding their gains with weights $1/a^2,1/b^2$ therefore gives
$$
    \frac{R}{ab}\sum_{z\ne p,q}\frac{d_z}{|z|}
        \le\frac{1}{R+b}+\frac{1}{R+a} .
$$
The right side comes from the single mutual pair. Multiply by $R$, use $R^2/(ab)\ge2$ and $|z|\le\sqrt2L$. The two fractions on the right after multiplication sum to at most $3/2$, by $1/(1+x)\le1-x/2$ on $[0,1]$ and $a+b\ge R$. Thus
$$
                       \sum_{z\in X} d_z\le 3\sqrt2 L/4 .          \tag{9}
$$

If $L\le n/4$, the sites within $1/2$ of this line, all on the same side, have projections separated by at least $\sqrt3/2$. The segment of possible projections has length at most $\sqrt2 L$. So the sum in (9) is at least $(n-1-\sqrt{8/3}L)/2>3\sqrt2 L/4$.

If $L\ge n/4$, project all sites orthogonally onto the line. Their projected distance sum is at most $\sqrt2 L n^2/4$ by the one-dimensional bound (sum over cuts, each having at most $n^2/4$ crossing pairs). The increase when returning to the true positions is at most $(n-1)\sum d_z$. Consequently
$$
                   E\le\sqrt2/4+3\sqrt2/(4n).
$$
This contradicts (7). For $120\le n<144$ take $m=6$ and $L\ge30$. For $n\ge144$ use $(m-1)/L<2/\sqrt n\le1/6$. The two strict comparisons are checked rationally. Thus the open unit quarter disk contains a site.

## 6. Only the two stated patterns occur

A site $p=(x,y)$ in the open quarter disk cannot have both coordinates positive. The displacement $(-y,-x)$ increases its score by (1). For a unit contact $p+v$ we have $v_1\ge-x,\ v_2\ge-y$. Both components cannot be negative. If $v_1<0$ then $v_2\ge\sqrt{1-x^2}>y$, so $yv_1+xv_2\ge0$. The other cases follow by symmetry or direct inspection. Thus the displacement is feasible for a short time, a contradiction.

There is at most one such site on each axis. If $O$ is unoccupied and the open quarter disk contains only one site, moving that site to $O$ is feasible and strictly improves the score by (1) and convexity in the moving point. It follows that the two sites are $p=(a,0),q=(0,b)$ with $0<a\le b<1$ after interchanging coordinates if needed.

No third site $(x,y)$ with $x<a$ can be in unit contact with $p$. Such a site would have $y\le1$. If $y\le b$, the sum of its squared distances to $p,q$ is at most $a^2+b^2<2$. If $y>b$, its squared distance to $q$ is at most $a^2+(1-b)^2<1$. Thus, unless $p,q$ are in contact, $p$ can move towards $O$, contradicting (1). We have $a^2+b^2=1$.

To describe the extra contact, keep $a\le b$. Suppose $p$ has no contact with $x>a$ and $q$ has none with $y>b$. Then $p$ has no contact other than $q$. In fact $(a,1)$ is too close to $q$ since $a^2+(1-b)^2=2-2b<1$. Consider the motion
$$
           p(\theta)=(\cos\theta,0),\qquad q(\theta)=(0,\sin\theta)
$$
through this pair. Contacts with other sites at unchanged projection do not obstruct either sign of the motion, because the perpendicular difference is one. If $q$ has no further contact at $y<b$, both signs are feasible locally. By joint convexity of the score and differentiability at distinct sites, its second derivative on this motion is at least $-a F_x(p)-b F_y(q)>0$, which is impossible at a two-sided local maximum.

So $q$ must have such a further contact $(\sqrt{1-d^2},b-d)$ for $0<d\le b$. Its separation from $p$ gives
$$
            a\sqrt{1-d^2}+bd\le1/2 .
$$
The left side increases strictly from $a$ on $[0,b]$ (the derivative vanishes at $b$). Thus $a<1/2$. In this exceptional case only the increasing-$\theta$ direction is needed for another necessary condition. It is feasible locally under the assumed absence of farther contacts. The first derivative must be strictly negative because the second is strictly positive. In particular
$$
                    \frac{-F_y(q)}{-F_x(p)}>\frac ba>\sqrt3 .      \tag{10}
$$
This proves Theorem 2 without assuming that a very asymmetric pair can rotate in both directions.

For a [rigid core](../polytopes/SeparationPolytopes.tex) there is a further restriction. A wall site in the relative interior of its wall must have contacts in the core projecting strictly to both sides, or it admits a nonzero first-order motion along that wall. Hence if the shorter-offset site $p$ is in the core, $q$ is in it too. For $a\ge1/2$ the argument using $d$ shows the converse as well.

## 7. Reproduction

Run from the repository root with Python 3 and assertions enabled.

~~~sh
python3 -S -B scripts/peak_paths/wall_roots.py
~~~

The [checker](../../scripts/peak_paths/wall_roots.py) uses integers and rational numbers only. The least certified excess over the upper comparison $U(v)$ among the finite sparse ranges is greater than $.00120$, before allowing $.001$ for the force in (4). No site optimizer or approximate packing table is required.
