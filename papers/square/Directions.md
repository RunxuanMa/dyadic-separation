# A directional obstruction to jumps of the maximum distance sum

**Proof status.** The [Lean theorem](../../Separation/JumpDirections.lean) proves the directional bound by a finite argument, with $m+1$ in place of $m+\sqrt 2$. See [Sections 8 and 9 of the Chinese proof](FiniteProof.md). The analytic argument below gives a separate proof through a central face and a continuum density. Its claims about the exact location of the hole and nearly straight contact chains are outside the Lean result. [The Pell construction](InfiniteJumps.md) proves that infinitely many distinct populations have a genuine jump. Whether $J(n)$ is unbounded remains open.

Write $Q=[-1/2,1/2]^2$, $\alpha=\sqrt3/2$, $a=\alpha n t^2$, and let $F_n(t)$ be the maximum of the sum of pairwise Euclidean distances with minimum separation at least $t$. Write $T_n$ for the largest feasible separation. A contact is a pair at distance exactly $t$. Directions are unoriented, so opposite vectors count as one direction. For a tuple $X$ let $m(X)$ count the directions of its contacts.

**Theorem.** There are absolute constants $C,N$ with the following property. If $n\ge N$, $0<t<T_n$ and $F_n(t)>F_n(t+)$, every maximizing tuple $X$ has a rigid core, and every rigid core $Y$ of $X$ satisfies

$$
  1-a\le C\left(n^{-1/4}+\frac{(m(Y)+\sqrt2)^2}{n}\right).
$$

In particular, on any fixed compact subinterval of $0<a<1$, every jump requires at least $c\sqrt n$ directions in every such core, hence at least that many in the optimizer. If the optimizers selected at a sequence of jumps with $n\to\infty$ have $o(\sqrt n)$ directions, then $a\to1$.

A rigid core is a subtuple on at least two labels whose first-order cone for the internal contacts and walls is zero. We use the jump characterization of [Paper II](../polytopes/SeparationPolytopes.pdf) and the small-separation exclusion of Theorem 1 of the [square note](SquareJumps-zh.pdf). The latter allows us to assume $a\ge a_0=\alpha/10^4$.

## 1. A face of a rigid core prohibits a large empty disk with few directions

Let $Y$ be any rigid core and $R=\min_{y\in Y}|y|>t/2$. Then

$$
  m(Y)\ge 2\rho/t-\sqrt2,\qquad
  \rho=\min\{1/2,\sqrt{R^2-t^2/4}\}.
$$

Draw the contact segments and the boundary of the square, subdividing the boundary at all the sites on it. Include the four corners as vertices even when unoccupied and count any coincident edges just once. This is a simple plane graph. Two properly crossing contacts would have endpoints from different segments at distance less than $t$, by taking an endpoint on each segment within $t/2$ of the crossing. A site in the interior of a contact is impossible by separation, as is a partial overlap of distinct contacts. A contact lying on a wall joins consecutive sites there.

Every interior vertex has each angular gap between successive rays to its neighbors strictly less than $\pi$. Otherwise, moving just that site away from the closed half-plane of its neighbors satisfies all the first-order inequalities. At a noncorner site on a wall there must be a contact going into the square, since otherwise that site can move normally inward. Both signs of the tangential component occur among its contact vectors, since otherwise one of the two tangential velocities is feasible.

The graph is connected, since a component missing the boundary could translate. It has no cut vertex. After deleting a vertex $v$, the remaining boundary vertices are connected. If a component misses them, all its vertices are interior. A site in that component at maximum distance from $v$ has all its original neighbors in the closed disk about $v$ of that radius, contradicting the angular-gap condition by the supporting line of the disk. Thus every face boundary is a simple cycle, by the elementary face-boundary property of a 2-connected plane graph. Every bounded face is a convex polygon with all angles strictly below $\pi$, by the angular-gap condition, the inward contact at each noncorner wall site, and the right angles of the square.

For any point $(1-u)y+uy'$ on a contact, its squared radius is at least $R^2-u(1-u)t^2$. Thus the open disk of radius $\rho$ lies in the face containing the origin. Let $P$ be its closed polygon. Each wall contains at most one edge of $P$, by strict turning and convexity.

Call a wall edge of $P$ long if its length exceeds $t$. At either endpoint the angle of $P$ is at most $\pi/2$, strictly so at a noncorner. Indeed, the neighbor needed to block tangential motion towards the other endpoint has positive projection along the edge. It lies off the wall since the segment has no intermediate site and its length exceeds $t$. The face angle is bounded by the angle of this neighbor ray with the wall edge. Two opposite walls cannot both have long edges, since their four endpoints would consume at least $2\pi$ of exterior turning. Equality would require all four corners and no further vertices, hence $P=Q$. In this equality case no extra vertex can lie on a wall, as it would subdivide a side. The face fills the square, so there is no interior site or chord. Sites restricted to the four corners have no contacts for $t<1$, contradicting rigidity. A long wall edge itself requires $t<1$.

Orient the boundary of $P$ counterclockwise. Choose a unit diagonal vector $v=(\pm1,\pm1)/\sqrt2$ with signs making the projections of all long wall edges negative. This is possible because there is at most one long horizontal and at most one long vertical edge. The sum of the positive projections of all edges is at least the width in direction $v$, hence at least $2\rho$. The positive wall-edge contributions sum to at most $\sqrt2\,t$, with at most one positive edge on each axis. All remaining edges are contacts. Since the edge directions turn strictly through one full turn, the positive-projection contacts have pairwise distinct unoriented directions. This proves the bound.

## 2. Every maximizing tuple leaves a quantitative central hole

There are constants $L,c_*>0$, depending only on $a_0$, such that, for large $n$ and

$$
 a_0\le a<1,\qquad b=1-a\ge L n^{-1/4},
$$

each maximizer satisfies $\min_i|x_i|\ge c_*\sqrt b$.

For measures let $E(\mu,\nu)=\iint|x-y|\,d\mu(x)\,d\nu(y)$, $E(\mu)=E(\mu,\mu)$, and $V_\mu(x)=\int|x-y|\,d\mu(y)$. Let $\rho$ now denote an optimal probability density under the cap $1/a$ on $Q$. The bound $\mu\le a^{-1}dx$ is preserved under weak limits by testing with nonnegative continuous functions. The feasible measures are weakly compact and the kernel is continuous. On signed measures of mass zero, $-E$ is positive semidefinite. Indeed, in any one-dimensional projection the energy is minus twice the integral of the squared cumulative mass. Integrate over directions and divide by two using $\int_0^\pi|\cos u|\,du=2$. Thus the energy is concave at fixed mass. Averaging an optimizer over the four quarter-turn rotations gives a rotation-invariant optimizer, which we choose for $\rho$. Its potential $V=V_\rho$ is strictly convex by the strict triangle inequality off a line, so its level sets have area zero. The first variation against the density $a^{-1}\mathbf{1}_{V>\tau}$, with $|\{V>\tau\}|=a$, forces $\rho$ itself to equal this density almost everywhere.

There are uniform bounds

$$
 c|x|^2\le V(x)-V(0)\le C_0|x|^2.
$$

For the upper bound average the distances from $x$ to $z,-z$ and use $\sqrt{|z|^2+|x|^2}-|z|\le |x|^2/(2|z|)$, giving $C_0=\pi/a_0$. For the lower bound the norm minus its tangent approximation at $z\ne0$ is at least $|x_{\perp z}|^2/(2\sqrt2)$ for the displacement $-x$. This follows by factoring the difference of squares, since $|z-x|\le\sqrt2$. The linear terms integrate to zero. Here $x_{\perp z}$ denotes the component of $x$ perpendicular to $z$. Let $U$ be rotation by a quarter turn. The identity $|x_{\perp z}|^2+|x_{\perp Uz}|^2=|x|^2$ and rotational symmetry give $c=1/(4\sqrt2)$.

Since the sublevel has area $b$, we have $\tau-V(0)\ge cb/\pi$. Choose $\gamma\le 1/4$ positive with $4C_0\gamma^2\le c/(2\pi)$, and write $R=\gamma\sqrt b$. Throughout $B_{2R}$ we have $V\le\tau-cb/(2\pi)$.

We detail the uniformity needed when $a$ approaches one. Let $\mu=n^{-1}\sum_i\delta_{x_i}$ be the maximizing empirical measure. The truncated Voronoi construction of Lemma 4 of the [square note](SquareJumps-zh.pdf) spreads it to a feasible probability density $\tilde\rho$ at mean transport cost $O(n^{-1/2})$, since the mass crossing the boundary is bounded by the area of an exterior strip of width $t/\sqrt3$ divided by $a_0$. There is always room to return this mass, as the total capacity in $Q$ is at least one. Points originally in $B_R$ have all their mass in $B_{2R}$ for large $n$. In the lower estimate of the same lemma the triangular lattice has $n/a+O(\sqrt n)$ sites in the whole square, at least $n$ since $bn\ge L n^{3/4}$. The discrepancy in the occupied region is $O(\sqrt n)$ sites uniformly because the perimeter of the convex hole is bounded by four. Thus the same addition, deletion and cell transport estimates apply with constants independent of $b$, giving

$$
 0\le E(\rho)-E(\tilde\rho)\le C_1 n^{-1/2}.
$$

Writing $h=\rho-\tilde\rho$, the left-hand difference equals

$$
 2\int |V-\tau|\,|h|-E(h).
$$

Both terms are nonnegative. In particular $\mu(B_R)\le\int_{B_{2R}}\tilde\rho\le C_2/(b\sqrt n)$. Testing the Cauchy inequality for $-E$ against $\delta_x-\delta_y$, then including the transport error, yields

$$
 |(V_\mu-V)(x)-(V_\mu-V)(y)|\le C_3 n^{-1/4}
 \quad (x,y\in Q).
$$

The annulus $R/2\le|y|\le3R/4$ has area $5\pi R^2/16$. Only sites in $B_R$ can block it with their closed radius-$t$ disks for large $n$, as $t<R/4$. Their combined area is at most $\pi nt^2\mu(B_R)\le C_4/(b\sqrt n)$, smaller than the annulus area for $L$ sufficiently large. Select an unblocked $y$. If a site $x$ lies within radius $\sqrt{c/(8C_0)}R$, then $V(y)-V(x)\ge cR^2/8$. Increasing $L$ if necessary, $V_\mu(y)-V_\mu(x)>\sqrt2/n$. Replacing $x$ by $y$ increases the score by $n(V_\mu(y)-V_\mu(x))-|x-y|>0$, a contradiction. This proves the central-hole bound.

## 3. Combining the estimates

If $1-a<L n^{-1/4}$ the claimed estimate is immediate. Otherwise every rigid core lies outside the same central disk. For large $n$, $t\le c_*\sqrt b$, so Section 1 gives $(m(Y)+\sqrt2)t\ge c_*\sqrt b$. Squaring and using $t^2\le 1/(\alpha n)$ proves the result. Finally $a\le 1+O(n^{-1/2})$ for any packing, since the truncated cells of area $\alpha t^2$ lie in the square enlarged by $t/\sqrt3$ on each side, and $t=O(n^{-1/2})$.

## 4. Nearly straight contact chains

Fix a compact interval of densities in $(0,1)$. Write $N_P$ for the number of edges of the face $P$. The proof of Section 1 gives $N_P\ge c_1\sqrt n$ from the positive projections. Also $N_P\le4/t+4$, by convexity, the perimeter bound of four and the at most four wall edges.

For $2\le k\le N_P/16$, consider every block of $k$ consecutive edges in cyclic order. At most $4k$ blocks contain a wall edge. The sum over all blocks of the exterior turns at their internal vertices is $2\pi(k-1)$, so at most $N_P/4$ blocks have total turn exceeding $8\pi(k-1)/N_P$. Thus at least $N_P/2$ starting positions give contact chains with total turn at most $8\pi(k-1)/N_P$. Projection onto the direction bisecting this range of edge angles bounds the distance of their endpoints below by

$$
kt\cos\!\left(4\pi(k-1)/N_P\right).
$$

In particular, for $k=2$ there are at least $c_2\sqrt n$ triples of core sites whose two consecutive distances equal $t$ and whose endpoint distance lies between $2t-C_2 n^{-3/2}$ and $2t$. This follows from $1-\cos u\le u^2/2$ and $t=O(n^{-1/2})$.

The theorem excludes jumps in a fixed interior density range when a maximizing configuration has too few contact directions. It supplies no upper bound on the number of directions of general optimizers and leaves the unboundedness of the actual jump count open.
