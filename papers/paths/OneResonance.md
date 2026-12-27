# Many scales of global loss at a single near coincidence

At every large population we can force an arbitrary fixed number of distinct downward events **at the same pair of integers** $m,k$. They lie in disjoint intervals of width $O(n^{-2})$ in separation, with mutual spacings of order $n^{-3/2}$ when only one pair of integers is requested. Here an event means a genuine right drop or a continuous downward turn. The upper and lower estimates for the global value match in order except within specified layers of width $O(g^2)$ in the side variable. In these layers the two estimates differ by a horizontal shift. Such layers occur when **two consecutive rounds select the same rational slope**.

There is a geometric obstruction to using these bounds alone for the count of genuine drops. One **continuous family of actual packings of the same points** realizes all the orders of loss simultaneously, even in the strict trace. Its score decreases, is strictly convex between its turns and has infinite downward changes of slope at the selected thresholds. We do not assert that it is optimal. In the repeated cases a separate packing even improves on the path by a factor tending to infinity in the deficit.

The proof combines the projection recurrence in [HoleRounds](HoleRounds.md) with the upper records of [HoleWidth](HoleWidth.md). The essential construction is to use different diagonal displacements on different layers of sites. A small quadratic gain on an edge between two layers pays for a change of that displacement.

## 1. The hierarchy

Write $s=\sqrt3$, $\alpha=s/2$, $z_0=1/s$. In a square of side $\ell$ require distance one, and compute the distance sum after rescaling to the unit square. Use integers $m,k$ with $k$ even. Suppose, for some fixed $0<\epsilon<1$,
$$
       0<g=\alpha k-m\le m^{-\epsilon},\qquad
       \ell=m+u,\quad -2g\le u\le 2g,\qquad
       1-\alpha n/m^2\to b>0 .                                    \tag{1}
$$
We use sufficiently small fixed $b$. Recall that $mg$ is bounded away from zero by the integer norm. With $a=\alpha n/\ell^2$ write
$$
 \mathcal B(\ell)=\tfrac12 n^2\mathcal E(\rho_a)+n(1+1/s)\ell B_a,\qquad
 d(X,\ell)=1+\left(\frac{\mathcal B(\ell)-S(X)}n\right)_+ .
$$
These are the reference and deficit of [OuterResonance](OuterResonance.md). We use its weighted upper bound for all packings. In particular $S\le\mathcal B+Cn$.

In the centered unit square write $Y_1=y,\ Y_2=\alpha x-y/2,\ Y_3=-\alpha x-y/2$. Put
$$
 \begin{aligned}
  A_0&=\max_{K_{1-b}}|Y_1|,\qquad B_0=\max_{K_{1-b}}|Y_2|,\\
  A_{j+1}&=2B_j,\qquad B_{j+1}=A_j+B_j,\qquad
  R=\min\{j:A_j>1/2\},\qquad W_j=2B_j/\alpha .
 \end{aligned}                                                     \tag{2}
$$
Here $K_{1-b}$ is the continuously optimal hole. Take $R\ge3$ and $.99<A_j/B_j<1.01$ as in HoleRounds. The subscript on the separate wall integral $B_a$ denotes area. Define
$$
 \begin{gathered}
 (p_{-1},q_{-1})=(1,0),\qquad D_i=p_i-q_i z_0,\\
 q_{2l}+s p_{2l}=(1+s)(2+s)^l,\qquad
 q_{2l+1}+s p_{2l+1}=(3+2s)(2+s)^l\quad(l\ge0).
 \end{gathered}
$$
Thus $D_{-1}=1$, and the others are the successive upper approximation records of [HoleWidth §3](HoleWidth.md). Assume $A_j\ne1/2$ and $W_j\ne D_i$ for $0\le j<R$ and $i\ge-1$. Define
$$
    i(j)=\min\{i\ge-1:D_i<W_j\},\qquad
    \beta_j=\frac{s q_{i(j)}}{p_{i(j)}+s q_{i(j)}}\quad(0\le j<R),
                    \qquad \beta_R=0 .                             \tag{3}
$$
The $\beta_j$ are nonincreasing in $[0,3/4)$. Three successive entries among $0\le j<R$ cannot agree. Indeed $W_{j+2}/W_j>1.99^2$, whereas successive record ratios are at most $(3+s)/2$, including $D_{-1}/D_0$. Also $B_{R-2}<.25$, so $W_{R-2}<1$.

Define a continuous scale
$$
    T(u)=\max\left\{g,\ (-u)_+^{2^{-R}},\
       \max_{0\le j<R}(\beta_jg-u)_+^{\,2^{-(j+1)}}\right\}.         \tag{4}
$$

**Theorem 1.** There are constants $C,c,H>0$ such that uniformly on (1), for both $F=F_n(1/\ell)$ and $F=F_n((1/\ell)+)$,
$$
   \boxed{\quad c m T(u+H g^2) \le 1+\big((\mathcal B(\ell)-F)/n\big)_+
                                      \le C m T(u).\quad}          \tag{5}
$$
The middle term is $\asymp mT(u)$ except possibly where
$$
         0<\beta_jg-u<2H g^2,\qquad
             1\le j<R,\quad\beta_j=\beta_{j-1}.
$$
All statements are uniform on sufficiently small compact intervals of $b$ with fixed strict comparisons in (2)–(3). Where the estimates match and $mT\to\infty$ they mean $\mathcal B(\ell)-F\asymp nmT$. The additive unit covers the possible order-$n$ error at the smallest scale.

**Theorem 2.** There is a single continuous path $X(u)$ on $-g\le u\le g$ in the unit square with separation at least $1/(m+u)$, in the strict trace at that separation, with
$$
                         d(X(u),m+u)\asymp mT(u).
$$
Its score as a function of $t=1/(m+u)$ is strictly decreasing and strictly convex on the open pieces between the distinct values $u=\beta_j g$, $0\le j\le R$. At those values the left derivative in $t$ is finite and the right derivative is $-\infty$. The sites have one labeling throughout. The assertions also hold on a slightly larger interval.

**Theorem 3.** Each index $0\le j<R$ with $\beta_j>\beta_{j+1}$ gives a separate interval about $1/(m+\beta_jg)$ of width $\asymp g^2/n$. The decrease of $F_n$ there is of order
$$
                            nm\,g^{2^{-j}} .                        \tag{6}
$$
Each interval contains at least one genuine jump or continuous downward turn. There are at least $\lfloor(R-1)/2\rfloor$ such intervals. For any prescribed finite number of them, every sufficiently large $n$ admits such a pair $m,k$ with $g\asymp1/m$. More generally one can use $r$ pairs with $g\asymp r/m$ for every $1\le r\le c_\epsilon n^{(1-\epsilon)/2}$. The intervals for all of them are disjoint and interior.

At a repeated choice $\beta_{j-1}=\beta_j>\beta_{j+1}$ there is a further conclusion. For sufficiently small fixed $c_0>0$, at $u=\beta_jg-c_0 g^2$ the middle term of (5) is $\asymp m g^{2^{-(j-1)}}$. At $u=\beta_jg-2H g^2$ it is $\asymp m g^{2^{-j}}$. Thus the ratio of the second deficit to the first diverges. The number of these repeated cases at a **single** pair $m,k$ can itself be made arbitrarily large at every sufficiently large population.

## 2. Lower bounds on the deficit of every packing

By the period comparison [ResonantTurns (8)](ResonantTurns.md) with [PhaseRigidity §8](PhaseRigidity.md),
$$
                |u|+|g-u|\le C d/m .                              \tag{7}
$$
Indeed $2m$ and $k$ give the nearest two periods for large $m$. It remains to bound each power in (4). We may restrict to $d\le mT$. In particular $d/m$ and $g$ are bounded by a fixed negative power of $m$, since $R$ is fixed.

Use the starting estimate and propagation step in [HoleRounds §§4–5](HoleRounds.md). In those estimates take $G=g+|u|$. Only the absolute errors of the two periods and the lower bound $G\gg1/m$ are used there. For $0\le j<R$, in the exterior of
$$
                     P_j=\{|Y_1|\le A_j,\ |Y_2|,|Y_3|\le B_j\}
$$
and its translates, with any fixed positive clearance, we have lattice labels and displacements $v$ satisfying
$$
             |v|\le C H_j,\qquad
             \sum|\Delta v|^2\le C m H_j^2,\qquad
             H_j=g+(d/m)^{2^j} .                                 \tag{8}
$$
This allows disks with sum of radii $o(m)$ and any fixed finite number of reflections. Indeed the scale recurrence is $H\mapsto O(G+H^2)$ and $G\le3g$. For the steps used $2B_{j-1}=A_j<1/2$. The input constants $A_{j-1},B_{j-1}$ are less than $.26$, as required there.

When $W_j<1$, let $(p,q)=(p_{i(j)},q_{i(j)})$ and $D'=D_{i(j)-1}$. Use the two reflected paths of HoleWidth §5, starting near $(1/2-z_0/2+D'/2,0)$ in coordinates with the origin at the lower left. The projected width of $P_j$ is exactly $W_j$ since $B_j<\alpha/2$. The same clearance proof works also for $q=1$, $D'=1$. Explicitly the $q$ offsets $D'/2+l z_0,\ 0\le l<q$, have distance at least $D'/2$ from the integers. For $l>0$ this uses the preceding record. The neighboring half levels beyond the $q$ crossed are clear since $A_j<1/2$. The bridges have limiting length $D_{i(j)}$, ending modulo one at the initial abscissa. They avoid the vertical mirrors since
$$
                 0<1/2-z_0/2+D'/2-D_{i(j)}
                   <1/2-z_0/2+D'/2<1 .
$$
Here $D_{i(j)}\le D_0=1-z_0$ and $D'>D_{i(j)}$. Small generic start disks preserve the clearances, avoiding corners and horizontal mirrors on the bridges.

Take $qk$ diagonal steps followed by $pm-qk/2$ horizontal steps and repeat once for each sign, with a common start. Of order $m^2$ starts, only $o(m^2)$ hit the exceptional disks by the parallel-line count. Each edge occurs at most $O(m)$ times. By (8) one pair thus costs $O(H_j^2)$ in squared changes. Project as in HoleWidth §5. The bridges coincide modulo periods and the two projection directions add to the horizontal unit vector. With the generic enlargement $\ell'=\ell+O(m^{-4})$ this gives
$$
        (p+s q)\ell'\ge 2qk+pm-qk/2-O(H_j^2),
        \qquad \beta_jg-u\le C H_j^2 .                            \tag{9}
$$
For $\beta_j=0$ simply use the horizontal rows between $A_j$ and $1/2$ with fixed margins. There are $\gg m$ entire full-width rows left. One costs $O(H_j^2)$ by (8), giving $-u\le C H_j^2$. At $j=R-1$ the maximum of $\beta_j g-u$ and $-u$ is the former. Taking $H$ larger than twice the constants in (9) after expanding the square gives $T(u+H g^2)\le C d/m$ by (7). This bound carries over to the strict trace.

To see when the shift can be dropped, consider $0<\beta_jg-u<2H g^2$. The corresponding term in (4) is $O(g^{2^{-j}})$. If $j=0$ it is covered by $g$. If $j>0$ and $\beta_{j-1}>\beta_j$, it is covered by the preceding term of $T(u+Hg^2)$. Terms at distance at least $2H g^2$ below a threshold change by a bounded factor, and $(-u)_+^{2^{-R}}$ is already covered by the term for $R-1$. This proves the lower comparisons of Theorem 1. The $g^2$ in (9) cannot in general be absorbed into the other term when two consecutive choices coincide, as §7 will show.

## 3. A linear displacement on each exterior

Use the full rectangular mesh $(i/2,\alpha l)$, $0\le i\le 2m,\ 0\le l\le k$, of either parity of $i+l$. For geometry put $x=i/(2m),\ y=l/k$ and use the $Y$ coordinates about the center. Let $S_0$ be a connected set of labels strictly inside $K_{1-b}$, with a fixed clearance, covering all labels in a slightly smaller concentric homothetic copy and reaching arbitrarily close to the projection extrema. One can take the component of a central vertex in a slightly shrunken copy. Every site in the smaller copy is joined to the central one by a lattice path within $O(1/m)$ of the segment, as in [HoleRounds §3](HoleRounds.md).

Use the site sets $S_j$ of that note. Adjoin a vertex if two of the three lines parallel to a lattice direction through it meet the preceding set. We have $S_{R+1}$ equal to the whole rectangle. Also $S_j$ for $j<R$ is at fixed positive distance from the walls. For the latter assertion in centered coordinates scaled by $m$, the projections are bounded by $A_j,B_j,B_j$ with vanishing errors by the recurrence. In particular $|Y_1|<1/2$ with fixed margin. At a newly added site for $1\le j<R$ we have $\alpha|x-1/2|\le B_{j-1}+A_{j-1}/2+o(1)<.39$ if a horizontal line is used, and $\le B_{j-1}+o(1)$ otherwise. This also shows why the actual reached set is useful even if $P_j$ touches a vertical mirror.

For each $0\le j<R$ we will construct a field $L_j$ with the following properties, in the physical coordinates of the mesh.

* On $S_j$ put $L_j=0$. Everywhere $|L_j|\le C$.
* For neighboring sites **both outside** $S_j$, in reference unit direction $e$,
$$
                  e\cdot\Delta L_j\ge0,\qquad
                            |\Delta L_j|\le C/m .                 \tag{10}
$$
* On the left and bottom respectively its first and second components vanish. On the right its first component is $\beta_j$, and on the top its second is $-(1-\beta_j)$.

### 3.1 Where to place the cuts

Put $p=p_{i(j)},\ q=q_{i(j)},\ z=k/(2m),\ \Delta=p-qz$. In normalized coordinates we need a segment $[-a,a]$ about each center such that $a_x-z a_y=\Delta/2$, with $|a_y|<1/4$, and also its horizontal reflection. Each must have a fixed neighborhood, on the original mesh, contained in $S_j$. For $j=0$ take the support segment scaled inwards, as in HoleWidth §4, using $W_0>D_{i(0)}$. For $j\ge1$ take
$$
            Y_1(a)=-r A_{j-1},\qquad Y_3(a)=-r B_{j-1}.
$$
Then $Y_2(a)=r B_j$. Choose $r$ to satisfy the projection equation. Its limit is $D_{i(j)}/W_j<1$. This gives both segments by reflection. They lie with strict margin inside two available projection bands of $S_{j-1}$, by the coverage of lattice levels in HoleRounds §3. Thus the required neighborhoods are contained in $S_j$, taking all initial inward changes sufficiently small. Indeed the projections used for lattice levels, with both physical coordinates divided by $m$, differ by $o(1)$ from the normalized ones. We have $A_{j-1}<.26$ and $A_{j-1}<1.01 B_{j-1}$. The latter and $D_{i(j)}\le1$ give
$$
       |a_y|\le \frac{1.01}{2.01}\frac{\alpha}{2}+o(1)<.22 .
$$
In particular also $0<a_x<1/2$ with a fixed margin, even for $q=0$, since $a_y<0$.

### 3.2 The unsmoothed index

Use the index from HoleWidth §4. For clarity, for $\tfrac12+d\le y<\tfrac32+d$, $d\in\mathbb Z$, start with
$$
 N_d(x,y)=\sum_{a'=0}^{q-1}
        \left\lfloor x-\tfrac12-\Delta/2
                    -z(y-\tfrac12-d+a')\right\rfloor-dp.
$$
At a join $y=1/2+d$, put $v=y-1/2-d,\ w=x-1/2-h-zv$ for integers $h$. In $|v|<1/4,\ |w|<\Delta/2$ use $N_d$ if $v>(2a_y/\Delta)w$ and $N_{d-1}$ if the inequality reverses. Ties may be ignored in the integrals below. Call the result $N$. For $q=0$ the sum is empty, $\Delta=1$, and the indicated $w$ is in $(-1/2,1/2)$ almost everywhere. In all cases
$$
 N(x+1,y)=N(x,y)+q,\quad N(x,y+1)=N(x,y)-p,\quad
 N(x,y)+N(-x,-y)=2p-2q-pq                                      \tag{11}
$$
almost everywhere, by pairing terms as in HoleWidth §4. Equivalently replace $(x,y)$ by $(1-x,2-y)$ in the central slab and apply periodicity. The choices at the joins are interchanged by inversion.

Consider steps $(1/(2m),1/k)$, $(1/(2m),-1/k)$ and $(1/m,0)$ away from the cuts with fixed positive clearance. The first leaves $N$ unchanged and the other two do not decrease it. For $q\ge1$ this follows by the common formula argument there, since $\Delta<1$ with fixed margin. Indeed $N_d-N_{d-1}$ is zero outside the indicated width about the join and is $-1$ inside, by cancellation of the floors. A change of the chosen formula within the width would cross the cut. For $q=0$, across the boundary where $w$ passes from $1/2$ to $-1/2$ the first step is parallel to it. Each of the other two steps increases the unwrapped $w$. The branch can then change only from $N_d=-d$ to $N_{d-1}=1-d$ because $a_y<0$ and the endpoints of the cut are avoided. For example strictly between the two endpoint heights the change is exactly this increase, and outside their closed range there is no change. All these step statements hold for almost every start.

Average $N$ by convolution with a fixed smooth nonnegative even kernel of integral one supported in a sufficiently small disk. Write $D$ for this average minus $p-q-pq/2$. The constant can be taken small enough in the support radius that the step assertions apply for all translates of edges with both ends outside $S_j$, including their needed reflections, up to the null sets. The index is bounded on bounded regions, so the gradient of the average is bounded. Define
$$
    L_j=\frac{(D(x,y)+D(x,-y),\,z_0(D(x,y)-D(x,-y)))}
                     {2(q+p z_0)}
                         \quad\text{off } S_j .                    \tag{12}
$$
Equations (11) give the wall components. On the two diagonal directions the projections are constant, since on an upward right step only $D(x,-y)$ changes and $(1,-z_0)$ is perpendicular to that direction, and conversely. Horizontally the first component is nondecreasing. This proves (10). In (12) the physical coefficient is $z_0$ while the slopes used for the step indices are the finite $z$.

## 4. Superposing the layers without losing separation

Take the distinct numbers among $\beta_0,\ldots,\beta_R$, retaining the **first** index of each. Give them nonnegative weights $\gamma_i$ summing to $g$, zero at the omitted indices. Put all weight at the largest or smallest number if $u/g$ is above or below the range. Inside the range, interpolate between consecutive distinct numbers so
$$
           \sum_i\beta_i\gamma_i=\min(\beta_0 g,\max(u,0)).
$$
The weights are continuous piecewise affine functions of $u$ with uniformly bounded slopes. Let $L_R=0$. For $1\le j\le R$ put $\Gamma_j=\sum_{i\ge j}\gamma_i$. Then
$$
     \Gamma_j\le C(\beta_{j-1}g-u)_+\le C T^{2^j}.                \tag{13}
$$
The first bound follows by interpolation and the minimum positive gap in the fixed list. If $\Gamma_j>0$ we also have
$$
                          T^{2^{j-1}}\ge c\,g/m.                  \tag{14}
$$
Indeed $u<\beta_{j-1}g$. If $a'$ is the first index at this value, $a'\ge j-2$ by the ratio observation in §1. Then $T\gg g^{2^{-a'}}$ using $g$ or the term of index $a'-1$. Raising to the indicated power gives at least a constant times $g^2$, which is $\gg g/m$. This is the use of smoothing in (12).

We design a continuous change in the sizes of the moves. For $-2g\le u\le2g$ use
$$
      V=\sqrt{g(3g-u)}+(-u)_+^{2^{-R}}
                    +\sum_{j=0}^{R-1}(\beta_jg-u)_+^{\,2^{-(j+1)}} .
                                                                    \tag{15}
$$
Thus $V\asymp T$ and $\sup V=o(1)$. Let $\chi$ be a nondecreasing $C^2$ function equal to zero on $[0,1]$ and one on $[2,\infty)$. Set
$$
 \begin{aligned}
   t_{R+1}&=C_{R+1}(\gamma_R+(-u)_+),\\
   b_j&=C_j V^{2^{j-1}},\qquad
   t_j=b_j\chi(b_j m/g)\qquad(1\le j\le R).
 \end{aligned}                                                     \tag{16}
$$
In particular $t_1=C_1 V$ for all large $m$. Choose the constants from last to first. For any fixed large $K$ they can be chosen so that whenever $t_{j+1}+\Gamma_j>0$,
$$
          t_j\ge K g/m,\qquad
          t_j^2\ge K(t_{j+1}+\Gamma_j).                           \tag{17}
$$
Indeed $t_{j+1}+\Gamma_j\le C V^{2^j}$ by (13), including at $j=R$. For $\Gamma_j>0$ use (14) to make the cutoff one. For $j<R$ and $t_{j+1}>0$ we have $C_{j+1}V^{2^j}>g/m$, so $b_j/(g/m)\to\infty$. If $j=R$ and $u<0$, (14) still holds by the same argument since $u<\beta_{R-1}g$. This proves (17). Moreover $t_R$ can be required to exceed any prescribed constant times $\gamma_R+(-u)_+$ by (17) for large $m$.

Every vertex outside $S_0$ has a first round $j$ at which it was added, $1\le j\le R+1$. Give it the physical displacement
$$
                         \sum_{i=0}^{R-1}\gamma_i L_i+t_j w_j,      \tag{18}
$$
where $w_j$ is the sum over directed marks from [HoleRounds §2, (6)](HoleRounds.md) using $S_{j-1}$. In particular $c_2\le |w_j|\le C_2$ and the inward component on every incident wall is at least $c_2$. The displacements have size $O(V)$. At a wall only rounds $R,R+1$ occur. Before their marks the right and top coordinates exceed the target side $m+u$ by at most $(-u)_+$ and $\gamma_R+(-u)_+$ respectively, using (12) and the interpolation formula. Left and bottom normals are unchanged. Thus $C_{R+1}$ sufficiently large and (17) suffice at all walls. The other coordinates have at least $1/2$ initial inset.

For two unit neighbors of the same round $j$, their marks have nonnegative projected difference by HoleRounds §2. Only indices $i<j$ in the sum can act, and (10) applies. Their distance is at least one. For a pair of rounds $j<l$ let $e$ point from the earlier to the later site. The change in the edge vector is
$$
                     b-t_j w_j + r,\qquad
    e\cdot b\ge0,\quad |b|\le Cg/m,\quad
    -e\cdot w_j\ge0,\quad |r|\le C(t_{j+1}+\Gamma_j).              \tag{19}
$$
Here $b$ uses $i<j$. The later mark and the indices $i\ge j$ give $r$. We used $t_l\le t_{j+1}$ for large $m$, by (17), including zeros, and the one-sided projection for $w_j$ against an as yet unchanged neighbor. If $r=0$ the projection suffices. Otherwise choose $K$ large in (17). Then the vector change has length at least $c_2t_j/2$, and twice its projection is at least $-2C t_j^2/K$. Its squared length pays for this possible negative term. All other pairs originally have distance at least $\sqrt3$, so (18) is feasible.

Choose once and for all the $n$ highest potential sites on the original normalized mesh, using $a=\alpha n/m^2$ for this selection. They avoid $S_0$ by fixed clearance. The population count and score comparison in HoleRounds §3 give $d\le C(1+m(g+|u|+V))\le C'mT$. Indeed at $m$ the reference rectangular quadrature costs $O(n(1+mg))$, all moves including the rescaling cost $O(nmV)$, and $\mathcal B(m+u)-\mathcal B(m)=O(nm|u|)$ by HoleWidth §2. All labels are kept continuously. On the interior of the $u$ range the path lies in the strict trace by decreasing $u$ a little along this same path. For the endpoint $-2g$ one can make the same construction on $[-5g/2,2g]$, since the first term of (15) still has the prescribed size. This proves the upper bound of Theorem 1. $\square$

## 5. The score along the same path

Here is a way to require the score of this family to have the indicated slope behavior. Write $x=-u$ in this section and let $P$ be the score divided by $nm$, considered as a function of $x$, the $\gamma_i$ and the $t_j$ separately. Its first and second partial derivatives at the path are bounded by constants independent of the choices of the fixed $C_j$ for sufficiently large $m$. Indeed the normalization of each pair term in physical coordinates is $1/(nm(m-x))$. The physical pair differences are $O(m)$ with norm at least one, and their derivatives in the parameters of the moves are bounded. The norm has gradient bounded by one and Hessian bounded by one there. Differentiating the normalization only improves the bound. There are $O(n^2)$ pairs and $n\asymp m^2$.

We have a fixed $c>0$ with
$$
                               P_{t_1}\le-c .                      \tag{20}
$$
In fact the empirical measure tends to $\rho_{1-b}$ by the mesh and the selection by potential. The force at any retained vertex divided by $n$ in the unit square converges uniformly to the gradient of the continuous potential at the corresponding reference position. This follows by cutting off the kernel $(z-z')/|z-z'|$ at any fixed small distance and using separation to bound the deleted fraction by $O(\delta^2+1/n)$ at radius $\delta$. Convergence is uniform along (18) since the normalized shifts tend uniformly to zero.

For any selected vertex of the first round, both rays of any of its marks meet $S_0$. Its limiting potential is at least the threshold up to $o(1)$, while on $S_0$ it is below the threshold by a fixed amount. By convexity each marked direction therefore has scalar product $\le-c'$ with the gradient, for a fixed positive $c'$, since the diameter is bounded. The small difference in normalized directions tends to zero. All coefficients in the sum defining the mark are positive. Also at least a fixed positive fraction of the selected sites have first round one. For instance in centered coordinates a small neighborhood of $(0,1.3\sqrt{b/\pi})$ is strictly beyond the limiting hole and has both diagonal projections strictly within the initial ranges. This uses $b$ small, the radial asymptotic of HoleWidth §2 and our choice of the initial clearance. All its labels are selected for large $m$. These assertions give (20), using $n^2/(nm(m-x))\asymp1$.

On any open piece between the indicated knots we have, with derivatives in $x$,
$$
                 V'\ge c_3,\qquad -V''\ge (V')^2/V .
$$
For each nonzero term $v$ in (15), $-v''\ge(v')^2/v$ by the exponent at most $1/2$. Sum and apply Cauchy–Schwarz. The first term gives the bound on $V'$. For $2\le j\le R$, the first and second derivatives of $t_j$ with respect to $V$ are $O(V)$ and $O(1)$, by (16). Derivatives of $\chi$ occur only where its argument is between one and two. The weights and $t_{R+1}$ are affine in $x$ with bounded slopes. Choose $C_1$ sufficiently large after the other constants. The term $C_1 P_{t_1} V'$ in the first derivative of the path score dominates all the others by (20), so
$$
                -C V'\le \frac{dP}{dx}\le -c V'.
$$
In the second derivative the coefficient of $V''$ is $C_1 P_{t_1}+O(V)$, and all other terms are bounded in absolute value by $C(V')^2$. Thus $d^2P/dx^2>0$ for large $m$ since $\sup V=o(1)$. Returning to $t=1/(m-x)$ preserves strict convexity because $x=m-1/t$ is increasing concave and the score is decreasing. At each knot the incoming left derivative is finite by the formula on that piece, whereas from the right $V'\to\infty$, proving the two slope claims.

Finally $d\gg mg$ by (7). Where $V/g$ is sufficiently large, integrate the first derivative bound from $x=-2g$, where $V=O(g)$, using the absolute upper bound on the score and the change $O(nmg)$ in $\mathcal B$. We obtain $d\gg mV$ there as well. This proves Theorem 2. $\square$

## 6. Separate events and populations

Take an index with $\beta_j>\beta_{j+1}$, and put $L=m+\beta_jg$. At $u=\beta_jg$, (4) is at most $C g^{2^{-j}}$. For any fixed large $A>2H$, take the open separation interval of center $1/L$ and half-width $A g^2/L^2$. Its right endpoint corresponds to $u=\beta_jg-A g^2+o(g^2)$. There the lower estimate of (5) is at least
$$
                       c m (A/2)^{2^{-(j+1)}}g^{2^{-j}}
$$
for sufficiently large $m$. The upper estimate is $O_A(mg^{2^{-j}})$ by the strict gap below $\beta_j$. Between the three points the change in $\mathcal B$ is only $O_A(nm g^2)$. At the left endpoint use $F_n\le\mathcal B+Cn$. As $mg\gg1$, choosing $A$ sufficiently large makes the score at the center exceed the average of the endpoint scores by $\gg nm g^{2^{-j}}$. The decrease is of order (6), and the strict midpoint inequality gives a jump or continuous downward turn in the open interval by [ResonantTurns §2](ResonantTurns.md). The estimate also works inside a slightly smaller interval by first choosing $A/2$ large enough.

Distinct selected $\beta_j$ have a fixed positive gap. Each positive value occurs at most twice, and $\beta_{R-2}>0$. This proves the count and disjointness. One can choose $R$ arbitrarily large by [HoleRounds §7](HoleRounds.md). The strict comparisons of §1 persist on an open area interval, since the functions $A_j,B_j$ of $b$ are continuous and strictly increasing for small $b$ and the relevant record list on any compact interval is finite. The proofs are uniform on a smaller compact interval, either by the strict margins or by subsequence extraction.

Use such an interval of positive length. The integers $m$ with $1-\alpha n/m^2$ in it form a block of length $\asymp\sqrt n$. Divide into $r$ comparable blocks and apply the translated convergent grids of HoleWidth §6 to $m/s$ just below an integer, putting $k=2\lceil m/s\rceil$. This gives $g\asymp r/m$ with $g\le m^{-\epsilon}$ throughout the stated range, after choosing $c_\epsilon$ sufficiently small. The different $m$ give disjoint side intervals since $g=o(1)$, and all separations are interior by translation averaging on a slightly dilated triangular lattice. This proves Theorem 3. $\square$

## 7. When two rounds give the same threshold

Suppose $\beta_{j-1}=\beta_j>\beta_{j+1}$ with $1\le j<R$. Write $a'=j-1$, $i=i(a')=i(j)$, $p=p_i$, $q=q_i$. Then $i$ is even. Indeed $W_j/W_{j-1}>1.99$ whereas $D_{i-1}/D_i=1+1/s$ for odd $i$. Thus $p,q$ are odd. We prove that for each fixed
$$
                       0<c_0<\frac{4pq}{(p+s q)^3}
$$
at $u=\beta_jg-c_0g^2$ the deficit for both optima in (5) is
$$
                         \asymp m g^{2^{-a'}}.                     \tag{21}
$$
For the lower bound use (7) if $a'=0$, and otherwise the term for $a'-1$ in $T(u+Hg^2)$ since $\beta_{a'-1}>\beta_{a'}$. The latter follows from the absence of triples.

For the upper bound take the cuts of §3.1 for $a'$. On the vertices **outside** $S_{a'}$ use the exact alternating displacement of [AlternatingCuts §2](AlternatingCuts.md) in place of (12). Use parity opposite to $(2m-k+2pm-qk)/2$ modulo two. Its verification there uses (11), the increment tests for $N$ and the fact that an increase of $N$ on either elementary diagonal is at most one. This last property holds by the common formula in §3.2 since $q\ge1$ is fixed and the shifts by multiples of $z$ remain separated. Thus the proof applies also to the last positive records and the cuts here. It places these exterior sites in side
$$
    m+q\lambda=\alpha k-p\big(\alpha-\sqrt{1-(1/2+\lambda)^2}\big)
          =m+\beta_jg-\frac{4pq}{(p+s q)^3}g^2+O(g^3).
$$
The displacements have magnitude $O(g)$. The equality follows by the expansion in AlternatingCuts, or by expanding the square root through its quadratic term.

All earlier sites outside $S_0$ up through round $a'$ are interior with fixed margin. Give them just the marked moves of [HoleRounds §2](HoleRounds.md), using $t_{a'}=C\sqrt g$ when $a'>0$, recursively taking $t_l=C\sqrt{t_{l+1}}$ backwards to $l=1$. For $C$ large, the squared gain from an earlier end against a later one pays for its entire later displacement, including an exterior displacement $O(g)$. Edges of the same earlier round use the projection test, and all edges wholly outside use the alternating construction. If $a'=0$ there are no earlier moves. The largest displacement is $O(g^{2^{-a'}})$. The same selection argument as §4 gives the upper bound in (21). There is strict slack in side, giving the same comparison for the right trace.

At $u=\beta_jg-2H g^2$ the two bounds in (5) both have order $m g^{2^{-j}}$. In particular this is the correct larger scale even when the smaller one in (21) is bounded. On the path in Theorem 2 the deficit already has that larger order at the point in (21). This shows explicitly where the path ceases to approximate the optimal loss to within constant factors. It also proves the necessity of permitting a shift of order $g^2$ in (5) with the uncorrected thresholds (3).

### How many repeated choices can occur?

As $b\downarrow0$ we have
$$
               W_j=(1+o(1))\,2^j W_0
$$
uniformly in $j$, since $2^{-j}A_j,2^{-j}B_j$ stay between the two initial values. Whenever, for example,
$$
                      1.04 < W_j/D_{2l} < 1.10
$$
at an index with $j+1<R$, we have $\beta_j=\beta_{j+1}>0$. Indeed $W_{j+1}/W_j<2.01$ and $D_{2l-1}/D_{2l}=(3+s)/2$. The even records form the geometric progression $D_0(2+s)^{-l}$. The ratio $\log 2/\log(2+s)$ is irrational, since a positive power of $2+s$ equal to a positive power of 2 contradicts the field norm. The multiples of this irrational ratio visit every fixed open subinterval of the circle in bounded gaps, uniformly in the starting point, by density and a finite covering of the circle. Apply this to $\log(2^j W_0/D_0)$ modulo $\log(2+s)$ using a slightly smaller interval of ratios. On $0\le j\le R/2$ we have $2^j W_0\to0$, so the record indices obtained are positive. Thus the number of repeated positive choices is $\gg R$ for all sufficiently large $R$. They correspond to different thresholds since triples are excluded. The population selection in §6 applies again.

## 8. Scope

This gives several distinct rapid decreases with increasing powers of the population, in one interval of width $O(g/n)$ in separation. In particular, the number of repeated choices with the divergent ratio in §7 can grow by choosing successively smaller fixed area deficits. All the estimates on the global value use arbitrary competing configurations. The continuous path shows that contact geometry and the unshifted orders alone permit all these scales in one motion. At a repeated choice it remains necessary to resolve the narrower comparison between the displaced thresholds of §7, including competitors that can gain separation by moving the first layers. Even a divergent ratio of deficits across this comparison does not count a true jump.

[FoldedCuts](FoldedCuts.md) extends (21) to a strictly larger range at every fixed positive width surplus. In particular the alternating packing there can be continued through the nominal second-order threshold with the same labels.

For the finite indexing tests run

~~~sh
g++ -std=c++17 -O2 -Wall -Wextra -Werror scripts/weighted_flux/one_resonance.cpp -o /tmp/one_resonance
/tmp/one_resonance
~~~

These six grids begin with disk omissions. They use the actual projected lattice levels on each round, two opposite small translations in the unsmoothed formulas, both parities, repeated records and the case $q=0$. There are 94,802,308 edge tests with repetitions. The convolution, the bounds for arbitrary competitors and the derivatives of the score use the analytic proof. No extremum over packings is inferred from the tests.
