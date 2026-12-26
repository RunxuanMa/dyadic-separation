# Many sharp losses for every sufficiently large population

Use $Q,s,\alpha,\rho_a,\mathcal E,V_a,H_a,\tau_a,f_a,B_a$ from [WeightedSurface](WeightedSurface.md). For $a=\alpha n/\ell^2\in[1-\delta,1]$ define
$$
 \mathcal B_n(\ell)=\tfrac12 n^2\mathcal E(\rho_a)
                         +n(1+1/s)\ell B_a,\qquad
 d(X,\ell)=1+\left(\frac{\mathcal B_n(\ell)-S(X)}n\right)_+ .
$$
Here $\ell$ is the reciprocal of the required spacing. The sum $S$ is measured in the unit square, over unordered pairs. Write $F_n$ for its maximum subject to the spacing. All constants are absolute unless marked otherwise. We can reduce $\delta>0$ from the weighted theorem.

**Theorem 1 (upper bound and localization).** For every $X$ of separation at least $1/\ell$,
$$
 S(X)\le\mathcal B_n(\ell)+Cn,\qquad
 \operatorname{dist}(2\ell,\mathbb Z)+\operatorname{dist}(2\ell,s\mathbb Z)
                        \le C d(X,\ell)^2/\ell .                  \tag{1}
$$
If $|m-\ell|\le1/8$ for an integer $m$, then
$$
       d(X,\ell)\ \ge\ c\min\left(\sqrt\ell,\,
                            ((m-\ell)_+\ell^2)^{1/5}\right).       \tag{2}
$$
In particular, for bounded $d$, on the side of **increasing** spacing beyond $1/m$, the permissible excess of the spacing is only $O(m^{-4})$. The term $(m-\ell)_+$ in (2) has a specified sign.

**Theorem 2 (all populations).** Fix a positive integer $r$. For every sufficiently large $n$ there are $r$ different integers $m\asymp\sqrt n$ at which
$$
             |F_n(1/m)-\mathcal B_n(m)|\le C_r n.                  \tag{3}
$$
Their separations lie in the interior of the feasible interval. For $0<\sigma\le m$ the same $m$ satisfy
$$
 F_n(1/m)-F_n\!\left(\frac1{m-\sigma/m^2}\right)
                     \ge n\,(c\sigma^{1/5}-C_r).                 \tag{4}
$$
For example, each of $r$ disjoint spacing intervals of width $O_r(n^{-2})$ has a decrease at least $n$ if the implicit width constant is chosen large enough. Also, for any fixed $0<\epsilon<1/5$ there are $\gg_\epsilon n^{\epsilon/2}$ disjoint intervals of width $O(n^{-3/2})$ with decrease $\gg n^{11/10}$.

A decrease in (4) may include continuous variation. The result gives no count of genuine jumps in these intervals. It concerns the original value function at one and the same $n$. All quantifiers in (1) and (2) cover global competitors as well as the optimal configurations.

The later [reflected path estimate](ReflectedFans.md) removes the power of $d$ in the critical width for $d\le\sqrt m/\log^B m$, and gives a stronger all-population version of Theorem 2. [Diagonal channels](DiagonalChannels.md) treats the case $m<\alpha k$ with a specified range of hole sizes.

## 1. Linearizing the distance sum

Let $\mu$ be the empirical probability measure of $X$. For $\nu=\mu-\rho_a\,dx$ the kernel gives $\mathcal E(\nu)\le0$ by conditional negative definiteness. For completeness, $|x|$ in the plane is a positive constant times the integral over unit directions of $|x\cdot e|$, and on the line distance is the integral of the squared differences of half-line indicators. Pairing each squared difference against a zero-mass measure twice gives minus twice a square. Consequently
$$
 S(X)=\tfrac12 n^2\mathcal E(\rho_a)+n^2\int (V_a-\tau_a)\,d\nu
                                      +\tfrac12 n^2\mathcal E(\nu).
$$
We have $\int (V_a-\tau_a)\rho_a=a^{-1}\int_Q f_a$. For the sites one may bound $V_a-\tau_a$ above by $f_a$. Since $n/a=\ell^2/\alpha$, applying [WeightedSurface (1)](WeightedSurface.md) to $Y=\ell X$ gives
$$
                 S(X)\le\mathcal B_n(\ell)+Cn-cn\mathcal D.
                                                                    \tag{5}
$$
Thus $1+\mathcal D\le C d$, where $d=d(X,\ell)$. In particular the sum of all triangle and wall errors in an outer strip of any one side of width $\ell/5$ is $O(d)$, with $O(d)$ exceptional unit neighborhoods. Indeed $f_a$ is bounded below there. We always work in the axis order selected by the weighted estimate. Enlarge the square by $O(\ell^{-4})$ as there, writing the side as $\ell$ for now, and use coordinates $[0,\ell]^2$. All conclusions on $\ell$ below absorb this perturbation.

## 2. Two long strips

For the arithmetic estimates we may suppose $d\le c_0\sqrt\ell$ for a sufficiently small absolute $c_0$. Otherwise (1) and (2) hold immediately after adjustment of constants. In the horizontal region
$\ell/20\le y\le 3\ell/20$ choose a full-width strip of height $H\asymp\ell/d$ in which the **total** local error is at most a sufficiently small absolute $\epsilon_1$. Include a buffer of width 100 at both ends in the $y$ direction. This is possible by dividing the region into $\lceil C_1d\rceil$ equal parts for large fixed $C_1$, counting every exceptional window with weight at least one and taking fixed enlargements. The total cost of all parts is $O(d)$ by bounded overlap. The chosen strip has no exceptions. Make the corresponding choice independently in the vertical region $\ell/20\le x\le3\ell/20$.

We describe the horizontal strip. The argument for the vertical strip uses the other pair of walls. In the saturated set project the shallow points to the vertical walls and reflect, as in [SurfaceMatching §1](../square/SurfaceMatching.md). In the strip this gives a triangulation of the plane band, periodic in the horizontal direction, with
$$
 \sum_T b(T)\le C\epsilon_1,\qquad
 b(T)=\max_{e\subset\partial T}\big||e|-1\big|                       \tag{6}
$$
over each horizontal period of length $2\ell$. Here and below the buffer can be shrunk by a fixed amount at each use. The construction is local. The two reflected fans at a shallow point are supplemented by the triangles joining each adjacent deep point to its image. All stars are then six-valent. At a dense wall the two fans already fill the star. All these triangles are small perturbations of the unit equilateral triangle with error bounded by a constant times the local errors before reflection, and their circumdisks strictly exclude other sites. This is precisely the local fan argument of SurfaceMatching, which needs no information about the part outside the buffered strip. Projection changes only the normal coordinate of each shallow point.

Develop the triangles by the orientation preserving piecewise affine map $P$ to unit triangles of the standard triangular lattice $\Lambda$ with horizontal unit step. The strip is simply connected, and the six-valent condition makes continuation around each star single-valued. One can develop along paths in the strip with the buffer supplying all stars met by the paths. Across a common edge the two gradients differ by $O(b(T)+b(T'))$, and on each triangle $\operatorname{dist}(\nabla P,SO(2))\le C b(T)$. The reflections about the two walls become lattice reflections. For the staggered wall the mirror is the perpendicular bisector of a horizontal unit edge joining two deep points in the developed image. For the dense wall it runs along unit edges. Choose the orientation of $\Lambda$ so that these axes are vertical in the horizontal-strip construction, horizontal in the vertical-strip construction. More explicitly, align the first wall, then use (6) along simple paths across a period to keep $\nabla P$ within $C\epsilon_1$ of $I$. The second mirror has the same direction by the discrete mirror directions. The two reflections give a translation, so the same bound on the gradient holds on the entire strip by periodicity. In particular $P$ is injective and bi-Lipschitz there by integration on straight segments.

Vertical reflection lines of this lattice have horizontal coordinates in a translate of $\tfrac12\mathbb Z$ and horizontal reflection lines have vertical coordinates in a translate of $\alpha\mathbb Z$. This follows at once from the rows of sites at heights $\alpha j$, with horizontal phase $j/2\bmod1$. Let $M/2$ be the distance between the images of the two vertical walls, and $\alpha k$ the analogous distance in the other strip. Consider a horizontal segment across the first strip meeting triangles with sum of $b(T)$ at most $C/H$, together with the local wall errors at its ends. Such segments exist in any fixed positive fraction of its height by integration, since each triangle has bounded diameter. Its gradients are $I+O(1/H)$ all along it by comparison starting at the wall. The horizontal derivative of $P_1$ there is $1+O(b(T)+1/H^2)$, using the quadratic error of the cosine. Integrating and using the other strip as well gives
$$
     |M/2-\ell|+|\alpha k-\ell|\le C(H^{-1}+\ell/H^2)\le Cd^2/\ell .          \tag{7}
$$
This proves (1). When $|\ell-m|\le1/8$, $M=2m$ by the choice of $c_0$.

## 3. A one-sided estimate on integer rows

We retain the horizontal strip. The case $d\ge c_0\sqrt\ell$ is already covered. Write its height as $H$, shift the bottom to coordinate zero, and translate the image so that $P_1=0$ at the left wall. Define
$$
           U=P-\operatorname{diag}(m/\ell,1)(x,y)^t .
$$
This vector field is periodic in $x$ with period $2\ell$, the first component odd about $x=0$ and the second even. All integrals in the next estimates are on one period of the strip. We have
$$
      \int |\nabla P-I|^2\le C d,\qquad
      \int|\operatorname{sym}\nabla U|\le C d.                      \tag{8}
$$
Here is a direct proof of the first estimate. Partition into horizontal and vertical bands of widths between one and two. Sum $b(T)$ in fixed enlargements of each band, including the local errors at the wall for horizontal bands. Denote the sums by $r_j,c_i$, respectively. Each family has total $O(1)$ by (6). Within each horizontal band the gradient is within $C r_j$ of $I$, by starting at a wall. In a vertical band compare to a crossing with a horizontal band having $r_j=O(1/H)$. This gives $C(c_i+1/H)$ as another upper bound. These comparisons can use a simple chain of adjacent triangles along a segment in the enlarged band. Integrating the product of the two bounds gives $C(1+\ell/H)\le Cd$. For the second estimate use the identity
$$
 2\operatorname{sym}(\nabla P-I)=
 (\nabla P)^t\nabla P-I-(\nabla P-I)^t(\nabla P-I).
$$
The metric term is controlled by (6), and the affine correction has integral $O(Hd^2/\ell)=O(d)$ by (7).

Choose the additive constant of $U_2$ suitably. Then
$$
                        \int |U|\le C\ell d^2 .                    \tag{9}
$$
Indeed $U_1=0$ on the left wall and $\int |(U_1)_x|\le Cd$, giving $\int|U_1|\le C\ell d$. Choose a smooth nonnegative averaging kernel on the height interval, compactly supported with integral one, bounded by $C/H$ with derivative bounded by $C/H^2$. Subtract from $U_2$ its vertical average $v(x)$ against this kernel. The remainder has integral norm at most $CHd$ using $(U_2)_y$. The total variation of $v$ over a period is bounded by
$$
 C d/H+C\ell d/H^2,
$$
by writing $(U_2)_x$ as the off-diagonal symmetric sum minus $(U_1)_y$ and integrating by parts. Choosing the constant to make $v$ vanish somewhere, the contribution of $v$ to the integral norm is $O(\ell H(d/H+\ell d/H^2))=O(\ell d^2)$.

We use the weak $L^1$ estimate for the gradient of a compactly supported planar Lipschitz field $Z$,
$$
 |\{|\nabla Z|>t\}|\le C t^{-1}\int|\operatorname{sym}\nabla Z|.     \tag{10}
$$
For clarity, if $E=\operatorname{sym}\nabla Z$, then
$\Delta Z_i=2\sum_j\partial_j E_{ij}-\partial_i\operatorname{tr} E$.
Thus each gradient component is a sum of constant multiples of $\partial_k\partial_j\Delta^{-1}$ applied to components of $E$. These have $L^2$ norm at most one as operators by Fourier transformation. Off zero their kernels are second derivatives of $(2\pi)^{-1}\log |z|$ with gradient bounded by $C|z|^{-3}$. To recall the weak estimate, for an input $g\in L^1\cap L^2$ take maximal dyadic squares of average $|g|>t$ and replace $g$ there by its averages. The replacement has squared integral at most $4t\|g\|_1$ by differentiation and maximality. The enlarged squares with triple side cover at most $9\|g\|_1/t$ area. Off them each subtracted mean-zero piece has image of integral norm at most a constant times its own integral norm, by subtracting the kernel at the square center and integrating the gradient bound. The sums converge by the disjoint $L^2$ decomposition and the integral bound off the enlarged squares. Chebyshev gives (10).

Cut off the periodic extension of $U$ in $[-\ell,2\ell]\times[0,H]$, retaining $[0,\ell]\times[H/5,4H/5]$ and a fixed-width enlargement. Use derivatives at most $C/H$. By (8)–(10) the weak $L^1$ bound there is $Cd^3$. Layer integration up to $K/H$ gives, for every fixed $K$,
$$
        \int_{\rm retained}\min\{|\nabla U|^2,K^2/H^2\}
                                  \le C_K d^3/H.                  \tag{11}
$$

We now use complete rows of the developed lattice. There are $\gg H$ horizontal unit-step rows crossing the whole image width $m$, inside the retained part, with both ends at lattice vertices on the two mirrors. To verify this, choose two horizontal segments in the physical strip at heights in $[H/4,H/3]$ and $[2H/3,3H/4]$ as in §2. Along each the oscillation of $P_2$ is $O(\ell/H)=O(d)$. At the left wall their images are separated by at least $H/4$ since $\nabla P$ is uniformly close to $I$. By decreasing $c_0$, $d/H$ is sufficiently small. The two images, which are graphs over the full width since $(P_1)_x>0$, enclose a full rectangle of height $\gg H$. Use its middle half. Each second row there starts on the left mirror, and ends on the right mirror since the width is an integer. The inverse images of the rows are edge paths, including at a mirror vertex. Every triangle incident with them lies in the region of (11), or its reflected copy within the fixed enlargement.

By (6) and bounded multiplicity at least a fixed positive fraction of those rows have incident $b(T)$ sum at most $C/H$ and the same bound for the local errors at the end mirrors. Each local error can be used only boundedly many times by bi-Lipschitz control. On each such row the incident gradients of $P$ are within $C/H$ of $I$ by starting at a mirror. By (7) this also bounds $\nabla U$. Choose $K$ accordingly in (11). Each horizontal step of the image has inverse vertical increment $v_e$ with
$$
 |v_e|\le C|\partial_x U_2|
$$
on either inverse triangle, by the two by two inverse formula. Each triangle has area bounded below and occurs boundedly often. By (11) one complete row therefore has
$$
                     \sum_e v_e^2\le C d^3/H^2\le C d^5/\ell^2 .
$$
Its endpoints in the physical strip are projected shallow sites. All its other vertices are unprojected since they stay at distance greater than $1/4$ from the vertical walls by the gradient bound. Undoing projection leaves the vertical increments unchanged, the horizontal increments positive and the total width at most $\ell$. The original saturated set has separation at least one, so
$$
            \ell\ge\sum_e\sqrt{1-v_e^2}\ge m-\sum_e v_e^2 .
$$
This proves (2), including the case when some added sites occur on the row. The small perturbation of the walls changes the last bound by $O(\ell^{-4})$, absorbed since $d\ge1$.

## 4. Filling the exterior at a resonance

Suppose $m$ is an integer, $a=\alpha n/m^2\in[1-\delta,1]$ and there is an integer $k$ with
$$
                   0\le m-\alpha k\le R/m,\qquad 1\le R\le m^{1/2}.
$$
In $[0,m]^2$ take the triangular rows of heights $j\alpha$, $0\le j\le k$, with abscissas $i+(j\bmod2)/2$ between zero and $m$. This is a subset of a unit triangular lattice. Recenter and rescale to $Q$, and call the result $Z$. For large $m$, $|Z|\ge n$ since $|Z|=m^2/\alpha+(1+1/s)m+O(1+R)$. We have
$$
 \sum_Z f_a=\frac{m^2}\alpha\int_Q f_a+(1+1/s)m B_a+O(1+R).          \tag{12}
$$
Along each row use trapezoidal quadrature with the endpoint correction $1/2$ at each end for integer rows and zero for half-offset rows. The error is $O(1/m)$ per row in the sum since the restrictions are convex with bounded slopes. Indeed the error on an interval of mesh $h$ in the integral is at most $h^2$ times the variation of the derivative there, and the missing half cells use the Lipschitz bound. The row integrals as a function of height are also convex with bounded slopes. Their trapezoidal sums give $m B_a$ in endpoint corrections, up to $O(1+R)$ including the missing top height at most $R/m^2$ in scaled units. The two vertical sides together give $m B_a/(2\alpha)+O(1+R)$ by summing over every second row. This proves (12).

Retain the $n$ sites with highest $V_a$, breaking ties arbitrarily, and denote them by $X$. For any sublevel set of $V_a$ in the square the lattice count differs from $m^2/\alpha$ times its area by $O(m)$ uniformly, by the $O(1/m)$ boundary band of a convex set in $Q$. This applies to $Z$ since the next lattice row lies above the top wall. Thus only $O(m)$ sites need be changed from $Z\cap H_a$. The change of the sum of $V_a-\tau_a$ from the right side of (12) costs $O(1)$ in addition to its existing error. In fact all the changes are at levels within $C/m$ of $\tau_a$. On every ray the derivative bounds of [WeightedSurface §1](WeightedSurface.md) show that for levels near the threshold the area increment per unit level lies between fixed positive constants. The hole and these nearby sublevel sets lie strictly inside the square. Intervals extending below the minimum can be truncated there, in which case all sites below the threshold are already in the allowed band. Taking $C$ large enough overcomes the $O(m)$ counting error on either side.

For this $X$ one also has $|\mathcal E(\nu)|=O(m^{-2})$. To check this, spread its empirical measure over centered fundamental cells of diameter $O(1/m)$. The resulting density equals $1/a$ on their union and differs from $\rho_a$ in $L^1$ by $O(1/m)$ by the same boundary count and site changes. The potential of the difference between empirical and spread measures has Lipschitz constant $O(1/m)$. Indeed at distance $O(1/m)$ from an observation point there are boundedly many sites and the gradient contribution is $O(m^{-2})$. For all other cells use the diameter times the reciprocal distance to bound the change of a unit vector. The sum of reciprocal distances divided by $n$ there is uniformly bounded by annular counting. This also bounds the potential across the sites by continuity. The density discrepancy contributes $O(1/m)$ to the Lipschitz constant. Finally $\nu$ integrates any Lipschitz function to $O(1/m)$ times its Lipschitz constant by the same spreading, with constants subtracted. Apply this to its own potential. The exact expansion in §1 and (12) prove
$$
                  F_n(1/m)\ge\mathcal B_n(m)-Cn(1+R).             \tag{13}
$$

## 5. Several resonances for one population

Restrict $m$ to the interval on which $1-3\delta/4\le\alpha n/m^2\le 1-\delta/4$. Its length is $\asymp\sqrt n$ with absolute constants. For any $1\le r\le n^{1/8}$ divide it into $r$ successive equal parts. In each part there is an integer $m$ with
$$
                     0<\{m/\alpha\}\le C r/\sqrt n .
$$
For a direct proof, in any consecutive block of $L$ integers choose a reduced approximant $p/q$ to $1/\alpha=2/s$ with $cL\le q\le L$ and $|1/\alpha-p/q|\le C_0/q^2$. Take $p/q=2k'/M'$ from $M'+s k'=(2+s)^j$ and reduce. The gcd before reduction is at most two, consecutive unreduced denominators have bounded ratio and the norm is one. From the first integer of the block the next $q$ residues including the initial one lie within $C_0/q$ of a translated complete grid of denominator $q$. Take a grid point in $[(C_0+1)/q,(C_0+3)/q]$. This gives the stated one-sided approximation, for large $L$. Thus (13) applies with $k=\lfloor m/\alpha\rfloor$ and $R=O(r)$ at each of the selected integers.

We compare the upper terms in (5) at $m$ and $\ell=m-\sigma/m^2$, $0<\sigma\le m$. Both parameters have $a$ bounded away from one and in $[1-\delta,1]$. In particular the spacings are strictly feasible, by translating a triangular lattice of a slightly larger spacing and taking the average count. The energy $\mathcal E(\rho_a)$ is nonincreasing in $a$ by inclusion of the constraint sets. Also $B_a$ changes by at most $C|a-a'|^{1/2}$ for a change to $a'$ in this range. Here are details. Put $\Delta=|H_a\triangle H_{a'}|$, $g=(\mathbf1_{H_{a'}}-\mathbf1_{H_a})/a$ and $u=\rho_{a'}-\rho_a$. Then $\|u-g\|_1\le C|a-a'|$ and
$$
 c\Delta^2
 \le \int_Q[(V_{a'}-\tau_{a'})-(V_a-\tau_a)]g
 \le \mathcal E(u)+C|a-a'|\le C|a-a'| .
$$
The first step uses the threshold signs and the upper area bound on a level band from the radial derivative estimates. The second uses $\int u=0$ and the bounded thresholds. Hence the potential changes uniformly by $O(|a-a'|^{1/2})$, and so does the threshold by the lower area bound per unit level for each fixed potential. This proves the assertion for $B_a$. In our comparison $|a-a'|=O(m^{-2})$, so $\mathcal B_n(\ell)\le\mathcal B_n(m)+Cn$.

Combining (2), (5) and (13) proves (3)–(4) with $C_r=C(1+r)$. The intervals are disjoint since their reciprocal endpoints are within $1/m$ of distinct integers. With $r=\lfloor n^{\epsilon/2}\rfloor$ and $\sigma=m$ the positive term of (4) dominates $C_r$ as soon as $\epsilon<1/5$. This proves the last assertion of Theorem 2. $\square$

## 6. What remains for jumps

On any one of these intervals write $D_{\rm cont}$ for the integral of $-F_n'$ over its smooth pieces. The finite-piece theorem in Paper II identifies the rest of the decrease with genuine right drops, accounting for the endpoints by including the left endpoint and excluding the right. In particular (4) gives a lower bound for this sum **plus** $D_{\rm cont}$. Neither the weak gradient estimate (11), which refers to spatial derivatives, nor the width estimate bounds $D_{\rm cont}$. The central hole breaks some of the rows and the long reflected diagonal paths used in [MovingPeak](MovingPeak.md). The proof above keeps many complete horizontal rows but does not continue diagonal paths across that hole.
