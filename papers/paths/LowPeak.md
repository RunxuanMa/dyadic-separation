# The low peak and strict improvement at the right endpoint

Use the parameter 39 family of [TwoPeaks](../square/TwoPeaks.md) and put
$$
 z=(9+\sqrt3)/39,\quad L=1-3z,\quad e=4z-1,\quad
 \theta=39/(4\sqrt3),\quad K=1/e,\quad c_*=39\sqrt3/128 .
$$
Write $r_1=1/z$, $\mu_1=\theta(r_1-1)-r_1$ and $\mu_4=\theta(K-1)-4K$.
We work with the strict separation test for the **global** score, allowing inward wall displacements. The main point is that near a low-class optimizer one can increase all active lengths at once.

Put
$$
 C_z=z(4z-1)(1-3z),\qquad
 \mathcal H(r)=r_1-1+C_z(r-r_1)^2,\qquad
 \mathcal M(r)=\theta\mathcal H(r)-r .
$$
The function $\mathcal M$ is strictly decreasing on $[r_1,6.5]$. For $\mu_4\le m<\mu_1$ let
$$
 R(m)=r_1+\frac{2(\mu_1-m)}
                  {1+\sqrt{1-4\theta C_z(\mu_1-m)}} .
$$
Thus $\mathcal M(R(m))=m$. In particular $4.29<R(\mu_4)<4.30$. These inequalities and $\mathcal M'<-.8$ on the indicated domain follow directly from $1.73205080<\sqrt3<1.73205081$.

**Theorem.** For unit separations $s$ let $\mu(s)=N(\ell s-1)/B$. Let $F_n^{\rm lo}(s)$ denote the score maximum with an aligned matching of error at most $1/30$ and $r_k\le7$ in the sense of TwoPeaks, using actual separation in $r_k$. Uniformly for $a\le s$ with $\mu(s)\le\mu_1-\delta$, for each fixed $\delta>0$ in the nonempty range,
$$
 F_n^{\rm lo}(s)-S(X)=-c_*\min\Phi\,R(\max(\mu(s),\mu_4))+o(1).
                                                                    \tag{1}
$$
On this interval $F_n^{\rm lo}$ is Lipschitz in $\mu$ with a constant depending only on $\delta$ for sufficiently large $k$. In particular at the actual endpoint $b$ of the high class we have
$$
             F_n(b)=F_n(b+),\qquad
             F_n(b)-S(X)\longrightarrow S_{\rm lo}
                         :=-c_*\min\Phi\,R(\mu_4) .                \tag{2}
$$
In fact the whole terminal part from $\Gamma(s)\ge\Gamma_*+\eta$ up to $b$ in [Endpoint §6](Endpoint.md), and the portion above $b$ up to $\mu_1-\delta$, have no jumps. Here $\eta>0$ is fixed. The result makes no claim in a vanishing neighborhood of the largest feasible separation parameter $\mu_1$.

## 1. A sharp sliding-window variance inequality

Let $1/4<z<1/3$. A positive measure $\rho$ on the circle of length one has mass $r>1/z$. Write
$$
 u=rz-1,\quad W(t)=\rho((t,t+z]),\quad d(t)=W(t)-rz.
$$
Suppose $W\ge u$ almost everywhere and $r/u>2/z$. Then
$$
 \int d^2\le \mathcal H(r),\qquad
 \text{at equality there is a point }\xi\text{ with }
                       \int_{\xi-z}^{\xi}d(t)\,dt=1-z .            \tag{3}
$$
The expression on the right of the first inequality is defined above with $r_1=1/z$. In the application $r_1<r\le6.5$ implies the mass ratio assumption, since $6.5z<2$.

### 1.1 Finite supports

Divide by $u$ and write $P=r/u$. On a fixed finite support the feasible weights of mass $P$ with each window carrying at least one form a compact polytope. Use just the windows with neither endpoint on a support point. There are only finitely many incidence vectors and they test exactly the almost everywhere condition. Maximizing the convex integral of the square of the window mass reduces to vertices.

At a vertex call a positive position free if no tight window contains it. If every positive position belonged to a tight window, every window would have mass at most two. Indeed each position in a window belongs to a tight window of the same length, which therefore contains the whole prefix or the whole suffix up to and including that position. All such prefixes have mass at most one and are nested, and likewise for the suffixes. This contradicts the mean $Pz>2$. There is exactly one free position since two free weights could be perturbed oppositely.

Cut the circle at the free position and remove the free and the zero coordinates from the list. Every tight window picks a consecutive segment of the remaining linearly ordered positions. The tight equations have full column rank on those remaining coordinates. Otherwise a nonzero null vector could be extended by the free coordinate to preserve the total and would permit both signs of small perturbation. Express the tight sums as differences of prefix sums equal to one, starting the prefix list at zero. Their graph on prefix indices is connected by full rank. Consequently each prefix sum is integral. Every nonfree positive weight equals one because it is in a tight sum.

Retain just one unit of the free weight if necessary for covering and remove it entirely otherwise. If the free weight is below one, every window already contains another position. We obtain an inclusion-minimal covering by $h$ unit atoms plus all the remaining $P-h$ mass at one point $\xi$, possibly a retained point. Every retained position has a witness window of mass one. Thus the unit covering has window function $U$ between one and two, and $h\ge4$. In particular
$$
                    \int U^2=3hz-2 .
$$

For a measure $\nu$ of mass $p$ let
$$
 I(\nu)=\iint\min(\operatorname{dist}(x,y),z)\,d\nu(x)d\nu(y)
             =zp^2-\int W_\nu^2 .
$$
The identity follows by measuring the intersection of two intervals of starts. The potential of the unit covering at $\xi$ for this kernel equals the integral of $U$ over the starts whose windows omit $\xi$, hence is at least $1-z$. We obtain
$$
 \begin{aligned}
 I(\rho/u)&\ge zh^2-3hz+2+2(P-h)(1-z)\\
           &=2(1-z)P-6+12z+(h-4)(zh-2+3z).
 \end{aligned}                                                     \tag{4}
$$
The final product is nonnegative and is strictly positive at $h\ge5$ since $8z>2$. On returning to the original scale,
$$
 \int d^2\le z(1-z)r^2-2(1-z)ru+(6-12z)u^2
                =1/z-1+z(4z-1)(1-3z)(r-1/z)^2 .
$$
At equality $h=4$ and $U=1$ on almost every start omitting $\xi$. Thus $d=-1$ there and the second assertion of (3) follows from $\int d=0$. The bound is attained by a symmetric cover at $0,\ \pm(1/2-z),\ 1/2$, with all surplus at zero. The two gaps shorter than $z$ touch zero, so every window containing two atoms of the cover contains zero up to endpoint conventions.

### 1.2 Arbitrary measures and equality

First smooth by positive approximate identities, then mix in an arbitrarily small proportion of the uniform measure of mass $r$. The latter creates strict room in the window bound. Approximate by finite masses on sufficiently fine partitions, retaining the total and the bound. For each fixed smoothed density this is possible uniformly in the window since only the two endpoint cells incur error. The resulting sequence converges weakly and its window functions converge in $L^2$ by bounded convergence, since the limiting measure charges the two endpoints for at most countably many starts. This proves the inequality.

At equality, decompose each approximant into a convex combination of its finite-support vertices. The mean squared $L^2$ distance of the vertex windows from the approximating window is the mean of their squared norms minus the squared norm of the approximating window. This tends to zero by the upper bound. Select a vertex in each decomposition with window converging in $L^2$ to $W$. Its variance tends to equality. The integer $h$ is then four eventually by (4), and the integral in (4) over starts omitting the free point tends to $1-z$ in unit-cover units, since $P-4>0$. Passing to a converging subsequence of free points proves the equality assertion of (3). For an even measure both $\xi$ and $-\xi$ satisfy it by reflection.


## 2. The limiting optimal score in the low class

All remaining sections use $z=(9+\sqrt3)/39$. Take any sequence of the indicated separations with $\mu(s)\to m\in[\mu_4,\mu_1)$. For every low competitor take limits in [TwoPeaks (2)–(5)](../square/TwoPeaks.md). The limiting parameter $r$ is below $6.5$ by that note. The limiting measure $\rho$ is even by the oddness of the projection. Its window difference $d$ satisfies $d\ge-1$ almost everywhere, and
$$
            m\le\lim\mu(\text{actual separation})
                    =\theta\int d^2-r .
$$
If $r>r_1$, (3) gives $m\le\mathcal M(r)$, whence $r\le R(m)$. If $r\le r_1$ the last inequality is strict. TwoPeaks (9) bounds the limiting score gain above by $-c_*\min\Phi\,R(m)$.

Here is the matching lower construction. Fix $r_1<r<R(m)$. Start from the four-atom equality example for (3). Increase the three small weights from $u$ to $u+\varepsilon$ at fixed total $r$, reducing the large weight at zero. Move the paired positions to $\pm(1/2-z+\varepsilon)$. For sufficiently small fixed $\varepsilon>0$ all gaps are less than $z$, and the variance still gives a separation parameter strictly larger than $m$ by continuity. The large weight still exceeds $u+\varepsilon$. Denote the new window difference by $d$.

On the grid $\mathbb Z/N$ approximate each of the paired positions by a mass index and its reflection $i\mapsto-1-i$. At each of $0,1/2$ use two reflected positions sharing the mass equally. Choose all physical positions so that their $\Phi$ values tend to $\min\Phi$. Indeed near a minimizer of $\Phi$ one may walk $\lfloor\sqrt k\rfloor$ horizontal steps to approximate any prescribed phase, by irrationality and $Z/N\to z$. The reflected indices have the same limiting value since $\Phi$ is invariant under simultaneous sign reversal by InfiniteJumps (5)–(7). The approximations can be made with distinct indices. Call this grid measure $\alpha_i$. Its $Z$ windows all have mass at least $u+\varepsilon$ eventually, since shrinking a window by the maximum cluster radius at both ends still leaves length greater than the largest limiting gap.

Use in this note the projection vectors
$$
 J_0=(1/(2v),1/(2h)),\qquad \bar J_0=(1/(2v),-1/(2h)),
 \qquad \theta_k=NB|J_0|^2/2 .
$$
For an odd potential $p_i$ place the displacement $B(J_0p_i+\bar J_0p_{Ti})$. Define
$$
 D_l=W_l^T(\alpha)-rT/N,\quad H=N^{-1}\sum D_l^2,\qquad
 p_{i+1}-p_i=\alpha_i-r/N+\theta_k(H-D_{Ti}^2)/N .                \tag{5}
$$
Here $W_l^h$ is the discrete window starting at $l$ of $h$ consecutive terms. The increments sum to zero and are invariant under mass reflection, so $p_0=0$ gives an odd potential. The displacement has zero wall normals. The centered correction in (5) sums to $o(1)$ on every interval, uniformly. Indeed the step functions $D^2$ have bounded supremum and variation, and the sampled step $T/N$ tends to the irrational $z$. For a fixed nonzero Fourier mode use the geometric series on each segment divided by $N$, then interval approximation and summation by parts. This also proves the same fact for all uniformly bounded families of bounded variation used below.

For a positive diagonal the new vector is
$$
    (v,h)+B(J_0(p_{i+1}-p_i)+\bar J_0(p_{Ti+T}-p_{Ti})).
$$
On the support of $\alpha$ the gain in its length is bounded below by a positive constant times $B$. Off that support the squared length is uniformly
$$
                 1+(2B/N)(\theta_k H-r+o(1))
$$
by (5) and $p_{l+T}-p_l=D_l+o(1)$. The horizontal components have slack of order $B$ by the long-window bound. The other diagonal orientation follows by reflection and the remaining pairs have fixed slack. The actual separation parameter tends to $\theta\int d^2-r>m$ and $r_k\to r<7$ by (5). In the score expansion TwoPeaks (9), the constant and centered regular increments in (5) have vanishing contribution by the same row averaging there, since $\Phi$ has mean zero. The atoms thus give gain tending to $-c_*\min\Phi\,r$. Let $r\uparrow R(m)$. This proves (1), including uniformity by compactness of the limiting parameter interval.

In particular for any sequence of maximizing low competitors with $\mu(s)\to m$,
$$
   r_k\to r=R(m),\qquad \mu(\text{actual separation})\to m,\qquad
    \int d^2=\mathcal H(r) .                                      \tag{6}
$$
Here $\min\Phi<0$ forces equality in the mass bound and hence in (3). We may use the point $\xi$ in (3) for each subsequential phase limit.


## 3. An improving velocity for every low maximizer

Fix a subsequence as in (6) and use the scaled square of side $\ell$. Put $\sigma$ equal to the actual separation in this square. Remove the wall normal components of the displacement, reflect, and represent the result by the odd $p_i$ just as in §2. Write
$$
 b_i=p_{i+1}-p_i,\qquad d_l^j=p_{l+j}-p_l,\qquad
 E_i=(v,h)+B(J_0b_i+\bar J_0 d_{Ti}^T),\qquad
 \alpha_i=\frac{|E_i|^2-\sigma^2}{2B} .
$$
Here $b_i$ denotes an increment, distinct from the endpoint $b$. We have $\alpha_i\ge0$, since restoring normals only increases the lengths of the two diagonal types. The edge from $i$ to $i+1$ is the positive diagonal in the reflected grid. Every actual diagonal, upon a reflection if necessary, is represented in this way. Inward retreats and their velocities will be put back on the original square below.

By TwoPeaks §2 the potential is bounded and $\sum |b_i|=O(1)$. We have uniformly
$$
 \alpha_i=b_i+\frac{\theta_k(d_{Ti}^T)^2-\mu(\sigma/\ell)}{N}
                       +O(|b_i|/N+1/N^2),\qquad |b_i|\le\alpha_i+O(1/N).
                                                                    \tag{7}
$$
This follows by squaring, since $(v,h)\cdot J_0=1$, $(v,h)\cdot\bar J_0=0$ and $B=O(1/N)$. In particular $\alpha_{-1-i}=\alpha_i$, $\sum\alpha_i\to r$, and the grid measures converge weakly to $\rho$ by the uniform segment averaging used in (5). For $j=T,Z$,
$$
                   W_l^j(\alpha)=d_l^j+r z+o(1)                 \tag{8}
$$
uniformly. Thus the grid function $d_l^T$ converges in $L^2$ to $d$. Pointwise convergence off the countably many limiting endpoints follows from weak convergence in (8), and the functions are bounded.

Choose a small fixed $\varepsilon>0$, to be specified, and put
$$
 \lambda=(z-\varepsilon)/u,\qquad
 w_i=\lambda\alpha_i-(\lambda\textstyle\sum_j\alpha_j-1)\zeta_i ,
                                                                    \tag{9}
$$
where $\zeta$ has total one, half at an index approaching $\xi$ in phase and half at its reflected index. The coefficient of $\zeta$ being subtracted is positive since $zr-u=1$. Thus $\sum w_i=1$, $w_i\le\lambda\alpha_i$, $\sum|w_i|=O(1)$. Set
$$
 \begin{aligned}
 q_l&=T/N-W_l^T(w),& L_l&=2\theta_k d_l^T q_l,&
 \bar L&=N^{-1}\sum_l L_l,\\
 \dot b_i&=1/N-w_i+(\bar L-L_{Ti})/N,&
 \dot p_0&=0,& \dot p_{i+1}-\dot p_i&=\dot b_i .
 \end{aligned}                                                    \tag{10}
$$
The increments are symmetric with zero sum. In particular $\dot p$ is odd, $\sum|\dot b_i|=O(1)$, and the corresponding wall normals vanish. The step functions $L$ are uniformly bounded in supremum and variation by (7)–(10). Consequently
$$
       \dot d_l^j:=\dot p_{l+j}-\dot p_l=j/N-W_l^j(w)+o(1),
                            \qquad j=T,Z,                         \tag{11}
$$
uniformly by segment averaging.

The margin available to all diagonals in this velocity is strictly positive. Indeed (3), (6) and (8)–(10) give
$$
       \lim(1+\bar L)
       =1+2\theta\big[-\lambda\mathcal H(r)+(\lambda r-1)(1-z)\big].
                                                                    \tag{12}
$$
Both reflected masses of $\zeta$ give the same integral by evenness of $\rho$. At $\varepsilon=0$ the last expression is $1-\theta\mathcal H'(r)=-\mathcal M'(r)>.8$. To see the identity, substitute $\lambda=z/(rz-1)$ and $\mathcal H(r)=1/z-1+C_z(r-1/z)^2$. Thus we can take $\varepsilon>0$ so the limit exceeds $.7$. On compact subintervals with $m\le\mu_1-\delta$ this choice can be made uniform since $u$ is bounded away from zero.

Give the points first the velocity $B(J_0\dot p_i+\bar J_0\dot p_{Ti})$ in the restored coordinates. Add to this velocity **on the actual square** a fixed multiple $C$ of the vector that would restore each wall normal, with both components at corners. This is a permitted one-sided velocity in the square. At points already on a wall that normal velocity is zero. We show that a sufficiently large fixed $C$ works on every active pair. Here a pair is active if its length equals the actual separation.

### 3.1 Diagonals

For a restored edge, let $\dot E_i=B(J_0\dot b_i+\bar J_0\dot d_{Ti}^T)$. Then
$$
 \frac{E_i\cdot\dot E_i}{B}
   = (1+O(1/N))\dot b_i+L_{Ti}/N+O(|b_i|/N)+o(1/N)
   \ \ge\ \frac{1+\bar L}{N}-C_1\alpha_i-o(1/N).                 \tag{13}
$$
In the equality use (11) and $B|\bar J_0|^2=2\theta_k/N$. In the inequality the factor of $\dot b_i$ is positive, so one uses $\dot b_i\ge-\lambda\alpha_i+(1+\bar L-L_{Ti})/N$ even on the support of $\zeta$. This sign is useful when the inserted mass is large.

For an actual active edge let $\nu$ be the sum of endpoint normal retreats on this edge, divided by $B$. The actual vector equals $E_i-R_i$, where each component of $R_i$ in the oriented reflected coordinates is nonnegative, with sum $B\nu$. Indeed the diagonal crosses no wall in its interior, and in either coordinate a boundary endpoint can only move towards the other endpoint. Both components of the actual vector are bounded above and below by positive constants. Therefore
$$
 \alpha_i=\big(2(E_i-R_i)\cdot R_i+|R_i|^2\big)/(2B)
                \asymp \nu
$$
with both sides zero if $\nu=0$. The change from $E_i$ to $E_i-R_i$ in its product with $\dot E_i$ costs $O(B\nu)$ after division by $B$. The extra velocity $CR_i$ contributes at least $c C\nu$ for a fixed $c>0$. Hence every active diagonal has length derivative at least $c_1 B/N$ for $C$ sufficiently large and some fixed $c_1>0$.

### 3.2 Horizontal edges

Use an actual horizontal edge in the original square, in the positive direction, with start $i$. Let $\nu$ be its total inward **horizontal** retreat divided by $B$. Its actual horizontal component is
$$
  2v+B(d_i^Z+d_{Ti}^Z)/(2v)-B\nu.
$$
The vertical component is $O(B)$ even at endpoints on a wall. For an active edge, $\sigma=1+O(B/N)$ and $2v=1+B/v$ give
$$
        d_i^Z+d_{Ti}^Z=-2+2v\nu+O(1/N).
$$
Consequently by (8), (9) and (11),
$$
          \dot d_i^Z+\dot d_{Ti}^Z
           \ge 2z-\lambda(2u+2v\nu)+o(1)
           =2\varepsilon-2v\lambda\nu+o(1) .
$$
The horizontal component of the velocity divided by $B$ is at least $\varepsilon/v+(C-\lambda)\nu+o(1)$. The product with the vertical component in the length derivative has size $O_C(B^2)$ before division. Thus these active lengths increase at rate at least $c_2 B$ for a fixed $c_2>0$, including those in the top and bottom rows. Every other type of pair has fixed slack. This proves simultaneous strict increase.

### 3.3 Scores and the right trace

The derivative of the score in this velocity, measured back in the unit square, has absolute value $O(1)$. At the original lattice $X$ use the primitive of [InfiniteJumps §2](../square/InfiniteJumps.md) with $2b$ there replaced by $1/h$. Its supremum is still $O(k)$, since the difference of the step coefficients is $O(B)$ and $NB=O(1)$. Thus the tangential and interior part is bounded by $O(nB k/\ell)\sum|\dot b_i|=O(1)$ by summation by parts. The normal part costs $O_C(nB/\ell)$ by the total retreat estimate of TwoPeaks §2. Moving the evaluation of the derivative from $X$ to the current configuration costs $O_C(n^2B^2/\ell^2)=o(1)$, by the reciprocal distance sum bound and the $O(B)$ displacement and velocity bounds.

For each fixed $k$ a small straight motion now gives strictly larger separation, with one-sided derivative in $\mu$ bounded below by a fixed positive constant. All inactive lengths remain above the old separation for sufficiently small motion, by finiteness. The low matching stays admissible by the strict margins on its error and on $r_k$ from (6). There is no need for a common motion time across $k$. The velocity bounds apply uniformly to all low maximizers for large $k$ by the subsequence argument of (6)–(13).

When the actual separation is already strictly larger than required, the same optimizer works for a right neighborhood. Otherwise the motion shows right continuity of the restricted maximum and bounds its right difference quotients from below in the limit by a constant independent of $k$ at every parameter under consideration. Left continuity follows by compactness. The restricted problem is semialgebraic for each $k$, by using finitely many matchings with closed conditions and the same field operations and square roots as in Paper II. Hence it has finitely many analytic pieces, and the derivative bound and continuity imply the asserted uniform Lipschitz bound in $\mu$.

By [Endpoint (17)](Endpoint.md) and the low comparison (1), in the stated terminal portion the global optimizers are low. Above $b$ the definition of $b$ and the matching theorem give the same conclusion. This proves (2). In particular even the entire decline from any separation in that terminal portion to $b+$ is $O(k^{-2})$, since $\mu(b)-\mu(a)=O(N^{-1})$. No finite calculation is needed in the low-peak argument itself.
