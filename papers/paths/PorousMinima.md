# Holes at every scale in the physical minimum set

The continuous score primitive $\Phi$ from [VacancyScore (6)](../square/VacancyScore.md) is a function on the unit torus. Its minimum controls the discrete centers. We prove a power saving in the number of small boxes needed to cover the physical locations with nearly optimal score. We use the corner terms in a return integral of the mean distance. Both corners contribute with the **same** sign. A proof using just the derivative along the diagonals would leave a whole curve of possible minima.

## 1. Statement

Let $s=\sqrt3$, $\alpha=1/s$ and $\mathcal U$ be the mean distance to the unit square with even reflections across the sides. Its period in either coordinate is one. Use the mean-zero continuous solution
$$
      (\alpha\partial_x+\partial_y)\Phi
                =4\alpha\mathcal U_x+\tfrac43\mathcal U_y
                = (2/s)\psi,\qquad
       \psi=2\mathcal U_x+(2/s)\mathcal U_y .
$$
Write $m_*=\min\Phi$. All the following constants are absolute.

**Theorem 1.** The function $\Phi$ is Lipschitz. There is $\sigma>0$ such that for any fixed $C<\infty$ and $0<r<1/2$ the set
$$
                   \{p:\Phi(p)\le m_*+C r^2\}                    \tag{1}
$$
is covered by $O_C(r^{-1+\sigma})$ squares of side $r$. In particular the upper box dimension of the minimum set is strictly below one.

Here is a more local version. All minima are in the open square, and in neighborhoods of them use the transverse coordinate $u=x-\alpha y\bmod 1$. On each of finitely many such charts let $p(u)$ be the zero of $\psi$ on the corresponding diagonal segment, and let $f(u)=\Phi(p(u))$. For some $a,c>0$, every sufficiently short interval of length $l$ in a chart contains an interval of length $c l$ on which
$$
                              f>m_*+a l^2 .                        \tag{2}
$$
This is a uniform porosity assertion even for a near-minimum set, down to the square root of its score tolerance. The constants are not optimized.

## 2. The return identity and its two corners

Put $A(u)=\Phi(u,0)-4\mathcal U(u,0)$. Integrating along a diagonal gives
$$
 \begin{split}
 \Phi(u+\alpha y,y)&=A(u)+4\mathcal U(u+\alpha y,y)
                       -\tfrac83\int_0^y\mathcal U_y(u+\alpha t,t)\,dt,\\
 A(u+\alpha)-A(u)&=I(u),\qquad
 I(u)=-\tfrac83\int_0^1\mathcal U_y(u+\alpha t,t)\,dt .
 \end{split}                                                       \tag{3}
$$
These identities including endpoints follow by smoothing the directional equation and passing to the limit on segments, as in InfiniteJumps §2.1. All crossings are transverse and the one-sided gradients are bounded. The first formula is for $0\le y\le1$ with periodic extension in the first argument.

Use derivatives from inside the square and set $K=\mathcal U_{xy}$. Direct endpoint integration gives
$$
 K(x,y)=d(x,y)-d(x-1,y)-d(x,y-1)+d(x-1,y-1),
            \qquad d(x,y)=\sqrt{x^2+y^2}.
$$
In particular $K$ is Lipschitz on the closed square before periodic extension. Write $J(t)=K(0,t)-K(1,t)$ and $c_0=2-\sqrt2$, so that $J(0)=-2c_0$, $J(1)=2c_0$. We claim
$$
         I'''=g(u)\,du-\lambda_0(\delta_0+\delta_{-\alpha}),
            \qquad \lambda_0=\frac{16c_0}{3\alpha}>0,\qquad
                         \int_0^1 g=2\lambda_0 .                  \tag{4}
$$
Here $g$ is continuous off the two indicated phases and
$$
             |g(u)|\le C_0\left(1+\left|\log
                   \operatorname{dist}(u,\{0,-\alpha\})\right|\right)
                                                                    \tag{5}
$$
using circle distance. Point masses are written $\delta_v$.

Indeed $\mathcal U_y$ agrees at the vertical sides. Its $x$ derivative is the periodically repeated $K$ away from those sides. For $0<u<1$ put $t_u=(1-u)/\alpha$. We have $I'=-(8/3)\int_0^1 K(u+\alpha t,t)\,dt$ and
$$
    I''(u)=-\tfrac83\left(\int_0^1 K_x(u+\alpha t,t)\,dt
                    +\alpha^{-1}J(t_u)\mathbf1_{0<t_u<1}\right). \tag{6}
$$
The integral in (6) is continuous by boundedness of the one-sided derivatives and dominated convergence. At $1-\alpha$ the added term enters with $J(1)$, at $0$ it leaves with $-J(0)$. These are equal, giving the two jumps in (4). For the ordinary derivative off the breaks differentiate the split integrals again. Boundary terms use bounded one-sided $K_x$ and $J'$ and the integrand $K_{xx}$ is bounded by a constant times the sum of inverse distances to corners in the pertinent tile. On a line segment the integral of an inverse distance is bounded by a constant times one plus the absolute logarithm of the perpendicular distance, when that distance is small. Only the two displayed phases can put such a line through a corner on the segment. This proves (5), or one can sum the four explicit distance terms on the at most two pieces of the segment. These integrable bounds and the one-sided limits in (6) justify the distributional identity. Its mean is zero, giving the last formula of (4).

The same argument applies to the integral up to a variable upper endpoint $Y(u)$ in a compact interior chart with smooth $Y$ and with $(u+\alpha Y(u),Y(u))$ staying a positive distance off walls. Its first derivative is locally Lipschitz by the version of (6) with bounded endpoint contributions. Its ordinary third derivative away from $u=0\bmod1$ is bounded by $C(1+|\log\operatorname{dist}(u,0)|)$ locally, since the upper endpoint stays away from the top wall. This also follows by restricting the corner integrations to $t\le1-\epsilon$.

## 3. A local quadratic approximation with no logarithm

For any real interval $B$ of length $l\le1/2$ there is a quadratic polynomial $Q_B$ such that
$$
       \sup_B|A-Q_B|\le C l^2,\qquad
                     \sup_B|A'-Q_B'|\le C l .                    \tag{7}
$$
We include the Fourier argument because bounding every small denominator separately by absolute values would lose a logarithm.

Take a smooth dyadic partition of the nonzero integer frequencies, with blocks $\omega(n/R)$ supported on $1/2\le |n/R|\le 2$, $R=1,2,4,\ldots$. For example use $\omega(t)=\eta(t)-\eta(2t)$ with $\eta$ smooth, one on $[-1,1]$, zero off $(-2,2)$. For any such smooth multiplier $\omega$, not necessarily from the partition, we have
$$
     \sup_x\left|\sum_n\frac{\omega(n/R)\exp(2\pi i n x)}
                               {\exp(2\pi i n\alpha)-1}\right|\le C_\omega R .
                                                                    \tag{8}
$$
The term $n=0$ is omitted. To prove it take a continued fraction convergent $p/q$ of $\alpha$ with $8R\le q\le C R$, possible by bounded partial quotients. Replacing $\alpha$ by $p/q$ costs at most
$$
               C_\omega (R/q^2)
                  \sum_{0<|n|\le 2R}\|np/q\|_{\mathbb R/\mathbb Z}^{-2}
                  =O_\omega(R).
$$
Indeed the arguments move by at most $2R/q^2$, smaller than half the distance to an integer, and the rational residues are distinct.

On the cyclic group of order $q$, the multiplier $1/(\exp(2\pi i np/q)-1)$, set to zero at zero, has **normalized** discrete Fourier coefficients bounded absolutely. Relabel by the permutation $p$, then multiply by the denominator. The coefficients of the product are $\mathbf1_{j=0}-1/q$, so consecutive differences of the original coefficients have absolute sum at most two. Their mean is zero. Thus the rational sum in (8) is bounded by a constant times
$$
          \sum_{j=0}^{q-1}\left|\sum_n
                   \omega(n/R)\exp(2\pi i n(x+j/q))\right|\le C_\omega R .
$$
The last bound follows from $C_\omega R/(1+R\|x+j/q\|)^2$ for each summand by two finite summations by parts and $q\asymp R$. This proves (8).

By (3)–(4), for $n\ne0$ we have
$$
   \widehat A(n)=\frac{\widehat{I'''}(n)}
             {(2\pi i n)^3(\exp(2\pi i n\alpha)-1)}.
$$
Convolve the kernels in (8) with the finite signed measure $I'''$. Applying the estimate to $(2\pi i t)^{j-3}\omega(t)$ shows that the $j$th derivative of the block at $R$ is bounded by $C R^{j-2}$ for $j=0,1,3$. In particular the sums defining $A,A'$ converge uniformly, with the constant added for $A$. The terms with $R>1/l$ give errors $O(l^2),O(l)$. For the rest the third derivative is $O(1/l)$, so their joint second Taylor polynomial at the midpoint has the same two errors. This proves (7) and $A\in C^1$. The first formula of (3) now gives a global Lipschitz bound for $\Phi$, since $\mathcal U$ is Lipschitz and the integrand has bounded $x$ derivative in each tile and matching values at vertical sides.

## 4. An oscillation that repeats at every scale

Every minimum of $\Phi$ is interior by InfiniteJumps §2.1 and has $\psi=0$. In interior coordinates $(u,y)$ with $x=u+\alpha y\bmod1$ the derivative of $\psi$ in $y$ at fixed $u$ is bounded below by $.8/s$ by [PhaseCodes (9)](PhaseCodes.md). The defining gradient and its interior derivatives are smooth there, for example by the endpoint formulas for integration over the square. Thus near the compact set of minima we may use finitely many charts of the form in §1, with $y=Y(u)$ smooth, extending slightly past the working chart. In each,
$$
          f(u)=A(u)+B(u)
$$
by the first formula of (3). By the last paragraph of §2, $B'$ is Lipschitz and the ordinary third derivative away from the initial corner phase is bounded by a constant times $1+|\log\operatorname{dist}(u,0)|$. In particular (7) holds also for $f$, using just the affine Taylor approximation of $B$.

Fix a sufficiently short interval $B_0$ of length $l$ in such a chart. Take a denominator $q$ of $\alpha$ with $8/l\le q\le C/l$ and write $d=q\alpha-p$ for the corresponding numerator $p$, so $|d|\le l/8$. On the central half of $B_0$,
$$
      f(u+d)-f(u)=\sum_{j=0}^{q-1} I(u+j\alpha)+B(u+d)-B(u).      \tag{9}
$$
There is a subinterval of that half of length at least $c_1 l$ whose distance from every $-j\alpha\bmod1$, $0\le j\le q$, is at least $c_1 l$ for some absolute $c_1>0$. Indeed the $q+1$ points have mutual spacing at least $c_2/q$ by bad approximability, and $q l$ is bounded. Removing small neighborhoods of these points and taking a longest remaining interval proves the assertion.

Uniformly on this subinterval
$$
                   q^{-1}\sum_{j=0}^{q-1} g(u+j\alpha)
                                  =2\lambda_0+o(1).                \tag{10}
$$
For a fixed cutoff away from the two singularities this is the uniform Riemann comparison of the denominator block with the translated rational grid. Within distance $\rho$ of either singularity order the samples by increasing distance. The $j$th closest is at distance at least $c_3 j/q$ by the separation and the preceding choice of subinterval. For $\rho<1/4$ there are $O(\rho q+1)$ of these samples. Formula (5) bounds their contribution to the average by $O(\rho(1+|\log\rho|))+O(\log q/q)$, by integral comparison with $\log(q/j)$. Letting $\rho$ decrease proves (10) using (4).

The contribution of the two $B$ terms to the third derivative in (9) is $O(1+\log q)$, since $u$ and $u+d$ are both away from the initial singularity by at least $c_1 l$. By (4) and (10) the third derivative of (9) is therefore at least $\lambda_0 q$ on the chosen subinterval for small $l$. Take a third forward difference with step $c_1 l/4$ inside it. This difference is at least $\lambda_0 q(c_1 l/4)^3$ by three integrations. It is a sum of differences of $f$ on $B_0$ with coefficients of absolute sum eight. Consequently
$$
                          \operatorname{osc}_{B_0} f\ge c_4 l^2   \tag{11}
$$
with an absolute $c_4>0$.

## 5. From oscillation to holes and box counts

Suppose the set $f\le m_*+a l^2$ hits every subinterval of length $cl$ of $B_0$, with $a\le1$, $c<1/10$. Choose three such points with pairwise distances at least $l/4$. At these points the approximating quadratic of (7) for $f$, minus $m_*$, has magnitude $O(l^2)$. Interpolation after rescaling $B_0$ to a unit interval bounds its derivative by $O(l)$ in the original variable, with constants independent of $a,c$. Thus $|f'|\le C_5 l$ on all of $B_0$ by (7). The assumed density now gives $m_*\le f\le m_*+(a+C_5 c)l^2$ throughout. Choose $a,c>0$ small enough to contradict (11). This proves (2).

Finally shrink the charts around the minima so that they still cover that compact set. For all sufficiently small $r$, the set in (1) lies there by compactness. In each such chart, integration along the diagonal at fixed $u$ and the positive derivative of $\psi$ give
$$
         \Phi(u+\alpha y,y)\ge f(u)+c_6|y-Y(u)|^2 .
$$
All segments used stay in the interior chart after choosing the smaller neighborhoods. Thus $|y-Y(u)|\le C' r$ and $f(u)\le m_*+C r^2$. Fix an integer $b>3/c$. Subdividing any sufficiently short chart interval of length $l$ into $b$ equal children discards at least one entire child by (2), whenever $a l^2\ge C r^2$. Start at a fixed small length and continue until lengths are comparable to $r$, with comparison constants allowed to depend on $C$. There are at most $O_C(r^{-\log_b(b-1)})$ surviving intervals. The chart and graph are Lipschitz on the working regions, so a bounded number of squares of side $r$ per surviving interval covers the required set. Taking $\sigma=1-\log_b(b-1)>0$ proves Theorem 1. $\square$

The proof does not show that the minimum set is finite. In particular neither uniqueness up to the square symmetries nor a positive definite Hessian at a minimum is used. We transfer the estimate to the actual integer score primitive in [PhysicalBands](PhysicalBands.md).
