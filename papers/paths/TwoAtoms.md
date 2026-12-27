# Two new families of genuine jumps, of nonvanishing size

This note studies populations at separations just **below** the reference lattice spacing. At that side of the lattice spacing we find a simpler mechanism than the four-atom paths of Paper VI. A high limiting score requires two atoms. Any strict improvement of the explicit separation on that branch forces both atoms to physical corners. We compute the limiting right trace by an extremal inequality for sliding arcs.

## 1. The result

Put $s=\sqrt3$, $\lambda=2+s$. Use either of the following rows, with the indicated choice of initial vector:
$$
\begin{array}{c|r|c|c}
 (x,y)&D=3y^2-x^2&z&\text{lower bound for the limiting jump}\\ \hline
 (1,2)&11&(5+s)/11&.12\\
 (-2,3)&23&(16+s)/23&.15
\end{array}
$$
Set
$$
 M+s k=(x+s y)\lambda^j,\quad n=(M+1)(k+1)/2,\qquad j\to\infty .
$$
Use positive $M,k$, discarding any initial terms as necessary. Use the constants
$$
 \theta=D/(4s),\quad L=1-z,\quad e=1-2L,\quad K=1/e,\quad
 c_D=Ds/128,\quad r_2=2K,\quad \mu_2=\theta(K-1)-r_2 .
$$
Let $\Phi$ be the zero mean periodic score primitive of [VacancyScore §2](../square/VacancyScore.md), as used in [InfiniteJumps §2](../square/InfiniteJumps.md), and $P_*=-\min\Phi>.31$. Define
$$
             a_2=\theta Lze,\qquad
             r_- = r_2-\frac{2\theta L-1}{a_2}.
$$

**Theorem 1.** On each of these two sequences there is an explicit separation $t_j$ given by the equations in §4. For all sufficiently large $j$ it is strictly inside $(0,T_n)$ and $J(n)\ge1$. Writing $X$ for the complete reference grid of §2, one has
$$
 \begin{aligned}
 F_n(t_j)-S(X)&\longrightarrow c_D P_* r_2 ,\\
 F_n(t_j+)-S(X)&\longrightarrow c_D P_* r_- ,\\
 F_n(t_j)-F_n(t_j+)&\longrightarrow
              c_D P_*\frac{2\theta L-1}{a_2}>0.                    \tag{1}
 \end{aligned}
$$
In particular the true jump is eventually larger than the bound in the table. This is an assertion at a specified spacing. There is no transition interval to be estimated in (1).

The estimates are asymptotic, with no effective lower cutoff on $j$. The two sequences alone give at least $2\log X_0/\log(7+4s)-O(1)$ different populations up to $X_0$ with an individual jump exceeding $.12$. For the density question over all integers see §7.

## 2. Global reduction for signed separation parameters

Here and later in the general phase problem we can use any fixed primitive seed $(x,y)$ with $y>0$, $D=3y^2-x^2>0$. Use
$$
 v=\frac{k}{\sqrt{M^2+k^2}},\quad h_0=\frac M{\sqrt{M^2+k^2}},
 \quad \ell=Mv=kh_0,\quad B=v(2v-1),\quad N=2Mk .
$$
Thus $B\sim D/(16k^2)$ and $NB/(8v^2h_0^2)\to\theta$. Scale the unit square by $\ell$ for geometric computations, keeping scores in the unit square. The grid $X$ has sites $(iv,l h_0)$ for $0\le i\le M$, $0\le l\le k$, $i+l$ even. Both parities have $n$ sites by coprimality. Write
$$
       \mu(Y)=N(\operatorname{sep}(Y)-1)/B,\qquad t(m)=(1+mB/N)/\ell
$$
with $\operatorname{sep}$ measured in the enlarged square. Choose $L'k+R'M=1$ with $0\le L'<M$, put $Z=2kL'$, $T=Z-1$. On the even reflected torus the common index $i\bmod N$ advances by $1,T,Z$ under the two diagonal steps and the horizontal step. The reflection in the horizontal axis acts by $i\mapsto Ti$. In particular $T^2\equiv1$, $TZ\equiv Z\bmod N$. Write $\pi(i)=(i/M,i/k)\bmod 2$ for the physical position on the torus. With $z$ as in [PhaseFrontier §1](PhaseFrontier.md) we have $T/N=z+O_D(N^{-2})$ by [ResidualModes (9)](../square/ResidualModes.md). The two rows of §1 give the displayed values of $z$.

We give details of using the global reduction in PhaseFrontier §7 for $\mu(Y)\ge -C$ with **any fixed** $C\ge0$. This allows competitors below the reference spacing. We obtain, after symmetry and extraction,
$$
 \mu(Y)\longrightarrow \mu,\quad
 \rho\ge0\ \text{even on }\mathbb T,\qquad
 r=\rho(\mathbb T),\quad d(t)=\rho((t,t+z])-rz\ge-1\ \text{a.e.},
 \qquad \mu=\theta\int d^2-r .                                   \tag{2}
$$
The score gain has upper limit at most $c_D P_* r$. In the other direction, for any even admissible measure with parameter strictly greater than a prescribed finite $m$, the gain $c_D P_* r$ is attainable to arbitrary accuracy with spacing strictly greater than $t(m)$ for all sufficiently large members.

Indeed put $a_k=1-CB/N$. Apply [SurfaceMatching](../square/SurfaceMatching.md) to side $\ell/a_k$ and separation at least one. The side changes by $O_C(k^{-3})$, so the capacity difference is still bounded for fixed seed and the nearest integers are unchanged. Equality in the site count gives a complete matching, with maximum error $o(1)$ and squared error on short edge changes summing to $o(1)$, also after scaling back. Reflection in the midline with odd grid length arranges the even class.

In [ResidualModes §§3–5](../square/ResidualModes.md) let $A_0$ be the maximum displacement and $E$ the sum of squared changes of diagonal vectors. The negative bound on the linear part of one diagonal acquires $O(B/N)$, so all total variations, including the sum of inward wall normals, are bounded by $O(E+B)$ in (5) and in the first part of (6) there. For completeness, $E\le C_1 A_0$ here follows directly by bounding the sum of absolute squared length excesses over one on the diagonals by $O(E+B)$ and on the horizontals by $O(1+\sqrt E+E)$ as in (6)–(8) there. Negative excesses add only $O(B)$ in total. The maximum change of squared length from the reference is $O(A_0)$, so the summed squares of the changes from reference are $O(A_0)$, and the rotation estimate (3) gives the bound. Equivalently in that estimate subtract the reference lengths on every edge before squaring. The aligned symmetry is the identity by the $o(1)$ displacement and the independence of the two diagonal directions.

If $A_0/B\to\infty$, the extra total error is $o(A_0)$ and the same normalized compactness proof applies. In the short-arc lower bound the loss on $J$ diagonal steps has an extra $O(JB/N)$, bounded by $O(JA_0/k^2)$, and in the bottom-wall test the total horizontal allowance per step is $O(B)=o(A_0)$. Thus the nonzero odd normalized limit would be invariant under irrational rotation, a contradiction. This proves $A_0=O(B)$. Summing the diagonal inequalities gives $\mu(Y)=O(1)$ as in [TwoPeaks §2](../square/TwoPeaks.md). Its equations (2)–(5) now give (2) above. They only use a bounded signed parameter, since the actual separation is subtracted before defining the nonnegative squared length slacks. The primitive formula of TwoPeaks (9) gives the gain bound, with $nB/4\to c_D$. The strict lower construction, including the possibility of splitting atoms fixed by reflection, is PhaseFrontier §7 using [LowPeak (5)](LowPeak.md). Only the strict horizontal margin and the strict parameter inequality enter that construction.

In particular all statements here about strict competitors use the global matching theorem, with no prior assumption on contact topology or on fixed wall positions.

## 3. The sharp mass gap

The following sliding-arc estimate works for any $0<L<1/2$. For a positive measure of mass $r$ write $W(t)=\rho((t,t+L])$ and suppose $W\le U$ almost everywhere, $r/2\le U\le r$. Then
$$
                      \int W^2\le L\big(U^2+(r-U)^2\big).         \tag{3}
$$
To prove this take $u=\operatorname{ess\,sup}W$. If $u\le r/2$ use $\int W=Lr$. Otherwise the right side increases from $u$ to $U$, so use $u$ as cap. Rotate a window of mass $u-\eta$ to $(0,L]$, taking $\eta\downarrow0$. For $0<t<L$ the pair $W(t-L),W(t)$ has sum $s(t)$ between $u-\eta$ and $r$, since its two arcs together cover the chosen arc and have disjoint interiors. The half-open convention gives disjointness also for the measure. The sum of their squares is at most
$$
                 u^2+(s(t)-u)^2
          \ \le\ u^2+(r-u)(s(t)-u)+O_r(\eta).
$$
The first bound follows by convexity, using $s(t)^2\le u^2$ if $s(t)\le u$. For the remaining starts in $[L,1-L)$, $W\le r-u+\eta$ by disjointness from the chosen arc. Integrate and use $\int W=Lr$. This proves (3). Two atoms of masses $U,r-U$ at $0,1/2$ give equality and an even measure.

For the two rows of §1 the constraint in (2) reads $W\le U=1+Lr$ by complementation. In general
$$
 1+d\le 1+Lr,\qquad \int d^2\le Lr,\qquad \mu\le(\theta L-1)r .
$$
Both rows satisfy $1/2<\theta L<1$. The line has negative slope and passes through $(r_2,\mu_2)$. For $1/z\le r\le r_2$ one has $r/2\le U\le r$. Therefore the following exact upper envelope is attainable at each such mass:
$$
 \mu\le \mathcal M(r)=\theta\big[L((1+Lr)^2+(zr-1)^2)-L^2r^2\big]-r .
$$
This quadratic has leading coefficient $a_2>0$, value $\mu_2$ at $r_2$ and derivative $2\theta L-1$ there. Its other root at level $\mu_2$ is $r_-$. The decreasing affine line is attained at $1/z$ by a single atom, whence $1/z<r_-<r_2$. Consequently
$$
        \mu\ge\mu_2\quad\Longrightarrow\quad r\le r_-
                       \ \text{or}\ r=r_2 .                      \tag{4}
$$
For $r=r_2$ we must have $\mu=\mu_2$. Masses increasing to $r_-$ from below are attainable with $\mu>\mu_2$ by the two-atom example in (3).

At $r=r_2$ equality in the affine bound forces $W$ to take only values $0,K$ almost everywhere. The measure then has two atoms of mass $K$. Indeed the derivative of the bounded variation function $W$ is a difference of translates of $\rho$ and is a finite sum of jumps of size $\pm K$. Its non-atomic part vanishes, so the non-atomic part of $\rho$ is uniform by irrationality. Positive uniform mass is excluded by the set $W=0$ of positive length. All atomic masses are multiples of $K$ by invariance modulo $K$ along each infinite rotation orbit and summability. An atom larger than $K$ violates the cap. Both cyclic gaps are at least $L$, by the same cap.

## 4. An exact spacing with two reflected sites

We present the finite reduction so it can also be used with $b$ equal atoms and $b-1$ sites in a low window. Here $b=2$. In the general notation let $b\ge2$ be fixed, $e=1-bL>0$, $K=1/e$, $r_b=bK$, $\mu_b=\theta(K-1)-r_b$. Define $J=(1/(2v),\xi)$, $\bar J=(1/(2v),-\xi)$. Use the solution $(\xi,A)$ near $(1/s,K)$ of
$$
 \begin{gathered}
 u=2v-(B/v)A(bZ/N-b+1),\\
 E_0=(v,h_0)+B\left[-(bA/N)J-A(bT/N-b+1)\bar J\right],\\
 E_0\cdot\bar J+\tfrac12 BA|J|^2=0,\qquad
               (|E_0|^2-u^2)/(2B)=0,\qquad t_j=u/\ell .           \tag{5}
 \end{gathered}
$$
The equations after removing the quotient have limiting left sides $1/2-s\xi/2$ and $-2(1-eA)$ at the limiting first equation. More explicitly the second left side also has the term $-Ae(1/2-s\xi/2)$ before imposing the first equation. The determinant is nonzero. Here $2v=1+B/v$ and all inputs differ from their limiting values by $O(1/N)$, so the same rate holds for the solution.

Take a set $\mathcal C$ of $b$ mass indices invariant under $i\mapsto-1-i$, with successive gaps greater than $N-T$. Set
$$
       f_0=0,\quad f_{i+1}-f_i=-bA/N+A\mathbf1_{\mathcal C}(i),
       \qquad (U,V)_i=B(J f_i+\bar J f_{Ti}).
$$
Then $f$ is odd, the wall normals vanish and every $T$ or $Z$ window contains $b-1$ or $b$ sites. The argument of [TwoPeaks §5](../square/TwoPeaks.md) now gives actual separation $u$. Specifically the ordinary diagonal vectors are $E_0,E_0+BA\bar J$ of length $u$, with the additional term $BAJ$ strictly lengthening both at the mass indices. The horizontal component has magnitude at least $u$ and all other pairs have a fixed margin. The two limiting centered window values are $-1,K-1$ with mean zero. The same slack computation as there gives $N(u-1)/B\to\mu_b$.

For $b=2$ choose a pair $i,-1-i$ tending in phase to $1/4,3/4$. The first can be chosen with physical position tending to a minimizer of $\Phi$ by $o(k)$ horizontal moves, using irrationality of $z$. The second has the same limiting primitive by reflection. Because $L<1/2$ the strict gap constraint holds. Thus the gain tends to $c_D P_* r_2$. Since $\mu_2=(\theta L-1)r_2<0$, the grid $X$ itself has strictly greater separation, so $0<t_j<T_n$ for large $j$.

For an arbitrary competitor with $\operatorname{sep}(Y)\ge u$ on a subsequence giving the $b$-atom limit, restore the wall normals to zero, reflect, and use the basis $J,\bar J$ to represent its displacement in the same way. Put
$$
 \begin{gathered}
 x_i=f_{i+1}-f_i+bA/N,\quad \Delta=N(\operatorname{sep}(Y)^2-u^2)/(2B),
 \qquad G(w)=w(A-w),\\
 l_N=N-T,\qquad H_i=A-\sum_{j=i-l_N}^{i-1}x_j,\quad
 Y'_i=A-\sum_{j=i-l_N+1}^{i-1}x_j .
 \end{gathered}
$$
These are the centered $T,Z$ windows, since $\sum x_i=bA$. Exactly as in [PeakSeparation (1)–(3)](../square/PeakSeparation.md),
$$
 \begin{gathered}
     N d'_i x_i\ \ge\ \Delta+\theta'_k G(H_{Ti}),
        \quad d'_i=1+O(1/N),\quad \theta'_k=NB|\bar J|^2/2\to\theta,\\
 Y'_i+Y'_{Ti}\ge -O(1/N)((Y'_i)^2+(Y'_{Ti})^2)
                    \quad\text{on ordinary horizontal starts}.   \tag{6}
 \end{gathered}
$$
For the first line use the vector $E_0+B(Jx_i+\bar J H_{Ti})$ and the fact that restoring wall normals cannot shorten a diagonal. For the second line use horizontal edges entirely inside an open reflected square. Only $O(k)$ starts are omitted, with boundedly many omissions on any fixed-length consecutive string for large $k$, since both physical indices advance by one.

In this notation $x_{-1-i}=x_i$, $\sum |x_i|=O(1)$ and
$$
 \sum x_i\delta_{i/N}\ \rightharpoonup\ K\sum_{j=1}^b\delta_{X_j},
 \qquad
 S(Y)-S(X)=-c_D\sum_i\Phi(\pi(i))x_i+o(1) .                        \tag{7}
$$
Here $X_j$ denote the circle sites, in cyclic order. Indeed $f$ differs uniformly by $O(B)$ from the normalized projection in TwoPeaks (2), since $1/2-h_0\xi=O(B)$. This change does not affect the limiting derivative measure. In the first expression of TwoPeaks (9) it costs $o(1)$ after summation by parts, since $NB=O(1)$ and consecutive physical positions differ by $O(1/k)$ on the torus. The constant increments $bA/N$ have zero limiting contribution. The total variation bound follows also from $x_i\ge -C_1/N$ in (6).

## 5. Localization when a short window is a complement

The following proof works even if some gaps are smaller than $e$, where covering the exterior by vacant arcs of length $e$ would fail. It is important here for $D=23$.

**Lemma 2.** Assume the $b$-atom limit of §4 with gaps $g_j=X_{j+1}-X_j\ge L$ in lifted cyclic order, $\Delta>0$ tending to zero and $2\theta L>1$. After extraction there are integer centers $c_j/N\to X_j$ (meaning $c_j$ divided by $N$ tends to $X_j$) with the following properties:
$$
 \begin{gathered}
 \Delta+\sum_i x_i^-=O(1/N),\qquad
 \sum_{i\in B_j}x_i=A+O(1/N),\qquad
 \sum_j\sum_{i\in B_j}|i-c_j|_N |x_i|=O(1),\\
             c_{j+1}-c_j\ge l_N-O(1)\ \text{for all }j,\qquad
             c_{j+1}-c_j=l_N+O(1)\ \text{for some }j .             \tag{8}
 \end{gathered}
$$
Here $B_j$ are nearest-center arcs, and the last differences are positive lifted gaps. The conclusion concerns actual strict improvements, however small.

### 5.1 Exterior mass

Write $\mathcal A=\{X_j\}$, $\mathcal D=\mathcal A\cup(\mathcal A+L)$ and
$\mathcal L=\bigcup_j(X_j,X_j+L)$. Outside the cuts $\mathcal D$, the $H$ limit is zero on $\mathcal L$ and $K$ elsewhere. Convergence is uniform on each compact set off the cuts, by (7) and $x_i\ge-C_1/N$, using upper and lower arcs with endpoints moved slightly. Hence $\sum |G(H_i)|=o(N)$, so (6) gives $\sum x_i^-=o(1)$.

Take disjoint fixed small neighborhoods $I_j$ about the sites, of radius $\eta$ with $2b\eta<1/4$, $10\eta<L$, and $10\eta$ smaller than every positive $g_j-L$. Use $I=\bigcup I_j$ and
$$
 D_k'=\Delta+N^{-1}\sum_i G(H_i)^-
        +\sum_{i/N\notin I}|x_i|
        +\sum_j\left|\sum_{i/N\in I_j}x_i-A\right|.
$$
Abbreviate this error as $d_0$ during the proof. It is positive and tends to zero. By (6),
$$
 \sum x_i^-\le C d_0,\quad H_i\le A+C d_0,\qquad
        \sum_{Ti/N\bmod1\notin I}|G(H_i)|\le C N d_0 .             \tag{9}
$$
The last bound uses $T^2\equiv1$.

We first prove that the mass in absolute value on any compact set off $\mathcal A$ is $O(d_0)$. Here are the details for tails inside the $I_j$. Let $R_j(u)$ be the sum of $x^+$ to the right of $X_j$ in $I_j$ at distance at least $u$, $0<u<\eta$. Choose a start $i/N=X_j+t$ with $u/2<t<3u/4$ and $Ti/N$ off $I$ such that $|G(H_i)|=O_u(d_0)$. This is possible by (9), since $(i/N,Ti/N)$ are jointly asymptotically uniform. The geometric sum at frequency $(a,b')\ne(0,0)$ vanishes eventually by $T/N\to z$ irrational. On this small interval $H_i=o(1)$, so $|H_i|=O_u(d_0)$.

The complementary window ends just before this start. If $g_{j-1}>L$, it contains the beginning of $I_j$ and meets no other neighborhood. Thus $R_j(u)=O_u(d_0)$. If $g_{j-1}=L$ it can additionally receive the right tail from $I_{j-1}$ beyond $u/3$, since $l_N/N=L+o(1)$. Consequently
$$
              R_j(u)\le O_u(d_0)+R_{j-1}(u/3)
                   \quad\text{in that case}.
$$
There is at least one strict gap because $bL<1$. Iterating at most $b$ times proves the right-tail bound. For left tails take starts $i/N=X_j+L-t$ with the same range of $t$. The extra contribution is possible only from the next site when $g_j=L$, and is bounded by its left tail beyond $u/3$. This proves the compact exterior estimate.

### 5.2 Why negative penalties must concentrate

We claim it is impossible that
$$
 \lim_{\varepsilon\downarrow0}\limsup_k
   \frac{\sum_{\operatorname{dist}(i/N,\mathcal D)<\varepsilon}G(H_i)^-}
        {N d_0}=0 .                                               \tag{10}
$$
Suppose otherwise. Subtract masses $A$ at indices nearest each $X_j$ and take a cyclic primitive of the difference divided by $d_0$, starting at zero in a gap and using values just before each index. The cluster totals and the exterior estimate bound its supremum and variation on compact subintervals of the gaps. Extract a local $L^1$ limit $f_\infty$ on their union. Its distributional derivative there is the local weak limit $\sigma$ of $\sum x_i\delta_{i/N}/d_0$. Away from $\mathcal D$, subtract $0$ on low intervals and $A$ otherwise from both $H_i,Y'_i$, then divide by $d_0$. Both differences converge locally in $L^1$ to
$$
                 V(t)=f_\infty(t-L)-f_\infty(t)
$$
and are locally bounded. This uses the primitive at the two ends of the complementary window, whose lengths tend to $L$. Translation convergence follows from the local variation bound. Values are understood as step functions on grid cells.

By (9) and joint uniformity, $V$ is integrable. Indeed on compact intervals off the cuts $G(H_i)/d_0$ tends in $L^1$ to $K(2\mathbf1_{\mathcal L}-1)V$, and restricting to $Ti/N$ off $I$ retains a factor $1-|I|$ in the limiting integral of its absolute value. In this use of joint uniformity one can first approximate the limit by continuous functions, since both projections of the pairs are permutations of the grid. Exhaust the complement of the cuts. The same argument applied to the second line of (6) on products of compact low intervals gives $V(t)+V(t')\ge0$ almost everywhere there, since the scaled quadratic error tends to zero and the omitted starts have vanishing proportion. Thus $V\ge0$ on $\mathcal L$ almost everywhere. Also $\int V=0$ by clipping $f_\infty$ at heights $\pm P$, taking the difference and using domination by $|V|$ as $P\to\infty$.

Extract $\Delta/d_0\to\gamma\ge0$. Test the diagonal bound (6) divided by $d_0$ with nonnegative continuous functions compactly supported off $\mathcal A$ and sum with grid mean. The factor $d'_i$ on the left tends to one with error controlled by the compact exterior estimate. For $Ti/N$ off fixed neighborhoods of $\mathcal D$ use the same product limit, and on the omitted region discard the positive part and use (10). Let the neighborhoods shrink. This yields
$$
         \sigma\ge\beta\,dt,\qquad
         \beta=\gamma+2\theta K\int_{\mathcal L} V\ge0 .           \tag{11}
$$

In particular $f_\infty$ is nondecreasing on each gap, using the usual monotone representative. Define
$$
        w=(K/L)\mathbf1_{\mathcal L},\qquad
        C(t)=K-\int_t^{t+L}w(a)\,da .
$$
We have $C\ge0$, $C(X_j)=0$, $\int C=K(1-bL)=1$ and $C'(t)=w(t)-w(t+L)$. If $f_P$ is the clipped primitive, integration by parts gives
$$
 \int w(t)\big(f_P(t-L)-f_P(t)\big)\,dt=\int C\,df_P .
$$
The right side is nonnegative, since the only possible negative jumps lie at the sites. On each fixed compact set in the gaps the derivative agrees with $\sigma$ for large $P$. Taking limits and exhausting those gaps gives
$$
       \beta\le (K/L)\int_{\mathcal L} V .
$$
Since $2\theta L>1$, (11) implies $\beta=\gamma=0$ and $V=0$ on $\mathcal L$.

For almost every $0<u<L$, monotonically within the preceding gap,
$$
    f_\infty(X_{j-1}+u)\ \le\ f_\infty(X_j-L+u)=f_\infty(X_j+u).
$$
Cyclically all these inequalities are equalities. A strict gap $g_{j-1}>L$ thus gives constancy on a family of overlapping intervals of length $g_{j-1}-L$ covering that gap up to its endpoints. This fixes the common value for almost every $u$ and hence on every gap, using the same equality on any other strict gaps. It follows that $\sigma=0$ off the sites and $V=0$ almost everywhere.

Now (10) and local convergence imply $N^{-1}\sum G(H_i)^-=o(d_0)$, so also $\sum x_i^-=o(d_0)$ by (6). The exterior estimate improves to $o(d_0)$ by local weak convergence and this negative mass bound. Primitives near the ends of $I_j$ converge to the same constant because the variation there tends to zero. Hence every cluster mass differs from $A$ by $o(d_0)$. Together with $\gamma=0$ this contradicts the definition of $d_0$, proving the claim.

### 5.3 From concentration to integer gaps

For some fixed $J_0$ and all $i$,
$$
     H_i^-\le C d_0+C\sum_{j=0}^{J_0}
                        (|x_{i+j}|+|x_{i+T+j}|).                 \tag{12}
$$
Indeed on a fixed closed low interval of positive length $Y'_q=O(d_0)$ by the compact exterior bound and the cluster totals. From $i$ take a bounded number of steps to find an ordinary horizontal start $a$ with $Ta/N$ in this interval, by irrational rotation. More explicitly a fixed string contains as many such visits as any prescribed constant by concatenation of sufficiently dense finite strings. Only boundedly many starts in it meet walls or cross them for large $k$. Then (6) gives $Y'_a\ge-C d_0$, by absorbing the quadratic term in the bounded negative part. Comparing the two windows gives (12). If $N d_0$ were unbounded, take a subsequence tending to infinity. The estimate (12), $\sum |x_i|=O(1)$ and the upper bound for $H_i$ in (9) would give (10). Thus $N d_0=O(1)$.

We record the tail bound with the factor $N d_0$ retained, as this product might tend to zero. On each $I_j$ normalize $x^+$ to mass $A$ and write $F(i)$ for its cumulative mass just before index $i$. Put $F=0$ outside $I$. The total absolute mass change in this normalization and deletion is $O(d_0)$. Modulo $A$,
$$
 \operatorname{dist}(F(i+T)-F(i)-H_i,A\mathbb Z)\le C d_0,\qquad
 \operatorname{dist}(H_i,A\mathbb Z)\le 2|G(H_i)|/A .
$$
Choose the original radius $\eta$ small enough that among $i+jT$, $0\le j\le b$, at least one phase lies outside $I$, using the minimum separation of $0,z,\ldots,bz$. For $Ti/N$ off the doubled neighborhoods $I'$ the conjugate phases of all these indices are outside $I$, by $T^2\equiv1$. Summing to the first exit and using (9) gives
$$
     \sum_{Ti/N\bmod1\notin I'}\operatorname{dist}(F(i),A\mathbb Z)
                                      \le C N d_0 .
$$
The sampled set has bounded gaps by irrational rotation. Choose $c_j$ to be the index where the cumulative crosses $A/2$ on $I_j$. Then $c_j/N\to X_j$. As in [PeakLocalization §3](../square/PeakLocalization.md), on the left of this median and far enough from it use the next sample to bound $F$ from above, and on the right use the preceding sample for $A-F$. Each sample is used a bounded number of times. Summing the two tails and allowing the $O(d_0)$ mass change gives, for some fixed $J$,
$$
        \sum_j\sum_{i\in B_j}(|i-c_j|_N-J)_+|x_i|\le C N d_0 .     \tag{13}
$$
This proves the first line of (8) since the exterior of $I$ has total mass $O(d_0)$ in absolute value.

Also $\sum_i|G(H_i)|=O(1)$ by (9) and bounded variation of $G(H_i)$, comparing every index to a sample within bounded distance. On collapsing to masses $A$ at $c_j$, the sum of absolute changes of $H$ is $O(1)$ by the first moment, since each unit shift affects two windows and cluster mass errors cost $O(Nd_0)$. The new penalties still have bounded absolute sum. A gap shorter than $l_N$ gives at least its shortfall in complementary windows containing two masses, with penalty at most $-2A^2$. Thus all gaps are at least $l_N-O(1)$.

If the final assertion failed, after extraction every gap would exceed $l_N$ by a number of steps tending to infinity. Only at limiting gaps $g_j=L$ could there be more than an $O(d_0)$ negative part of $H$, by the compact exterior estimate. Near such a cut, unroll the two adjacent neighborhoods and write $d=c_{j+1}-c_j-l_N\to\infty$. The start indices at which the complementary endpoints pass the medians are $c_j+l_N$ and $c_{j+1}$, in that order. Within $\sqrt d$ steps of the first, the mass seen from the second neighborhood is $O(Nd_0/d)$ by (13). Within $\sqrt d$ steps of the second the same holds for the mass from the first. Thus on these two short strings the sum of $H_i^-$ is $O(\sqrt d\,d_0+Nd_0/\sqrt d)=o(Nd_0)$. On the rest of a fixed sufficiently small $\varepsilon$-neighborhood the second term of (12) sums to $O(Nd_0/\sqrt d)$ by (13), since both endpoints are far from the medians. The first term costs $O((N\varepsilon+1)d_0)$. With (9) this would imply (10). This proves (8) and the lemma. $\square$

## 6. The global right trace

For each of the two rows the maximum score at $t_j$ has the limit in (1) by (2), (4) and the construction in §4. Take any sequence of configurations with strictly greater separation. Its limiting mass in (2) is at most $r_-$ or equals $r_2$. In the latter case the limiting parameter is $\mu_2$, so $\Delta\to0$ through strictly positive values. Lemma 2 applies.

Reflection $i\mapsto-1-i$ permutes the two centers to bounded error by (8), since a fixed positive amount of mass lies within bounded distance of each center, and the reflected mass has the same property. If the centers are fixed, $2c_i=O(1)\bmod N$ for both. If they are interchanged, the last assertion of (8) gives $2c_i\pm T=O(1)\bmod N$. Since $T\equiv1\bmod 2M$ and $T\equiv-1\bmod 2k$, both physical coordinates tend to integers in either case. By (7) and the first moment bound the gain tends to $-c_D r_2\Phi(0,0)<0$, using [VacancyScore §5](../square/VacancyScore.md) for the corner sign. The collapsed evaluation follows by truncating at a fixed radius, then sending it to infinity using the first moment. In particular even strict competitors whose separations tend arbitrarily rapidly to the specified spacing are covered.

It follows that every such strict sequence has gain of upper limit at most $c_D P_*r_-$. Conversely use the last strict examples in §3 and the construction in §2. They realize gains approaching $c_D P_* r_-$ with strict separation for all sufficiently large indices at each fixed approximation. Taking the supremum over strict competitors is exactly the right trace. This proves (1). In order of the two rows one has
$$
          2.74<r_2-r_-<2.75,\qquad 1.63<r_2-r_-<1.64 .
$$
Together with $P_* > .31$ these prove the table by rational inequalities, for instance with $1.73205080<s<1.73205081$.

## 7. Distribution over populations

Use [Populations](Populations.md) for the third orbit $(3,4)$. For $U_1=-2+3s$, $U_2=1+2s$, $U_3=3+4s$ one has $U_1<U_2<U_3<\lambda U_1$. The three populations at index $j$ satisfy
$$
 n_{i,j}=\frac{U_i^2}{8s}\lambda^{2j}
         +\frac{U_i(1+1/s)}4\lambda^j+O(1).
$$
In particular they are eventually disjoint and interlace in the indicated order. Their consecutive ratios tend respectively to
$$
   (U_2/U_1)^2,\quad (U_3/U_2)^2,\quad (\lambda U_1/U_3)^2 .
$$
The largest is $G=(U_3/U_2)^2=4.9462\ldots<5$, approached from below by the positive linear term. Thus
$$
 \#\{2\le n\le X_0:J(n)>0\}\ \ge\
              \frac{3\log X_0}{\log(7+4s)}-O(1) .                \tag{14}
$$
Every sufficiently large $(X_0,G X_0)$ contains a population with a genuine jump. The same statement with just the two new families and factor $(\lambda U_1/U_2)^2$ guarantees an individual jump exceeding $.12$. These are multiplicative gap bounds, with no assertion of positive natural density. For instance even the residues omitted by one family need not be absent for the others. The parameter 11 family has $n=304$ at $j=2$, so periodic recurrence modulo eight of the **state** gives infinitely many populations divisible by four with an individual jump exceeding $.12$. This does not assert a jump at $304$ itself.

[The integer checks](../../scripts/peak_paths/two_atoms.py) verify the constants, the phase congruences and sample placements in the construction. The proof of the strict upper bound for all competing configurations is analytic.

### 7.1 Exactly which classes modulo powers of two are now reached?

For every $d\ge7$, the image of these **three** sequences modulo $2^d$ is exactly the union of the following classes, with all lifts:
$$
 \boxed{\quad 0,2,3,6,7\bmod 8,\qquad 1\bmod32,\qquad 113\bmod128 .\quad}  \tag{14a}
$$
Thus the proportion is $85/128$. Every individual class in (14a) at every fixed $d$ contains infinitely many populations with $J(n)>0$. The four classes $0,3,6,7\bmod8$ and the two classes $1,10\bmod32$, including all lifts, already have infinitely many examples with one jump exceeding $.12$. These are proportions among **residue classes reached**. The three sequences themselves have density zero among integers.

To verify this, write $F_r(t)=n_{4t+r}$ separately in each orbit and $\Delta$ for the forward difference in $t$. The argument in [Populations §4](Populations.md) gives
$$
       F_r(t)=F_r(0)+a t+u t(t-1)+128H(t)
$$
where $a=\Delta F_r(0)$, $u=\Delta^2 F_r(0)/2$ and $H$ is a convergent power series over $\mathbb Z_2$ with coefficients tending to zero. The initial table is
$$
\begin{array}{c|c|c|c}
 D & F_0(0),\ldots,F_3(0)& a\bmod32 &u\bmod32\\ \hline
 11&3,27,304,3978&0,8,8,16&16,16,16,16\\
 23&-2,15,161,2058&24,8,0,0&16,16,16,16\\
 39&10,114,1435,19425&16,8,24,16&16,16,16,16
\end{array}
$$
The negative entry is only an arithmetic starting value. An odd multiple of $t$ plus twice an integral series induces a permutation at every finite level by taking differences. Thus whenever $a/8$ is odd we obtain all of $F_r(0)\bmod8$. If $32\mid a$ then values stay in $F_r(0)\bmod32$, and substitution $t=2v$ followed by subtraction of the constant and division by 32 gives a permutation in $v$. All remaining rows with $16\parallel a$ are covered by the mod-eight images except $D=39$, $r=3$.

For that last case, direct calculation gives $a\equiv144$, $2u\equiv160\bmod256$, so
$$
      F_3(t)\equiv225+64t+80t^2\bmod128.
$$
Even inputs are $1\bmod32$ in output, odd inputs give $113\bmod128$. In the square description of Populations (7) the critical input is even since $(a-u)/32$ is even. Thus odd inputs correspond to odd squares, giving all lifts of $113\bmod128$. Periodicity modulo $2^{d+1}$ of the integer states ensures recurrence on arbitrarily large indices in every case. This proves (14a).
