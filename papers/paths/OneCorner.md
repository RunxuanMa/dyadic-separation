# Four exact sequences of square packing radii and the interval next to the endpoint

The first step of the phase problem can give the actual **maximum separation**. We determine it by a quadratic equation, describe all the maximizing packings, and prove an interval of continuity for the optimal distance sum on its immediate left. This includes both parities of the parameter 39 exponent. The first step here is different from the order-four step giving the many genuine jumps of Paper VI.

Some background on related constructions and finite square problems is provided by [Graham and Lubachevsky](https://doi.org/10.37236/1240), [Nurmela and Östergård](https://doi.org/10.1007/PL00009472) and [Gensane](https://doi.org/10.37236/113). The proof below uses the asymptotic global matching theorem of Paper IV. No certification of individual small populations is claimed.

## 1. Radius formula

Put $s=\sqrt3$, $\alpha=s/2$, $\lambda=2+s$. For any row of the table let
$$
 M+s k=(x+s y)\lambda^j,\qquad n=(M+1)(k+1)/2,\qquad j\to+\infty .
$$
The four rows are
$$
\begin{array}{r|r|r|r|r}
 x&y&D=3y^2-x^2&a_*&q=\lfloor 1/z\rfloor\\ \hline
  2&3&23&-7&2\\
 -1&3&26&-9&2\\
  3&4&39&-9&3\\
 -1&4&47&-12&3
\end{array}
\qquad z=(s-a_*)/D .
$$
Use $M,k>0$. Define
$$
 \begin{gathered}
 v=\frac k{\sqrt{M^2+k^2}},\qquad h_0=\frac M{\sqrt{M^2+k^2}},
 \qquad \ell=Mv=kh_0,\qquad B=v(2v-1),\\
 N=2Mk,\quad L' k\equiv1\bmod M,\quad 0<L'<M,\quad
 Z=2kL',\quad T=Z-1,\quad \zeta=Z/N,\quad \zeta'=(Z-2)/N,\\
 d_x(t)=\frac{1/M-t/2}{\zeta},\qquad
 d_y(t)=\frac{\alpha t-1/k}{\zeta'} .
 \end{gathered}
$$

**Theorem 1.** On each of these four sequences, for every sufficiently large $j$, $T_n$ is the solution with $\ell t$ close to $1$ of the quadratic equation
$$
         (t/2+d_x(t))^2+(\alpha t-d_y(t))^2=t^2 .                 \tag{1}
$$
This root is unique in a fixed neighborhood of $1$ in enlarged units. In the convention of packing congruent closed disks in the unit square with disjoint interiors the exact maximal disk radius is $t/(2+2t)$.

Here is the packing $X^0$. Use the even grid of labels $(i,l)$ in $[0,M]\times[0,k]$, i.e. $i+l$ even. For each label take the unique index $m\bmod N$ with
$$
              m\equiv i\bmod 2M,\qquad m\equiv l\bmod 2k .
$$
Use $F(0)=0$, $F(m)=1/2-m/N$ for $0<m<N$ and extend by periodicity. In unit-square coordinates put the site at
$$
 \left(\frac{i}{M}+d_x(t)(F(m)+F(Tm)),\quad
       \frac{l}{k}+d_y(t)(F(m)-F(Tm))\right).                       \tag{2}
$$
Up to square symmetries and relabeling, every maximum-separation packing agrees with (2) off the origin. The origin itself has strictly positive slack to every site and can move a little into the square. All allowable positions for it lie within $O(B/\ell)$ of the origin in this description. Among packings of maximum separation, the score $S$ is maximized uniquely up to symmetry and relabeling by (2).

There is a constant $c>0$ such that $F_n$ is Lipschitz on
$$
                         [T_n-c k^{-7},T_n].                     \tag{3}
$$
A Lipschitz constant $O(k^6)$ suffices. In particular there are **no** genuine interior jumps on (3). A different scale, $k^{-6}$, is needed for a nonvanishing score variation at this endpoint.

### Arithmetic of the first step

For a general primitive orbit as in [AllLevels §1](AllLevels.md), with $D>0$, let
$$
    L=1-z,\qquad A_*=1/z,\qquad \theta=D/(4s),\qquad
    w_0=\theta L,\qquad w_1=\theta(1-qz).
$$
By [WindowOrder](WindowOrder.md) and [CycleGrids](CycleGrids.md), the limiting maximum parameter is attained uniquely in mass at $r=A_*$ when $w_0>1>w_1$. Indeed the first step joins masses $0,A_*$ by a strictly convex quadratic in the mass with higher right endpoint. In the next determinant-one step the upper neighbor is $1/q$ with error $1-qz$. The subsequent values of $w$ are nonincreasing, so all further right endpoint values decrease strictly. At mass $A_*$ equality requires a single atom and a binary window, by [AllLevels Theorem 1](AllLevels.md), specifically its binary-window argument. Reflection fixes the atom at zero or $1/2$. The two choices are interchanged by a symmetry of the square, translation by the physical image of $N/2$ on the reflected torus. In ordinary coordinates this reflects in one or both midlines.

The table lists **all** primitive orbits with $w_0>1>w_1$. For an elementary finite bound set $v_1=D+qa_*$. Then $0<v_1-sq<4s$, and $D\mid v_1^2-3q^2$ by $D\mid a_*^2-3$. Therefore
$$
       q(s-a_*)\le D\le v_1^2-3q^2<4s(2q+4)s\le72q .
$$
Thus $-70\le a_*\le1$ and $D\le4900$. Reduce the primitive seed by a unit to $-y<x\le y$, so $y\le50$. The integer checks in [one_corner.py](../../scripts/peak_paths/one_corner.py) enumerate these seeds. If one weakens the first condition to $w_0>1/2$, this adds exactly $(1,2),(-2,3)$ of norms $11,23$. The first step on these last two orbits has an interior drop, already considered in [CornerExclusions](CornerExclusions.md). Its high-class separation will obey the same estimates below.

## 2. Exact comparison on the reflected grid

We include the details that will distinguish an exact packing radius from its limiting expansion. Work in enlarged units with separation $\sigma$. For $h=g=1$, $p=0$, use $u,A,\xi,J,\bar J,E_0$ of [CornerScale (6)](CornerScale.md). These exist for every fixed primitive orbit:
$$
 \begin{gathered}
 J=(1/(2v),\xi),\quad \bar J=(1/(2v),-\xi),\quad
 A=A_*+O(N^{-1}),\quad \xi=1/s+O(N^{-1}),\\
 u=2v-(B/v)A Z/N,\qquad
 E_0=(v,h_0)-BA(J+T\bar J)/N,\qquad
        |E_0|=|E_0+BA\bar J|=u .
 \end{gathered}
$$
Then $E_0=(u/2,\alpha u)$ since its first component is $u/2$. Thus $u/\ell$ solves (1) with
$$
          d_x=BA/(2v\ell),\qquad d_y=BA\xi/\ell .
$$
After writing $\ell t=w$ and multiplying (1) by $\ell^2$, its left side minus its right side tends to a quadratic in $w$ with a simple root at $1$. In fact the two scaled shifts become $(1-w)/(2z)$ and $\alpha(w-1)/z$ and the limiting derivative of the difference is $-2/z$. Also
$$
                     N(u-1)/B\longrightarrow
                   m_1=\theta(A_*-1)-A_* .
$$

Suppose a sequence of packings has actual parameters $N(\sigma-1)/B\to m_1$ and limiting mass $A_*$ at the one-site optimum. This hypothesis holds for any sequence of maximum-separation packings for the four rows, by CycleGrids Theorem 1 and the preceding arithmetic. It also holds on the high branch through the additional two first steps when the actual parameters converge to their first endpoint and the masses converge to $A_*$. In all arguments below $2\theta L>1$. Choose the symmetry with limiting site zero.

CycleGrids §§2–3 and CornerScale §3 apply to arbitrary such packings, including those whose wall points have retreated into the interior. The displacement in the side-$\ell$ square is $O(B)$. After restoring wall normals and reflecting, write it as
$$
                B(J f_i+\bar J f_{Ti})
$$
at diagonal index $i\bmod N$, with $f$ odd. We reserve $i$ from now on for this index. Put
$$
 \begin{gathered}
   x_i=f_{i+1}-f_i+A/N,\quad x_{-1-i}=x_i,\quad \sum_i x_i=A,\\
 H_i=\sum_{j=i}^{i+T-1}x_j,\qquad Y_i=\sum_{j=i}^{i+Z-1}x_j,\qquad
       G(v')=v'(A-v'),\\
 \Delta=N(\sigma^2-u^2)/(2B)=o(1),\qquad
 \theta'_k=NB|\bar J|^2/2=\theta+O(1/N).
 \end{gathered}
$$
The restored positive diagonal vector is $E_0+B(Jx_i+\bar J H_{Ti})$. Consequently
$$
 \begin{split}
 N d_i x_i&\ge\Delta+\theta'_k G(H_{Ti}),\qquad d_i=1+O(1/N),\\
 Y_i+Y_{Ti}&\ge -C N^{-1}(Y_i^2+Y_{Ti}^2+\Delta^-)
                             \quad\text{on ordinary starts}.
 \end{split}                                                       \tag{4}
$$
Here $a^-=\max(0,-a)$. The first line uses restoration, the second applies within open squares in the reflected grid, and there are $O(k)$ omitted starts. The congruences $T^2=1,\ TZ=Z\bmod N$ hold. The $x_i$ have bounded absolute sum and converge weakly to $A_*\delta_0$ on the phase circle $i/N$. We have $\sum x_i^-=o(1)$, since $H$ converges in integral norm to $A_*\mathbf1_{(1-z,1)}$ by CycleGrids, so (4) has total negative bound tending to zero.

For the reference $f_i^0=A F(i)$, its mass $x^0$ has $A/2$ at $0,-1$ and vanishes elsewhere. Every length-$T$ window has mass zero or $A$ except for those starting at $0,-T$, both of mass $A/2$. Their conjugates have positive $x^0$. Thus the exact diagonal lengths are $u$ except for the two reflected copies at $0,-1$, which are strictly longer, since the term $N d_i x_i^0$ there tends to infinity. Horizontal projections are $u+B(Y_i+Y_{Ti})/(2v)$ with $Y\ge0$, so the packing is feasible at $u$. Other pairs have a fixed margin. In particular the horizontal edge at the origin has strictly positive excess of order $B$. The reference respects both walls of every corner by the reflection identities, and coincides with (2).

## 3. Localization with no additive grid error

Write $d(i)$ for distance in index steps from $i$ to $\{-1,0\}$. For any sufficiently small fixed $\eta>0$, we claim
$$
 \begin{aligned}
  |\Delta|+\sum x_i^-+\sum_{d(i)\ge\eta N}|x_i|&\le C_\eta\Delta^-,\\
               \sum d(i)|x_i|&\le C N\Delta^- .                  \tag{5}
 \end{aligned}
$$
In particular there is no additive constant in the second line. We prove the estimates along arbitrary extracted sequences as above. The constants can be made uniform when all limits satisfy the hypotheses, by the contradiction argument itself.

For the first line let $d$ be its left side, which tends to zero. Take $\eta<\min(z,L)/20$. If the bound fails, extract $d>0$ with $\Delta^-/d\to0$. Because the total of the $x_i$ is $A$, the short windows satisfy $-d\le H_i\le A+d$. Thus $G(H_i)^-\le C d$ and $x_i^-\le C d/N$. In addition
$$
                  \sum_{d(Ti)\ge\eta N} G(H_i)^+\le C N d         \tag{6}
$$
by (4).

On any compact subinterval of the open gap $(0,1)$, the absolute mass of $x$ is $O_{\rm comp}(d)$. To see this, for any fixed $0<u<\eta$ choose a start $u/2<i/N<3u/4$ with $d(Ti)\ge\eta N$ and $G(H_i)^+=O_u(d)$. There is a positive fraction of such starts by (6) and equidistribution. Here $H_i\to0$ uniformly by weak convergence and the small total negative mass. Thus $H_i=O_u(d)$, controlling the entire positive tail from $u$ to $\eta$ since the window contains it. Use reflection for the other tail. This proves the assertion. In particular $(f-f^0)/d$ is bounded with bounded variation on these compact sets. Its additive constant is controlled by oddness at $N/2$.

Use piecewise constant interpolation, and take a local integral limit $v_0$ on the gap by compactness. On compact sets off $0,L$ we then have local integral convergence
$$
      (H-H^0)/d,\ (Y-H^0)/d\longrightarrow
           U(x)=v_0(x+z)-v_0(x) .
$$
For the extra step use $Y_i-H_i=x_{i+T}$. Consequently $G(H)/d$ tends there to $A_*(2\mathbf1_{(0,L)}-1)U$. This is integrable on the circle. Indeed (6) bounds its positive part after imposing the fixed restriction on the conjugate, which costs just the factor $1-2\eta$ in the limit, and the negative part is bounded. For this use of joint uniformity, approximate on compact intervals in integral norm by a continuous function and bound the error by the unrestricted marginal sum. The unweighted sample $(i/N,Ti/N)$ is jointly uniform by the irrational limit of $T/N$. The same argument with both phases in compact subsets of $(0,L)$ gives $U(x)+U(x')\ge0$ almost everywhere there by (4), since the scaled quadratic error vanishes, $\Delta^-/(Nd)\to0$ and the wall fraction tends to zero. Hence $U\ge0$ on $(0,L)$. Also $\int U=0$ by subtracting translates after clipping $v_0$ and using $|U|$ for domination.

Take $\gamma=\lim\Delta/d\ge0$ after extraction. Testing the first line of (4) against nonnegative continuous functions compactly supported off zero gives
$$
          \partial_t v_0\ge \beta\,dt,\qquad
          \beta=\gamma+2\theta A_*\int_0^L U\ge0 .
$$
In this passage divide first by $d_i$, restrict the conjugate off fixed neighborhoods of the two cuts, and use joint uniformity there as before. In the omitted neighborhoods discard positive penalties and use the uniform bound $G^-/d\le C$ before shrinking them. The reference increments have no mass in the tested part of the gap.

Use $w=(A_*/L)\mathbf1_{(0,L)}$ and $C(x)=\int_{x-z}^x w$. Then $C(0)=0$, $C\ge0$, $\int C=1$ and $C'=w-w(\cdot-z)$. Integrating by parts with the monotone representative of $v_0$ clipped at heights $\pm R$ and letting $R\to\infty$ gives
$$
                       \beta\le\int w U
                           = (A_*/L)\int_0^L U .
$$
Indeed the endpoint jump is multiplied by zero, the derivative on each compact inner interval agrees with that of $v_0$ for large $R$, and the difference of clipped translates is bounded by $|U|$. Since $2\theta L>1$, this forces $\gamma=\beta=0$ and $U=0$ on the low interval. A nondecreasing function with $v_0(x+z)=v_0(x)$ for almost all $0<x<L$ is constant throughout the open gap. Oddness gives zero.

We now have $N^{-1}\sum G(H_i)^-/d\to0$ by boundedness and local convergence, so $\sum x_i^-=o(d)$ by (4). On compact sets in the gap the measures $x/d$ tend locally to zero by the primitive convergence and bounded variation. The negative mass bound makes their absolute mass tend to zero there as well. This contradicts the definition of $d$, proving the first line of (5).

For the moment estimate set $e=\Delta^-$. On $1\le i\le\lceil\eta N\rceil$ put
$$
                        R_i=\sum_{j=i}^{\lceil\eta N\rceil}x_j^+ .
$$
We have $H_i=R_i+O(e)$ by the first line of (5). Also $R_i\le A/2+O(e)$ by reflection. Thus $R_i\le C(G(H_i)^++e)$. Among positive indices, those with $d(Ti)\ge\eta N$ include $1$ and have bounded gaps by the irrational rotation, uniformly for large grids. Since $R_i$ is nonincreasing, its entire sum is bounded by a constant times the sum on these selected indices. Equation (6), now with $d=O(e)$, gives $\sum R_i=O(Ne)$. Charge the negative mass and the exterior contribution directly by the first line of (5), and reflect. This proves the second line and completes (5). $\square$

## 4. The packing and the last interval

For a packing maximum on any of the four sequences, feasibility of (2) gives $\Delta\ge0$. The estimates (5) force $\Delta=0$ and $x_i=0$ off $0,-1$, hence $x=x^0$ by total mass and symmetry. The primitive is fixed by oddness. Every original wall site other than the origin has an incident diagonal of restored length $u$, so its normal coordinate could not have retreated. Indeed restoration lengthens that diagonal by at least a fixed multiple of the total retreats on it, since its oriented components stay bounded below by positive constants. The only diagonal represented by the two exceptional indices is the edge at the origin. The $O(B)$ displacement bound in enlarged units holds before restoration. In particular if the other sites of (2) are held fixed, any placement of the last site in a packing maximum must fill the missing corner neighborhood. The matching cannot interchange the physical axes relative to these fixed sites, since an unchanged pair of horizontal neighbors at distance $1+o(1)$ in enlarged units would require a vertical pair of this distance in the reference, which has vertical spacing $2h_0$. Nor can it change parity on the same axes, since opposite parity sites have distance bounded away from zero. Hence the fixed sites occupy all but that one matched label. Conversely any sufficiently small inward move of the origin preserves feasibility by the strict inequalities on its incident edges. In this small corner neighborhood each partial derivative of the score with respect to that point is strictly negative. For example the corresponding force divided by $n$ converges to the respective derivative of the uniform square potential at the corner, by convergence of the empirical measures and truncation in a small ball. Thus (2) is the only score maximizer up to symmetries. This also proves
$$
               F_n(T_n)-S(X)\longrightarrow -c_D A_*\Phi(0,0).
                                                                    \tag{7}
$$

We give details of the opening just to the left, since a tiny separation interval by itself would not imply continuity. Suppose $0<e=-\Delta$ and $Ne\le c_0$ for a small fixed constant. All such optimizers have the preceding limit by the first-step maximum. From (5),
$$
 \sum_i|x_i-x_i^0|+\sum_i|f_i-f_i^0|+\sum_i|H_i-H_i^0|
                           \le C Ne .                              \tag{8}
$$
Indeed the off-center mass bounds the on-center changes by symmetry. Collapsing each half of the circle to its central index costs at most the sum in the second line of (5) in the primitive norm. This follows also by summing the absolute tails on each side and using $f_0=f_{N/2}=0$. Taking a difference of two translates gives the last term.

The exceptional corner must still have its nominal position at a score maximizer. With the corner restored, its incident diagonal and horizontal edges have strict slack at least a fixed positive multiple of $B$, by (8) for sufficiently small $c_0$. Here the diagonal neighbor is interior and the horizontal neighbor could have an inward vertical retreat, which does not shorten the horizontal projection. All other distances to the corner have a fixed margin. Moving just the corner back is feasible and strictly improves the score if it had moved. For the other sites the sum of normal retreats is $O(BNe)$. In fact on each diagonal other than the two central copies the restored excess above $\sigma$ is bounded by
$$
                  C B\big(|x_i|+(|H_{Ti}-H^0_{Ti}|+e)/N\big),
$$
from the exact expansion and $G(H^0_{Ti})=0$. Sum and use (8) and the incident diagonal bound for every other wall site. Thus in enlarged units the sum of all site distances from the reference packing $X^0$ is $O(BNe)$.

At each such optimizer take the velocity toward $X^0$, with the indicated alignment. This is allowed by every wall. For an actual active edge of vector $E$ and target $E^0$,
$$
 E\cdot(E^0-E)=\tfrac12(|E^0|^2-|E|^2-|E^0-E|^2)
             \ \ge\ Be/N-C B^2 N^2 e^2 .
$$
For $Ne$ as small as $c_0$ this last estimate alone would lose a factor $N$. We therefore use pressure averaging below to obtain a velocity opening all the contacts at the required score cost.

### A pressure estimate with a small applied force

Suppose there is a nonnegative equilibrium on the active edges and walls with edge loads $\lambda_E$ normalized by $\sum\lambda_E=N$ and applied force at each site bounded by $1/N$ in enlarged units. The equilibrium convention is
$$
  g_i+\sum_j\lambda_{ij}(X_i-X_j)=\sum_\nu b_{i,\nu}\nu,\qquad b_{i,\nu}\ge0
$$
at the present positions $X_i$, with $\nu$ outward on each active wall. We claim
$$
               \sum_{\rm horizontal}\lambda_E=O(1),\qquad
                       \max_E\lambda_E=O(1).                       \tag{9}
$$
Test first with velocity returning to the undeformed grid. All active wall terms vanish. On horizontal contacts the product with the edge is at least $cB$ by $2v=1+B/v$, $\sigma=1+O(B/N)$ and the $O(B)$ displacement. On diagonals the product is bounded below by $-C B/N$ by the same squared-length identity, since $B=O(1/N)$. The total applied work is $O(B)$. This proves the horizontal estimate.

For the diagonal bound use as test velocities $Jp_i+\bar Jp_{Ti}$ for arbitrary odd arrays $p$ on the reflected grid. They are tangent to all nominal walls. Write $\dot x_i=p_{i+1}-p_i$ so these arrays of increments range over all reflection-symmetric arrays of sum zero. Distribute the load of every actual diagonal evenly among its reflected positive copies and orient them by increasing index. Each has bounded multiplicity. Let $\alpha_i$ be the resulting loads and $D_i$ the oriented actual diagonal vectors brought into these reflected coordinates. Thus $\alpha_{-1-i}=\alpha_i$, $D_{-1-i}=D_i$, and
$$
       D_i\cdot J=1+O(1/N),\qquad D_i\cdot\bar J=O(1/N).
$$
The diagonal work is
$$
   \sum_i\alpha_i\left[(D_i\cdot J)\dot x_i
          +(D_i\cdot\bar J)\sum_{j=Ti}^{Ti+T-1}\dot x_j\right].
$$
Use $\dot x$ equal to the uniform probability on a chosen reflection pair minus the uniform probability on all indices. Then $p$ and all velocity differences are bounded. The horizontal and applied work are bounded by the first estimate and the force assumption. The second diagonal term is bounded since $\sum\alpha_i\le N$. Thus $\alpha_i$ is bounded on the chosen pair by the first term, proving (9). This argument applies to every such equilibrium, including one with zero applied force.

### Opening all active edges

In enlarged units denote the unit-square score by $\mathscr S$. For each optimizer as above, with $Ne\le c_0$, there exists an allowed velocity $V$ satisfying
$$
              E\cdot V_E\ge Be/N\quad\text{on every contact},
          \qquad D\mathscr S[V]\ge -C_1 n BNe/\ell .               \tag{10}
$$
Otherwise the linear alternative for this finite system gives an equilibrium as in (9), with applied force $p\nabla\mathscr S$ for some $p\ge0$ satisfying
$$
             p C_1 n BNe/\ell < Be .
$$
Indeed the multipliers of the contact inequalities must have positive total for a strict contradiction, so can be normalized to $N$. Each applied force has size at most $1/(C_1N)$ since the score gradient per site is bounded by $n/\ell$. Choose $C_1\ge1$. Use the velocity $V^0$ toward $X^0$ in that equilibrium. All wall terms vanish. The summed square error term is bounded by $C(BNe)^2$ by (8), the total displacement estimate, bounded degree and (9). It follows that
$$
    \sum_E\lambda_E E\cdot V_E^0\ \ge\
                       Be-C(BNe)^2\ge Be/2
$$
by decreasing $c_0$, since $BN$ is bounded. On the other hand $|p D\mathscr S[V^0]|\le (C/C_1) Be$, a contradiction for a sufficiently large fixed $C_1$. All constants used for (9) and for $V^0$ were independent of this last choice.

Scale the direction in (10) by $1/e$. A short ray then increases $\Delta$ at rate at least one by the squared distance inequalities, with score cost $O(nBN/\ell)=O(k)$ per unit $\Delta$. Slack inequalities persist for a sufficiently short time at the given optimizer. Here one uses the prescribed spacing if the optimizer is tight. If already strictly feasible, the value persists immediately to the right. Thus we obtain right continuity and a uniform one-sided derivative bound in the interior of $-c_0/N\le\Delta<0$. Left continuity, including at $\Delta=0$, follows by compactness. Adding the derivative estimates on the finitely many semialgebraic pieces proves the Lipschitz bound. Since $d\Delta/dt\asymp k^5$, this gives (3) as stated. $\square$

## 5. The next scale

For completeness put $\kappa=\theta A_*^2/(2s)$, $P(x)=-\Phi(x/s,x)$ and use $\Delta(t_k(\tau))=-\tau/k$ with $\sigma=\ell t_k(\tau)$. For all four sequences the limit for $\tau\ge0$ is
$$
 F_n(t_k(\tau))-S(X)\ \longrightarrow\
 c_D A_*\max_{\kappa\mathbb E\max(R,R')\le\tau}\mathbb E P(R).
                                                                    \tag{11}
$$
As in CornerScale, $R$ is nonnegative and $R'$ is an independent copy. Indeed all competing limits now have the unique mass and binary shape of §1. The localization and cut estimate of CornerScale §§4–5 use only this binary endpoint, $2\theta L>1$ and the actual inequalities (4). They give the high bound for the one forced site, without a lower-mass alternative. The matching construction in CornerScale §6 applies unchanged, including the reference at zero. This proves (11), uniformly on compact nonnegative intervals by monotonicity. In particular for $0\le\tau\le\kappa/2$ the right side equals $c_D A_* P(\tau/\kappa)$. The finite Lipschitz conclusion of (3) is on a smaller scale. A limit of values without a motion argument would not give (3).

## 6. Replaying finite checks

Run `python scripts/peak_paths/one_corner.py` from the repository root. Besides the exhaustive seed calculation, the script checks five finite examples of (1)–(2) including the label count $1435$. It brackets $kt$ by rational endpoints of difference $10^{-45}$ using signs in $\mathbb Q(\sqrt3)$. On $2/s<kt<2k/M$ both shifts are positive and the checked endpoint inequalities give $d_x,d_y<t/20$. The integer grid check uses $2NF(i)$ to verify every wall condition, all horizontal projections and the three possible diagonal vectors. Their lengths are $t,t,\sqrt{(t/2+d_x)^2+3t^2/4}$. For other pairs use either a vertical difference at least $2/k$ or a horizontal difference at least $3/M$ before perturbation. The shift bounds and $kt<5/4$ leave both above $t$ after perturbation. These sample checks only certify feasible packings. The global optimality statement in Theorem 1 is asymptotic in the index and has no computed lower cutoff.
