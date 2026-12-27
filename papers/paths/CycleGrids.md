# Complete reflected grids with arbitrary fixed common divisor

We prove the square reduction for [CycleWindows](CycleWindows.md) and a finite jump exclusion on the regular intervals. The arithmetic consequences are in [CycleCounts](CycleCounts.md). Constants in this note may depend on the fixed orbit, including its common divisor.

## 1. Notation and conclusions

Take $s=\sqrt3$, $\lambda=2+s$, a primitive seed $(x,y)$ of positive $d=3y^2-x^2$ with $y>0$, and any fixed integer $g\ge1$. Use
$$
 \begin{gathered}
 M+s k=g(x+s y)\lambda^j,\quad j\longrightarrow\infty,\quad
 D=g^2d,\quad n=\left\lceil\frac{(M+1)(k+1)}2\right\rceil,\quad
 N=2Mk/g,\\
 v=\frac k{\sqrt{M^2+k^2}},\qquad h_0=\frac M{\sqrt{M^2+k^2}},
 \qquad \ell=Mv=kh_0,\qquad B=v(2v-1),\\
 \theta_k=\frac{NB}{8v^2h_0^2}\longrightarrow\theta=\frac{gd}{4s},
 \qquad c_D=Ds/128,\qquad t(m)=\frac{1+mB/N}{\ell}.
 \end{gathered}                                                     \tag{1}
$$
The complete grid $X$ in the side-$\ell$ square consists of $(iv,j' h_0)$ with $i+j'$ even and $0\le i\le M$, $0\le j'\le k$. Scores always use the unit square. Spacings $\sigma$ in the enlarged square have parameter $\mu=N(\sigma-1)/B$. Use $z=(s-a_*)/d\in(0,1)$ from [AllLevels §1](AllLevels.md) for the primitive seed, and $P_*=-\min\Phi>.31$ from [VacancyScore §2](../square/VacancyScore.md).

Define the profile and its rightmost inverse by
$$
    \mathcal M_g(r)=\theta H_g(r)-r,\qquad m_*=\max_{r\ge0}\mathcal M_g(r),
    \qquad R_g(m)=\max\{r\ge0:\mathcal M_g(r)\ge m\}.
$$
Here $H_g$ uses $z$ and the common mass on one layer as in CycleWindows. The maxima exist for $m\le m_*$ since $\mathcal M_g$ is continuous and tends to $-\infty$ by CycleWindows (2) and WindowOrder (9).

**Theorem 1.** For all these orbits,
$$
 \begin{aligned}
  N(\ell T_n-1)/B&\longrightarrow m_*,\\
  F_n(t(m))-S(X)&\longrightarrow c_D P_*\, g R_g(m)
 \end{aligned}                                                       \tag{2}
$$
in the second line at all continuity points $m<m_*$. The convergence is uniform on compact intervals of such points.

**Theorem 2.** There are constants $C,c>0$ such that for all sufficiently large $j$, every configuration of $n$ points with actual enlarged spacing $1-e$ and $C/N^2\le e\le c/N$ admits a velocity increasing all its shortest distances. In particular there are no true jumps there.

Consider the steps of [WindowOrder §1](WindowOrder.md) with endpoints $HA,hK$, $A=1/(\delta+L)$ and $K=1/\delta$. Use
$$
 m_0=\theta(gA-1)-gHA,\qquad m_1=\theta(gK-1)-ghK,\qquad
                         w=\theta L .                              \tag{3}
$$
On steps with $w<1$, take $H>0$ or $g$ odd. For all sufficiently large $j$ the functions $m\mapsto F_n(t(m))$ are Lipschitz with a common constant on any fixed compact subinterval of $(m_1,m_0)$. They have the same property on a neighborhood of $m_1$ if
$$
                      2\theta(1-\delta/g)<h .                       \tag{4}
$$
At the finitely many orbits with $g$ even and $\theta(1-z)<1$, this statement leaves out the portion of the upper feasible range governed by the first step (3) of CycleWindows.

## 2. The finite index group

On the reflected even torus $(i,j')$ modulo $(2M,2k)$ write $M'=M/g$, $k'=k/g$. Choose $L' k'+R'M'=1$, $0\le L'<M'$, and set $Z=2L'k'$, $T=Z-1$. Use coordinates
$$
      I=(a,b)=((i-j')/2\bmod g,\ L' k'i+R'M'j'\bmod N).
$$
The inverse is
$$
       i=b+(1-T)a\bmod 2M,\qquad j'=b-Za\bmod 2k .
$$
Indeed $1-T=2R'M'$ and $Z=2L' k'$ make the inverse independent of the lifts. The two diagonal steps and their sum are
$$
             P=(0,1),\qquad Q=(1,T),\qquad P+Q=(1,Z).
$$
Reflection across the horizontal axis is the involution
$$
    \mathcal I(a,b)=(b-Ta,Tb+(1-T^2)a),
           \qquad \mathcal I P=Q,\qquad\mathcal I Q=P .
$$
The phase of $I$ is $(a,b/N)$. We have
$$
               T/N=z/g+O(N^{-2})                                   \tag{5}
$$
by [ResidualModes (9)](../square/ResidualModes.md). In the limit write $T_\infty=(1,z/g)$ for the translation called $T$ in CycleWindows. Use $\nabla_P p(I)=p(I+P)-p(I)$ and similar notation for other steps.

Two consequences will be used repeatedly.

* For sampled arrays with bounded supremum and bounded total variation in the $P$ direction, the sum on any segment of $Q$ steps of length at most $N$ equals the length times the full mean plus $o(N)$, uniformly. Split the segment into residues modulo $g$. The phase increment of each part tends to $z$. Geometric sums for each fixed nonconstant frequency, interval approximation, and summation by parts prove the claim. The same assertion holds for $P+Q$. For segments along a wall one may also use the vertical step $P-Q$, whose phase increment after $g$ steps tends to $-z$.
* When testing an array $A(\mathcal I I)$ against a continuous function of the physical position $(i/M,j'/k)\bmod 2$, its total divided by $gN$ equals the product of the two means plus $o(1)$. Here $A$ has the bounds of the previous item. Split a physical rectangle into rows and use horizontal steps, on which $\mathcal I$ acts as the identity on the step. On a row segment of length comparable to $k$ the same rotation argument gives error $o(k)$. Continuous approximation by rectangles suffices. The physical mean is normalized area on the period-two square.

## 3. Global compactness at bounded parameters

Take arbitrary competitors with actual parameter bounded below by $-C_0$. Apply [SurfaceMatching](../square/SurfaceMatching.md) at side $\ell/(1-C_0 B/N)$, whose change from $\ell$ is $O(k^{-3})$. The nearest integers and bounded capacity gap are unchanged. The population is exactly the full count. When both dimensions are even the larger parity class is the even one. Otherwise reflection across a midline with odd grid dimension interchanges the two. Therefore after symmetry, scaling back and matching, the maximal displacement $A_0$ is $o(1)$ and the sum $E$ of squared changes of the diagonal vectors is $o(1)$.

We give the compactness details because the mean along a diagonal cycle need not vanish for $g>2$. Restore the wall normals to zero, and extend the displacement $(U,V)$ by vector reflection. Write $p^0=vU+h_0 V$ so $vU-h_0V=p^0\circ\mathcal I$ and $p^0(-I)=-p^0(I)$. With $W$ the sum of absolute normal retreats before restoration,
$$
 W+\sum|\nabla_P p^0|=O(E+B),\qquad
 \sum|\nabla_Q p^0|^2=O(E+A_0W)=O(A_0),\qquad E=O(A_0).                        \tag{6}
$$
The summed negative parts of the original diagonal projections are $O(E+B)$ by squaring the length constraints. The sum of the projections is the negative weighted sum of the retreats, with weights bounded above and below, giving the first estimate. Each diagonal in the reflected grid has bounded multiplicity. The sum of squared normal corrections is $O(A_0 W)$. The sum of absolute squared length changes on all short edges is $O(1)$ by the matched triangles of SurfaceMatching §4, or by [GridMotion (3)](GridMotion.md). Multiplication by $O(A_0)$ and the rotation estimate in ResidualModes §§1–2 give $E=O(A_0)$.

Suppose $A_0/B\to\infty$ on a subsequence. As in ResidualModes §§4–5, each $p^0/A_0$ on a layer has bounded variation. To recall the one-sided control, put $b_0=\nabla_P p^0$, $d_0=\nabla_Q p^0$. The restored diagonal inequality gives $b_0(I)\ge-C(B/N+d_0(\mathcal I I)^2)$ by absorbing the square of a negative $b_0$. On a $Q$ path of $l\le N$ steps the sum of $d_0^2$ is $O(l A_0/N+A_0^2)$ by the spacing $c/l$ within each layer from (5) and bad approximability of $z$. For long segments partition into a bounded number of shorter segments as necessary. This estimate follows by averaging over disjoint arcs of length comparable to $1/l$ and adding the variation of $d_0^2$ in the $P$ direction, which is $O(A_0^2)$. Thus over $l$ positive steps the normalized function can decrease by at most $C(l/N+A_0)$.

The layer limits in $L^1$ give pointwise convergence at all continuity points, including along approaching phases by this one-sided bound. At least one limit is nonzero. Otherwise the one-sided bound rules out a normalized peak of either sign, making both restored components $o(A_0)$. The restored length at an incident diagonal exceeds the actual length by at least a fixed multiple of each restored normal. This gives $A_0=O(\max|p^0|+B/N)$, a contradiction. Call the limit $f$. At any layer and any pair of continuity points of the difference $f(X+T_\infty)-f(X)$, use a bottom-wall horizontal edge with starting phase approaching $X$. There are such edges by taking steps of $g$ horizontal spacings. The restored horizontal coordinates only increase the projected length there, and the vertical difference is $O(A_0)$. The horizontal allowance $O(B+A_0^2)=o(A_0)$ forces $f(X+T_\infty)\ge f(X)$ almost everywhere. The difference has global mean zero. Ergodicity of $T_\infty$ now forces $f$ to be constant, and its oddness forces zero. This proves
$$
                           A_0=O(B).
$$
The argument uses oddness across the full group, with no oddness assumption on separate layers. Summing the diagonal inequalities gives $\mu=O(1)$ since $E=O(B)$.

Normalize $p=p^0/B$, $b=\nabla_P p$, $d_Q=\nabla_Q p$, and use $J=(1/(2v),1/(2h_0))$, $\bar J=(1/(2v),-1/(2h_0))$. With actual spacing $\sigma$, set
$$
 \begin{aligned}
 E_I&=(v,h_0)+B[J b(I)+\bar J d_Q(\mathcal I I)],\\
 \alpha_I&=(|E_I|^2-\sigma^2)/(2B)\ge0,\\
 \alpha_I&=b(I)+[\theta_k d_Q(\mathcal I I)^2-\mu]/N
                           +O(|b(I)|/N+1/N^2).                    \tag{7}
 \end{aligned}
$$
This is the expansion of [LowPeak (7)](LowPeak.md). In particular $\alpha_{-I-P}=\alpha_I$, $|b(I)|\le\alpha_I+O(1/N)$ and $\sum |b|=O(1)$.

After extraction let $p\to f$ in $L^1$ and use the same letter $\mu$ for the limit of the actual parameters. We have $d_Q\to d_f=f(\cdot+T_\infty)-f$ in $L^2$, using piecewise constant interpolation and boundedness. Summing (7) on any segment within any layer, the contribution of the square term minus $\mu$ divided by $N$ equals the fraction of the layer times $r=\theta\langle d_f^2\rangle-\mu$ plus $o(1)$ by §2. Thus the grid measures of $\alpha$ converge weakly on each layer to $\partial_t f+r\,dt\ge0$, all of the same mass $r$. The bottom-wall test now gives $d_f\ge-1$ since $v(2v-1)=B$. Convergence at continuity points follows from $b\ge-O(1/N)$. This proves precisely (1) of CycleWindows and
$$
                        \mu=\theta\langle d_f^2\rangle-r.           \tag{8}
$$

## 4. Score and realization

For $\pi(I)=(i/M,j'/k)\bmod2$, we claim
$$
 S(Y)-S(X)=-\frac{nB}{4}\sum_I\Phi(\pi(I))\,b(I)+o(1)
           =-\frac{nB}{4}\sum_I\Phi(\pi(I))\,\alpha_I+o(1).       \tag{9}
$$
We specify the changes from [VacancyScore §§2–3](../square/VacancyScore.md) with no vacancy.

1. The Fourier bound (9) there for the grid force $\psi_k$ is unchanged. In the diagonal primitive omit all modes with $b'/M+d'/k$ an even integer. The modes $(0,0)$ and $(-M,-k)$ vanish by oddness. Any other omitted mode has $b'/M+d'/k=0$ and both absolute frequencies comparable to $k$, since $g$ is fixed. The omitted force is $O(k^{-2})$ uniformly as there are $O(g)$ such modes. The contribution to the score is $O(nB\,gN/(\ell k^2))=o(1)$. For the remaining modes the spacing and multiplicity estimates there still hold. The rational separation bound for nonzero values of $b'+Md'/k$ is at least $1/k$ and the multiplicity is $O(g+1)$. Thus the normalized discrete primitive still converges uniformly to $\Phi$.
2. The total normal restoration is $O(B)$, hence its score cost is $O(nB/\ell)=o(1)$. The wall tangent term from the two missing copies has sum $o(k)$ before multiplication by $O(nB/\ell)$. Indeed on each wall, every subsegment of fixed positive relative length samples all layers equally by §2. The global mean of $p$ is zero, and the tangential force tends uniformly to a continuous function along each wall. The Taylor remainder is $O(n^2B^2/\ell^2)=o(1)$ by the reciprocal distance sum. Summation by parts on each cycle proves the first equality in (9).
3. The replacement by $\alpha$ uses (7), $\int\Phi=0$ and the physical averaging assertion of §2. All these arguments work for $g=1$ as well.

Since $nB/4\to c_D$, we have an upper limit $c_D P_*\,g r$. We next show that for any $f,r$ in (1) of CycleWindows with $\theta\langle d_f^2\rangle-r>m$, gains arbitrarily close to this upper bound are possible at parameters strictly above $m$.

First smooth $f$ in the circle variable with an even kernel, then multiply by a factor just below one. Keep $r$ unchanged. This retains the derivative bound, makes $1+d_f$ bounded below by a positive constant, and preserves the strict parameter inequality for sufficiently small changes. Approximate $\partial_t f+r\,dt$ on each layer by finitely many atoms, with equal layer totals $r$ and the reflection of the measures. Approximation with arbitrarily small interval discrepancy is possible by partitioning the continuous densities into small cells and symmetrizing. Put the atoms at grid indices with phases approaching the indicated ones and with physical positions approaching minimizers of $\Phi$. Indeed one may first take any site near a minimizer in a prescribed layer by a bounded physical index change. Horizontal steps in multiples of $g$ preserve the layer and give phase increments tending to $z$. A growing number $o(k)$ of such steps gives the required approximations. Reflection of mass indices is $I\mapsto-I-P$. It preserves the limiting physical value by $\Phi(-x)=\Phi(x)$. Split weights at fixed phases equally between a choice and its reflection. These rules allow distinct indices for any fixed list.

Denote the resulting weights by $\beta_I$. Take $\tilde p$ with $\nabla_P\tilde p=\beta-r/N$ and with means on the layers equal to those of the smooth $f$. This makes $\tilde p$ odd. Its samples are uniformly close to those of $f$ by the interval approximation. For clarity, the finite partition may be taken successively finer by a diagonal choice as $k$ grows, so that this error tends to zero, the sum of weights is always $gr$, and the physical values converge uniformly on the supports. Put $D_0=\nabla_Q\tilde p$ and
$$
 \bar H_a=\frac1N\sum_{I\text{ in layer }a}D_0(\mathcal I I)^2,
 \qquad
 \nabla_P p(I)=\beta_I-r/N+
        \theta_k[\bar H_a-D_0(\mathcal I I)^2]/N .                 \tag{10}
$$
Take the same means as before. Every layer sum of these increments is zero. The correction respects mass reflection and sums to $o(1)$ on any segment by §2, since the arrays before sampling have bounded variation. Thus $p$ is odd, $p-\tilde p=o(1)$ uniformly, and $\bar H_a\to\langle d_f^2\rangle$.

Give the sites displacement $B(Jp(I)+\bar J p(\mathcal I I))$. The reflected symmetries give zero normal displacement, with fixed room to all nonincident walls. For each positive diagonal its squared length is at least
$$
 1+2B\left[(1-O(B))\beta_I+
                (\theta\langle d_f^2\rangle-r+o(1))/N\right]
$$
by (10) and the expansion of (7). The negative orientation follows by reflection. Horizontals have slack of order $B$ by the strict margin and uniform approximation of the smooth $d_f$ by $\nabla_{P+Q}p$. Other distances have fixed slack. Formula (9) in its first form and physical averaging in (10) give limiting gain $c_D P_* g r$. This realization uses arbitrary strict inequalities in the limiting problem.

Apply (8)–(10) first to packing maxima, then to score maxima. The packing limit follows by approximating the maximal parameter from below. At $m<m_*$ the upper bound for the gain uses $R_g(m)$, and the strict realization yields the lower bound with $R_g(m+)$ by taking levels decreasing to $m$. At continuity these bounds agree. Uniformity follows by monotonicity on compact intervals of continuity. This proves Theorem 1. $\square$

## 5. Below the bounded scale

We give the modifications of [GridMotion](GridMotion.md) for Theorem 2. Let $N^2e\to\infty$ and $Ne\to0$. Matching and the estimates (3)–(6) there apply on the index group of §2 with $A=A_0$, $M_1=A+Ne$ and $p^0$ unscaled. In detail, the extra loss in the sum of diagonal projections is now $O(Ne)$ in place of $O(B)$. The total squared-length variation on short edges used in the rotation bound remains $O(1)$ since the side changes by $o(1/k)$. Thus
$$
 \sum|\nabla_P p^0|+W=O(M_1),\quad
 \sum |d_0|^2=O(A),\quad
 p^0(I+jP)\ge p^0(I)-C(je+jA/N+AM_1),\quad 0\le j\le N .
$$
For the last bound use the same disjoint arcs as in §3 with $P$ variation of $d_0^2$ bounded by $O(AM_1)$.

As in GridMotion §1, take $r'=\lfloor N\sqrt e\rfloor$. From the maximum of $p^0$ one can reach a bottom wall with room for $r'$ horizontal steps in $O(k)$ positive steps. Indeed successive bottom hits differ by $2k$ horizontally, a distance $\gg k$ even modulo $M$ since $M/k\to s$. The total further loss of the projection on the bottom segment is $O(r'(B+e)+AW)$. In the desired layer of the minimum, that segment contains a subsequence with phase spacing step $gZ/N=z+O(1/N)$ and largest gap $O(1/r')$, using $r'=o(k)$ and bounded partial quotients. From one such index a further $O(N/r')$ positive steps reach the minimum. Using oddness globally and $A=O(\max|p^0|+e)$ gives
$$
                       A=O(\sqrt e),\qquad M_1=O(Ne).
$$

For the correction use a convergent denominator $b'$ of $z$ comparable to $k$, put $b''=g b'$ and let $G(I)=\max_{|j|\le b''} d_0(I+jP)^2$. The one-dimensional enlargement argument of GridMotion (9) on each layer gives
$$
 \max G=O(e),\quad \sum|\nabla_P G|=O(AM_1),\quad
              \sum G=O(A+b''AM_1)=o(Ne).
$$
Let $\mathcal A$ denote averaging on the $P$ cycle of the argument. Take the unique zero-mean-on-each-layer primitive
$$
      \nabla_P u_0=G\circ\mathcal I-\mathcal A(G\circ\mathcal I),
      \qquad
      u(I)=\frac1{2b''}\sum_{\pm}\sum_{j=0}^{b''-1}u_0(I\pm jQ).
$$
Both primitives are odd by $G(-I-Q)=G(I)$. Every positive increment of $u$ is at least $d_0(\mathcal I I)^2-o(e)$ and is $O(e)$ in absolute value. To bound the transverse increment, use commutation with the layer averages:
$$
   \nabla_P\nabla_Q u_0=(1-\mathcal A)((\nabla_P G)\circ\mathcal I).
$$
Hence $\nabla_Q u_0$ has mean zero on every layer and total $P$ variation at most twice that of $G$. Each averaging segment defining $u$ samples exactly $b'$ points on every layer. Their phases are within $O(1/b')$ of a translated uniform grid by (5). Summation by parts gives
$$
              \|\nabla_Q u\|_\infty=O(AM_1/b')=o(e).
$$
Thus $\nabla_{P+Q}u=O(e)$ as well.

Use the velocity of GridMotion (10), the sum of the negative actual displacement, the wall normal restoration and a sufficiently large fixed multiple of $Ju+\bar J u\circ\mathcal I$. On an active diagonal the first two terms give product with the edge at least $e-Cd_0(\mathcal I I)^2-o(e)$ and the correction before multiplication gives at least $d_0(\mathcal I I)^2-o(e)$ by the bounds just proved. The estimates use $\mathcal I P=Q$. On a horizontal the product before the correction is $\gg B$ since $A^2=O(e)=o(B)$, and the correction costs $O(e)$ by $\mathcal I(P+Q)=P+Q$. This is a permitted strictly improving velocity. The sequential criterion gives constants $C,c$ as in GridMotion §1.

## 6. Regular levels on the bounded scale

On a step of Theorem 2, with $r=g(HA+\tau AK)$, CycleWindows (2) and WindowOrder (9) give
$$
             \mathcal M_g(r)=m_0+gAK(w\tau^2-\tau).
$$
Every subsequent step has a smaller or equal $w$ and strictly decreasing endpoint values. Thus $m_1<m<m_0$ selects the strictly decreasing root with $2w\tau<1$. If (4) holds then $2w<1$ since $hL=1-q\delta\le1-\delta/g$. In this case $R_g$ is continuous at $m_1$ as well.

Take arbitrary global optimizers approaching any such regular point. By (2), (8) and (9) every limit satisfies $r=R_g(m)$, $\mu=m$ and $\langle d_f^2\rangle=H_g(r)$. As in [RegularLevels (4)](RegularLevels.md), we need a smooth odd competitor $f'$ satisfying (1) of CycleWindows for some $0\le r'<r$, with
$$
      1+d_{f'}\ge\eta>0,\qquad
      1+\frac{2\theta}{r-r'}\langle d_f(d_{f'}-d_f)\rangle>0 .     \tag{11}
$$
In the open step use $f_0$ of CycleWindows Proposition 3 with $r'=gHA$. The second expression before smoothing is $1-2w\tau>0$. Convolution and a small scaling towards zero give (11). At the right mass endpoint satisfying (4), use $f'=0,r'=0$ directly, since $H_g(r)=gK-1$ and $r=ghK$.

Here are details of lifting (11) when the diagonal cycles have different finite slack totals. Put $\lambda_0=1/(r-r')$, sample $f'$ at the grid phases as $p'$ and set
$$
 \begin{aligned}
 \beta_I&=\nabla_P p'(I)+r'/N\ge0,\qquad
      y=\lambda_0(p'-p),\qquad L_0=2\theta_k d_Q\nabla_Q y,\\
 r_{a,k}&=\sum_{I\text{ in layer }a}\alpha_I,\qquad
      \bar L_a=\mathcal A(L_0\circ\mathcal I)(I),\\
 \nabla_P\dot p(I)&=\lambda_0(\beta_I-\alpha_I)
       +\frac{\lambda_0(r_{a,k}-r')+\bar L_a-L_0(\mathcal I I)}N,
                  \qquad \mathcal A\dot p=\mathcal A y .          \tag{12}
 \end{aligned}
$$
The increments sum to zero on every layer and respect mass reflection. Thus $\dot p$ is odd. By (7), $r_{a,k}\to r$, and $\dot p-y=o(1)$ uniformly. For the last claim sum the difference of the two increment formulas on an arbitrary segment. The centered $L_0$ contribution is $o(1)$ by §2, as is the contribution of $\lambda_0[b-\alpha+r_{a,k}/N]$ by (7). The means agree by choice. Similarly
$$
              \bar L_a\to 2\theta\langle d_f(d_{f'}-d_f)\rangle/(r-r').
$$

Use the velocity $B(J\dot p+\bar J\dot p\circ\mathcal I)$ plus a large fixed multiple of the wall normal restoration. On the restored positive diagonal the product with the first velocity divided by $B$ is bounded below by
$$
       [\lambda_0(r_{a,k}-r')+\bar L_a]/N-O(\alpha_I)-o(1/N).
$$
Indeed the quadratic cross term with $d_Q$ and $\nabla_Q\dot p$ cancels $-L_0(\mathcal I I)/N$ up to $o(1/N)$, and all terms involving $b$ or $\nabla_P\dot p$ in that product cost $O((\alpha_I+1/N)/N)$. On an actual active diagonal $\alpha_I$ is comparable to the total normal retreat divided by $B$, and the added restoration absorbs the negative multiple. The product is $\gg B/N$ by (11).

On an active horizontal with horizontal retreat $B\nu$ the two $P+Q$ differences of $p$ at $I,\mathcal I I$ sum to $-2+2v\nu+O(1/N)$ by the length constraint. Those of $p'$ are each at least $-1+\eta+o(1)$ by smoothness. Since $\dot p=y+o(1)$ the horizontal component of the velocity difference divided by $B$ is at least $\lambda_0\eta/v+(C-\lambda_0)\nu+o(1)$ with restoration coefficient $C$. The vertical contribution to the product with the edge is $O_C(B^2)$. Hence this product is $\gg B$. The velocity is allowed at all walls.

The score derivative costs $O(1)$ by the proof of (9) using $\sum|\nabla_P\dot p|=O(1)$ and bounded $\dot p$. The wall tangents need only the trivial $O(k)$ sum here. Moving the force evaluation to the actual sites costs $O(n^2 B^2/\ell^2)$ by the same reciprocal distance sum. Thus all score maxima approaching this regular parameter permit strict increase with bounded cost per unit parameter unless already feasible to the right. The uniformity and semialgebraic argument at the end of RegularLevels §2.1 gives a neighborhood with a common Lipschitz bound. Specifically, failure of uniform velocity estimates would produce a violating sequence on which (11)–(12) give fixed constants after extraction. Right continuity follows by short straight motions, left continuity by compactness, and the derivative bound on the finitely many analytic pieces adds over each interval. This completes Theorem 2. $\square$
