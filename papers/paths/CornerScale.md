# Reflection, the cost of leaving a corner, and the width of a limiting drop

This note determines a second scaling limit of the **actual optimal distance sum**, for every drop in [CycleCounts](CycleCounts.md). The population is always that of the full grid. The scale in unit-square separation is $k^{-6}$. Parity decides whether zero, one or two atoms have to split to avoid physical corners. Each forced split has a sharp cost given by the mean distance between two independent samples of its position on a line.

The proof includes a localization estimate for all common divisors. It applies to all competing configurations, including asymmetric ones. The reflections used in the proof are those of the extension of a square, not extra constraints on the original configuration.

## 1. Statement

Use [CycleGrids (1)](CycleGrids.md) on a fixed orbit, with $s=\sqrt3$, $g=\gcd(M,k)$, $D=3k^2-M^2=g^2d>0$,
$$
 n=\left\lceil (M+1)(k+1)/2\right\rceil,\quad N=2Mk/g,\quad
 \ell=Mv=kh_0,\quad B=v(2v-1),\quad
 \theta=gd/(4s),\qquad c_D=Ds/128 .
$$
Let $h$ be any order with a limiting drop in CycleCounts Theorem 1, including the exceptional entries. Let
$$
 p=\lfloor hz\rfloor,\qquad \delta=hz-p,\qquad
 A_*=g/\delta,\qquad H=gh,\qquad
 r_*=hA_*,\qquad m_*'=\theta(A_*-1)-r_*,\qquad r_-=R_g(m_*'+).
$$
Here $r_*$ is the mass on **each** circle. There are $H$ sites in total. We use $m_*'$ for the level of the drop, which is strictly below the maximum parameter. Write $\Phi$ for the periodic score primitive of [VacancyScore (6)](../square/VacancyScore.md), with $P_*=-\min\Phi>.31$ and $\Phi(0,0)>.60$ by [Endpoint §6](Endpoint.md). Put
$$
 b=\begin{cases}
  2&g\text{ even},\\
  1&g,h\text{ odd},\\
  0&g\text{ odd},\ h\text{ even},
 \end{cases}
 \quad
 P(x)=-\Phi(x/s,x),\qquad
 \kappa=\frac{\theta A_*^2}{2s}.
$$
For $\tau\ge0$ define
$$
 \mathcal W_b(\tau)=\max\left\{\sum_{i=1}^b\mathbb E P(R_i):
   \quad R_i\ge0,\quad
   \kappa\sum_{i=1}^b\mathbb E\max(R_i,R_i')\le\tau\right\} .         \tag{1}
$$
The prime is an independent copy. The empty sum is zero. Only the individual laws matter.

The precise enlarged reference spacing $u$ is specified in §3. It satisfies $N(u-1)/B\to m_*'$. Define $t_k(\tau)>0$ by
$$
 \frac{N}{2B}\left[(\ell t_k(\tau))^2-u^2\right]=-\frac{\tau}{k}.
$$
Thus $t_k(0)-t_k(\tau)\sim gD\tau/(48k^6)$ at fixed $\tau>0$.

**Theorem 1.** Uniformly on every compact interval of $\tau\ge0$,
$$
 F_n(t_k(\tau))-S(X)\ \longrightarrow\
 c_D\max\left\{gP_* r_-,\
      A_*\big((H-b)P_*+\mathcal W_b(\tau)\big)\right\}.            \tag{2}
$$
Here $X$ is the complete reference grid and scores are in the unit square. On $0<\tau<\infty$ the same locally uniform limit holds for the strict right trace. For every fixed $\tau<0$ the limit of either gain is $c_D gP_*r_-$.

The function in (2) is continuous on $[0,\infty)$, with $\mathcal W_b(0)=-b\Phi(0,0)$ and $\lim_{\tau\to\infty}\mathcal W_b(\tau)=bP_*$. Hence the part of the limiting score loss visible on the positive side of the $\tau$ scale is exactly
$$
 c_D\min\{gP_*(r_*-r_-),\, bA_*(P_*+\Phi(0,0))\}.                \tag{3}
$$
In particular any individual genuine jump at positive $\tau$ in a bounded interval is $o(1)$, even for $\tau\downarrow0$. The formula does **not** decide how much of (3) is carried by many small jumps. At $\tau=0$ one must distinguish the value and its right trace. For instance at the two-atom jumps $b=0$ and [TwoAtoms](TwoAtoms.md) determines the trace by an additional argument. Paper VI resolves a different case on still smaller scales.

## 2. The sites at equality

On $\mathcal G=\mathbb Z/g\mathbb Z\times\mathbb T$ let $T_\infty=(1,z/g)$ and use Haar probability. At the mass $r_*$ every function $f$ attaining $m_*'$ in [CycleWindows (1)](CycleWindows.md) has
$$
 V=1+f(\cdot+T_\infty)-f\in\{0,A_*\},\qquad
 \partial_t f+r_*\,dt=A_*\sum_{i=1}^h\delta_{X_{a,i}}
                   \quad\text{on layer }a .                       \tag{4}
$$
Indeed both inequalities of CycleWindows (5) are equalities. The full-turn windows on each layer take only the values zero and $1/\delta$, with at most one positive summand in the full turn at almost every start. The endpoint argument of [AllLevels Theorem 1](AllLevels.md) gives $h$ equal atoms on each layer. It needs no oddness on that layer. For $h=1$ there is just one atom. For $h\ge2$ the gaps on that layer have formula (4) of AllLevels with $L=c-qz$ from [WindowOrder (1)](WindowOrder.md). In particular the sites on a layer are distinct and each has a low interval immediately to its right in the full-turn window. Set $L=1-z$ for $h=1$.

Write $\mathcal X$ for the $H$ sites. They have a successor permutation $\pi$ with
$$
       \pi X=X+T_\infty-(0,s_X),\qquad
                  s_X\ge0,\qquad \sum_{X\in\mathcal X}s_X=\delta .
                                                                    \tag{5}
$$
Specifically the high intervals of $V$ are $(X-(0,s_X),X)$, using the positive circle coordinate. To see this, its upward jumps are at the sites translated by $-T_\infty$, its downward jumps at sites, with cancellation on coincidence. Just after any site it is zero by the full-turn condition, so a coincidence is a zero-length high interval. No whole layer can be high since $A_*>g$. This gives a bijection and the total length follows from $\langle V\rangle=1$.

The permutation is a single cycle. A shorter cycle of $ag$ steps would give $\{az\}\le\delta$ for $1\le a<h$, contrary to the strict lower record property. Put $j=\lfloor az\rfloor$. Write $(a,j)=u(h,p)+v(q,c)$ with integers $u,v$, $hc-qp=1$. If $v\ge0$ then $u\le0$ by $a<h$, giving $az-j\le0$. If $v<0$ then $u\ge1$, giving $az-j=u\delta-vL>\delta$.

In $g$ steps the successor takes a site to the one $p$ positions ahead in its own layer, using cyclic lifts. Indeed the displacement is $z-S_X$ with $S_X=\sum_{j=0}^{g-1}s_{\pi^j X}\le\delta$. The full-turn high interval immediately before $X$ has length $z-(X_{a,i+p}-X_{a,i})$, with cyclic lifts. Equivalently the successor preserves cyclic order between layers by the interlacing of starts and ends, and in $g$ steps the sum of these lifted displacements on the layer is $hz-\delta=p$. Thus $S_X=z-(X_{a,i+p}-X_{a,i})$. It follows that every low interval between successive high intervals of $V$, including zero-length high intervals in the list, has length at least $L$. In fact the gap ending at a site $Y$ is at least $L+S_Y$ by AllLevels (4) and $qp\equiv-1\bmod h$, and $s_Y\le S_Y$. The assertion for $h=1$ follows from $s_Y\le z$.

For the drops under consideration $2\theta L>1$ except for $g=2,d=3,h=1$. In that case each of the two sites is fixed by negation, hence has phase zero or $1/2$. The phases agree since a displacement $z/2-s_X$ is in $[-z/2,z/2]$. Both high lengths are $z/2$, and we use
$$
         L'=1-z/2 \quad\text{in this exception},\qquad L'=L
                        \quad\text{otherwise}.
$$
We always have low lengths at least $L'$ and $2\theta L'>1$ by the tests of CycleCounts.

Finally $V(-x-T_\infty)=V(x)$ shows that negation reverses the successor cycle. On numbering its vertices by $i\bmod H$ it acts by $i\mapsto j-i$ for some $j$. With starting layer $a_0$, $2a_0+j=0\bmod g$. If $g$ is even then $j$ is even, so there are two fixed sites. If $H$ is odd there is one. For odd $g$ and even $h$ there may be zero or two. In particular at least $b$ are forced. The minimum is attainable with strictly positive margins. Take
$$
 X_i=(a_0+i,\ (i-j/2)p/H),\qquad
             s_{X_i}=\delta/H .
$$
Choose $j=1$ when $b=0$ and zero otherwise, with $2a_0+j=0\bmod g$. Each layer has spacing $1/h$ by coprimality. The formula allows small symmetric perturbations of the nonfixed sites. The required primitives with derivative as in (4) exist by matching the layer constants as in §3.

## 3. Exact finite comparison

Use the index group and involution $\mathcal I$ of [CycleGrids §2](CycleGrids.md). Write $P_d=(0,1)$ for the positive diagonal step to avoid confusion with the function in (1), $Q=(1,T)$ for the other diagonal, and $P_d+Q=(1,Z)$ for a horizontal step. Thus $T=Z-1$, $T/N=z/g+O(N^{-2})$, and $\mathcal I$ interchanges $P_d,Q$. Use
$$
 \begin{aligned}
   J&=(1/(2v),\xi),\quad \bar J=(1/(2v),-\xi),\\
   e_T&=hT/N-p/g,\qquad e_Z=hZ/N-p/g,\\
   u&=2v-(B/v)A e_Z,\qquad
   E_0=(v,h_0)-B A[(h/N)J+e_T\bar J],\\
   |E_0|^2&=u^2=|E_0+BA\bar J|^2 .
 \end{aligned}                                                     \tag{6}
$$
These specify $A=A_*+O(N^{-1})$, $\xi=1/s+O(N^{-1})$. Subtract the squared equations and divide by $2BA$ to get the limiting equation $1/2-\alpha\xi=0$, $\alpha=s/2$. In the first equation divided after subtraction by $2B$ the remaining limiting equation at this $\xi$ is $A\delta/g=1$, with nonzero derivative in $A$. This gives the claim by the implicit function theorem. Averaging the two equal squares with proportion $e_T$ on the second gives
$$
 \frac{N(u^2-1)}{2B}
   =-hA(v,h_0)\cdot J+\frac{NB}{2}A^2
       \big[(h/N)^2|J|^2+e_T(1-e_T)|\bar J|^2\big]
                \ \longrightarrow\ m_*' .
$$

By CycleGrids §§3–4, arbitrary competitors with parameters bounded below admit complete matching after symmetry, displacement $O(B)$, and the global score bound and limit reduction there. Project wall normals back to their reference values and write the reflected displacement as $B[J f_I+\bar J f_{\mathcal I I}]$. This is a bounded odd array $f_I$. Compared with the normalized projection used in CycleGrids it changes by $O(B)$ by (6). Put
$$
 \begin{split}
 x_I&= f_{I+P_d}-f_I+hA/N,\qquad \sum_{I\text{ on layer }a} x_I=hA,\\
 H_I&= f_{I+Q}-f_I+A e_T,\qquad
 Y_I= f_{I+Q+P_d}-f_I+A e_Z=H_I+x_{I+Q},\\
 G(w)&=w(A-w),\qquad \theta'_k=NB|\bar J|^2/2\to\theta .
 \end{split}
$$
In particular $x_{-I-P_d}=x_I$, $H_{-I-Q}=H_I$. If the squared separation is at least $u^2+2B\Delta/N$ in enlarged units then
$$
 \begin{split}
 N d_I x_I&\ge\Delta+\theta'_k G(H_{\mathcal I I}),\qquad
 d_I=(E_0+B\bar J H_{\mathcal I I})\cdot J+B|J|^2x_I/2=1+O(N^{-1}),\\
 Y_I+Y_{\mathcal I I}&\ge -C N^{-1}(Y_I^2+Y_{\mathcal I I}^2)
                                   -C\Delta^-/N
                         \quad\text{on ordinary starts} .
 \end{split}                                                       \tag{7}
$$
Here and below $v^-=\max(0,-v)$. For the first line the restored diagonal is $E_0+B(J x_I+\bar J H_{\mathcal I I})$ and restoration increases its length. For the second line use horizontal edges within an open reflected square. Their components up to reflection are $u+B(Y_I+Y_{\mathcal I I})/(2v)$ and $B\xi(Y_I-Y_{\mathcal I I})$. The omitted starts number $O(k)$ with boundedly many in any string of a fixed number of $P_d$ steps for sufficiently large grids. On a configuration constructed with zero wall normals the first line of (7) suffices for all diagonal lengths, by reflection. If $Y_I\ge0$ everywhere then horizontal lengths are at least $u$ as well.

We will use these bounds and limits from CycleGrids:
$$
 \begin{gathered}
  \sum_I |x_I|=O(1),\qquad
  \sum_I|H_{I+P_d}-H_I|=O(1),\qquad
  \sum_{I\text{ on }a}x_I\delta_{b_I/N}
                \ \rightharpoonup\ \partial_t f(a,\cdot)+hA_*\,dt,\\
 S(Y)-S(X)=-c_D\sum_I\Phi(\operatorname{pos}(I))x_I+o(1).
                                                                    \tag{8}
 \end{gathered}
$$
Here $I=(a,b_I)$ and $\operatorname{pos}(I)$ is the position on the reflected physical torus of side two in unit-square coordinates. In the weak limit $f$ denotes the limiting primitive. For the variation bounds use the first line of (7) with bounded $\Delta$ and $H_{I+P_d}-H_I=x_{I+Q}-x_I$. For the score, replacing the normalized projection in the summation by parts of CycleGrids (9) costs $o(1)$ since the function changes by $O(B)$, $NB=O(1)$ and $\Phi$ is uniformly continuous on the torus. The constant mass increments have zero limiting contribution because $\int\Phi=0$. This also proves the score formula on the constructed arrays below.

### Reference arrays with atoms

Here is the finite construction rule. Give one mass $A$ to each center $C_i=(a_i,b_i)$ near a site $X_i$, in successor order. Choose the lifts of $b_{i+1}-b_i$ near the corresponding displacements in (5) so their sum is $pN$. Define $d_i=T-(b_{i+1}-b_i)$. Then $\sum d_i=gN e_T$. Take $H$ on layer $a_i$ equal to $A$ on the integer interval
$$
                       b_i-d_i<j\le b_i
$$
for this site and zero outside the union of these intervals. For negative $d_i$ use minus the indicator on $b_i<j\le b_i-d_i$ and sum signed indicators. The derivative along $P_d$ is $x_{I+Q}-x_I$. Solve the equation for $x$ by a primitive on each layer. To obtain the indicated $H$ adjust the additive constants. Indeed the discrepancies are constant per layer with sum zero by the total length, so there is a unique solution with global mean zero. For mass reflection symmetry the signed interval list respects $H_{-I-Q}=H_I$, hence $f$ is odd by uniqueness. This argument works in the circle limit as well. At strictly positive limiting margins, for large $k$ all intervals have positive length, with positive complementary gaps. In this case $Y_I\ge0$ and $G(H_I)=0$. These identities for $x,H,Y$ are linear before applying $G$ and can be averaged over choices of centers.

At a fixed site $X=(a,t)$, $a=-a\bmod g$, $t=0$ or $1/2$, let $C=(a,Nt)$. It is a physical corner on the reflected torus. This follows also because $2C=0$ in the finite group. In particular $\mathcal I C=C$. Give mass $A/2$ at each of $C-P_d,C$, which respects mass reflection. This is the average of the two single placements. With strict margins the only new nonbinary $H$ values from this split are at $C$ and $C-Q$, whose images under $\mathcal I$ carry positive $x$. Thus (7) holds on the diagonals for $\Delta=0$, since the left side there grows like $N$ at these indices. Taking exactly $b$ such sites as in §2 and all other sites in reflection pairs realizes a packing at $u$. The nonfixed centers can simultaneously approach physical minimizers of $\Phi$, with prescribed limiting phases in their layers. Use the horizontal moves in multiples of $g$ of CycleGrids §4 and reflect each choice, which preserves the limiting $\Phi$ value. This proves the high term of the lower bound (2) at zero.

## 4. Localization on the coupled grid

Assume the limiting primitive has the endpoint mass $r_*$ and (4), with the site set $\mathcal X$. Assume $\Delta=o(1)$ in (7), with either sign. The limiting sites can be arbitrary. We prove
$$
 \begin{gathered}
   |\Delta|+\frac1{gN}\sum_I |G(H_I)|+\sum_I x_I^-
                         =O(\Delta^-+1/N),\\
   \sum_{I\in B_i} x_I=A+O(\Delta^-+1/N),\qquad
   \sum_i\sum_{I\in B_i}|b_I-c_i|_N |x_I|=O(1+N\Delta^-).
                                                                    \tag{9}
 \end{gathered}
$$
Here $B_i$ are nearest-site arcs in the corresponding layer and $c_i$ are medians of the positive masses on those arcs. For a fixed site the median may be replaced by $Nt$ in this bound, by reflection. Constants along extracted sequences may depend on the limit. The first line for positive $\Delta$ will exclude high-class competitors on the $\tau<0$ side.

### 4.1 Exterior estimates

Choose disjoint arcs $I_i$ of a fixed small radius $\eta$ about the sites on each layer, with symmetric tie conventions immaterial at endpoints. Take $\eta$ much smaller than every nonzero distance among the cuts $\mathcal D=\mathcal X\cup(\mathcal X-T_\infty)$ in the same layer. Use the signed reference rule in §3 with centers nearest the limiting sites, and call its primitive $f^0$ with mean zero. Then $H^0$ away from the cuts equals zero or $A$ according to the limiting labels and $f^0\to f$ off the sites. Indeed the constants in the rule converge by the layer averages, and the limit with these derivatives, $V$ and mean zero is unique. Use $\varphi_I=f_I-f^0_I$ on the grid. Fix one grid anchor converging to a point in each gap outside all the closed arcs. Let
$$
 d_0=\frac1N+|\Delta|+\frac1{gN}\sum|G(H_I)|
       +\sum_{I\notin\bigcup I_i}|x_I|
       +\sum_i\left|\sum_{I\in I_i}x_I-A\right|
       +\max_{\rm anchors}|\varphi_I|.
$$
We have $d_0=o(1)$. In fact $x_I\ge-C/N$ gives convergence of $f_I$ along every sequence tending to a continuity point of $f$, by the one-sided estimate and integral convergence. Thus $H_I$ converges to $V$ away from the cuts, so the mean penalty in absolute value tends to zero. By (7) the total negative mass is $O(d_0)$, already $o(1)$ using only the first three terms. Weak convergence in (8) proves the remaining assertions.

Outside the arcs $\varphi=O(d_0)$, by the anchors and the bound on exterior mass. Within a site arc and on the right of the reference mass, $\varphi$ equals minus the remaining right tail of $x^+$ up to $O(d_0)$. On the left it equals the left tail to that index up to the same error. We claim that on every compact set off $\mathcal X$ the supremum and variation of $\varphi$ and the absolute mass are all $O_{\rm comp}(d_0)$.

For a right tail beyond a fixed $0<u<\eta$ at $X$, choose a start at phase $X+(0,t)$ with $u/2<t<3u/4$ and $|G(H_I)|=O_u(d_0)$, using the mean bound. Here $H^0=0$ and $H_I=o(1)$ so $|H_I|=O_u(d_0)$. Its other endpoint is at $\pi X+(0,s_X+t+o(1))$. If $s_X>0$ this is off the arcs and otherwise it is on the right of that successor. Thus the right tail is $O_u(d_0)$ plus at most the successor's right tail beyond $u/3$ in the latter case. For a left tail at $\pi X$ use starts at $X-(0,s_X+t)$ in the same range of $t$, where the reference low interval ends at $X-(0,s_X)$. This gives the backward estimate with the same stopping rule. The single cycle has some $s_X>0$, so both iterations stop. The bounds on the tails give the claim by the primitive formula.

We will also need
$$
 \begin{aligned}
  H_I&\le A+C d_0,\\
  H_I^-&\le C d_0+
      C\sum_{j=0}^{J_0}(|x_{I+jP_d}|+|x_{I+Q+jP_d}|)                 \tag{10}
 \end{aligned}
$$
for a fixed $J_0$. For the upper bound, outside fixed small cut neighborhoods use the exterior estimate. At a cut at most one increasing and one decreasing transition can occur, by the gap bound. On an isolated rise the value starts at $O(d_0)$ on the left and gains at most $A+O(d_0)$ by the derivative $x_{I+Q}-x_I$. At an isolated fall use the right endpoint. At a coincidence the two exterior values are $O(d_0)$ and the same one-rise bound applies. For the second estimate fix a closed interval of positive length strictly within a low region off the cuts. At its starts $Y=O(d_0)$. From any $I$, a bounded number of $P_d$ steps suffices to find an ordinary start $J$ with $\mathcal I J$ in this interval. Indeed its conjugate steps are $Q$, making an irrational rotation in the limit after each $g$ steps. Choose enough visits to allow for the bounded number of wall exceptions on the original string. Now (7) gives $Y_J\ge-Cd_0$ by boundedness and absorption of the quadratic term. Comparing the starts gives (10).

### 4.2 Averaging even the concentrated penalties

For either part $G^\pm$, the variation of $G^\pm(H)$ along all $P_d$ cycles is bounded by (8). If $\varepsilon\to0$, $N\varepsilon\to\infty$ and $d_0=O(\varepsilon)$, the weak limits of
$$
         \frac1{gN\varepsilon}\sum_I G^\pm(H_{\mathcal I I})
                             \delta_{(a_I,b_I/N)}
$$
are constant multiples of Haar probability. Indeed for any nonconstant character of the limit group, the samples along $Q$ have bounded partial sums uniformly in $k$. The step tends to $T_\infty$, on which that character is not one. Change indices by $\mathcal I$ and sum by parts on each $P_d$ cycle, obtaining $O(1/(N\varepsilon))$. The total masses are bounded, so continuous approximation proves the assertion. No assumption on independence of nearby positions is required. We also use equidistribution of the unweighted pairs of phases $(I,\mathcal I I)$ in $\mathcal G^2$, with the phase map implicit. The same character argument with a factor of bounded variation on the first variable proves it.

Pass to limits along such a sequence. On the open gaps there is local integral convergence $\varphi/\varepsilon\to v$ by the variation bound. Away from the cuts we have local integral convergence of $(H-H^0)/\varepsilon$ and $(Y-H^0)/\varepsilon$ to
$$
                 U(x)=v(x+T_\infty)-v(x).
$$
These statements use piecewise constant interpolation. The shift error for the limit follows by continuity of translation in local integral norm with buffers. Bounded variation gives the same convergence for the extra step in $Y$. The normalized penalties $G(H)/\varepsilon$ consequently tend there to $A_*(2\mathbf1_{\rm low}-1)U$. In particular $U$ is integrable by the absolute penalty bound. On products of compact low intervals, (7) and joint equidistribution give $U(x)+U(x')\ge0$ almost everywhere. To justify the varying arrays, approximate each local limit in integral norm by a continuous function. The cost on the product sample is bounded by the two marginal errors since both projections are permutations. The quadratic error divided by $\varepsilon$ vanishes on the compact sets, and the wall fraction is $o(1)$. Thus $U\ge0$ almost everywhere on low. Moreover $\langle U\rangle=0$ by clipping $v$ at $\pm R$, subtracting the translates and using domination by $|U|$.

By (10) the negative part of $G(H)/\varepsilon$ has no concentration on the cuts. Its mean over fixed radius-$\eta'$ neighborhoods, with the denominator still $gN$, is $O(\eta'+1/(N\varepsilon))$. The positive part can concentrate. Denote the total singular mass of the weak limit of $G(H)/\varepsilon$ on the cuts, **before** applying $\mathcal I$, by $M_0\ge0$, again using Haar normalization. Thus
$$
 \lim\frac1{gN\varepsilon}\sum_I G(H_I)
          = 2 A_*\langle\mathbf1_{\rm low}U\rangle+M_0 .
$$
After further extraction let $\gamma=\lim\Delta/\varepsilon$. By the averaging just proved, the first line of (7) tested off the sites gives the following distributional inequality on each gap:
$$
 \partial_t v\ \ge\ \beta\,dt,\qquad
 \beta=\gamma+2\theta A_*\langle\mathbf1_{\rm low}U\rangle+
                                   \theta M_0.                     \tag{11}
$$
Here the $d_I$ factors can be divided out using $d_I=1+O(1/N)$ and the absolute bound on the rescaled right side. On compact subsets of gaps the derivatives of the interpolated primitives converge weakly to the derivative of the limit.

### 4.3 The low-interval test and the bound

Define
$$
 w=\frac{A_*}{L'}\mathbf1_{\bigcup_{X\in\mathcal X}(X,X+(0,L'))},
 \qquad
 C(x)=\frac1{L'}\int_0^{L'} V(x-T_\infty-(0,u))\,du .
$$
We have $w$ supported on low, $C\ge0$, $\langle C\rangle=1$, $C(X)=0$ at every site and $\partial_t C=w-w(\cdot-T_\infty)$. Indeed $X-T_\infty$ is the beginning of a high interval, with a low interval of length at least $L'$ before it. The derivative follows from (4) by differentiating the two translates of $f$.

Integrate by parts against $v_R$ obtained by clipping $v$ to $[-R,R]$. On each gap $v$ has a monotone representative after subtraction of $\beta t$ in a lift, so $v_R$ has bounded variation there and finite endpoint limits. Its derivative there is at least $\min(\beta,0)\,dt$, and it agrees with $v$ on compact inner intervals for sufficiently large $R$. The gaps are finite in number and jumps at sites are multiplied by zero. Thus
$$
 \beta\le\liminf_{R\to\infty}\langle C\,\partial_t v_R\rangle
   =\langle wU\rangle
   \le\frac{A_*}{L'}\langle\mathbf1_{\rm low}U\rangle .
$$
For the equality, integrate $w$ against the difference of clipped translates and apply dominated convergence. Combining with (11) proves
$$
   \gamma+\theta M_0+
       A_*(2\theta-1/L')\langle\mathbf1_{\rm low}U\rangle\le0 .
                                                                    \tag{12}
$$

Suppose $d_0/(\Delta^-+1/N)\to\infty$ and use $\varepsilon=d_0$. Then $\gamma\ge0$. Since $2\theta L'>1$, (12) forces $\gamma=M_0=\beta=0$, $U=0$ on low and $v$ nondecreasing on the gaps. For almost every $0<u<L'$,
$$
        v(X+(0,u))=v(\pi X+(0,s_X+u))
                          \ge v(\pi X+(0,u)).
$$
These arguments lie in the gap after the corresponding site. Around the successor cycle all inequalities are equalities. One $s_X>0$ forces constancy on overlapping intervals, so all the values coincide and equal one constant. This fills the interval of length $s_X+L'$ after $\pi X$, for each $X$. For a larger offset in that gap, use the low equality backwards, subtracting $s_X$ to pass to the gap after $X$. The low interval extends exactly to the required preimage since the next rise there maps to the next site. Each circuit subtracts $\delta>0$, so the common constant holds almost everywhere. Oddness of $v$ forces zero. Indeed the references are odd in the limit after division by $d_0$ off the sites, since reflecting the rounded centers changes them by only boundedly many steps and the primitive constants off their cuts by $O(1/N)$.

It follows that the absolute mean penalty is $o(d_0)$, since $U=0$ and neither part now concentrates. So $\sum x^-=o(d_0)$ by (7). On compact sets of gaps the derivative convergence and this negative bound imply that the absolute mass is $o(d_0)$. Consequently the primitive errors are uniformly $o(d_0)$ there, by integral convergence. This gives $o(d_0)$ also at the anchors and for every cluster total error by taking differences on the two sides. All terms in $d_0$ now give a contradiction. This proves $d_0=O(\Delta^-+1/N)$ and the first two estimates of (9).

### 4.4 First moments

On each site arc normalize the positive mass to $A$ and let $F(I)$ be its cumulative mass strictly before $I$ there. Set $F=0$ elsewhere. With the cuts chosen as above,
$$
  \operatorname{dist}\big(F(I+Q)-F(I)-H_I,A\mathbb Z\big)\le C d_0 .
$$
In fact $\varphi_I=F(I)$ modulo $A$ up to $O(d_0)$, by the anchor estimates and the total negative mass. Also $H^0$ is integral in units of $A$. By irrationality, for small enough fixed site arcs each $Q$ orbit leaves their union within $H$ steps, since $0,T_\infty,\ldots,HT_\infty$ are distinct. Sum to this first exit and use $\operatorname{dist}(u,A\mathbb Z)\le 2|G(u)|/A$. Hence
$$
                   \sum_I\operatorname{dist}(F(I),A\mathbb Z)
                         \le C N d_0 .
$$
On each arc the left side is the first absolute moment about a median, up to bounded endpoint error, by summing the two tails. Negative mass and exterior errors cost $O(Nd_0)$. The same minimum bound holds for medians on the larger nearest-site arcs. At a fixed site reflection about the index $Nt-1/2$ preserves the mass on its arc, up to a possible tie of negligible mass at arc endpoints. One may use the smaller symmetric arc for this assertion, charging the exterior as before. The center of reflection is a median of a symmetric distribution. This completes (9).

## 5. Cost at a fixed site

Use the threshold $\Delta=-\tau/k$ for fixed $\tau\ge0$ and take $\varepsilon=1/k$ in §§4.2–3. We have $d_0=O(\varepsilon)$ by (9) and its proof. Then
$$
                             \tau\ge\theta M_0 .                   \tag{13}
$$
At each fixed site $X=(a,t)$, take the conditional law of $(b_I+1/2-Nt)/k$ for the normalized positive mass in its small arc, using centered lifts. By (9) the first moments are bounded. Along a subsequence the law converges weakly to an even probability law $\lambda_X$ on the real line. Write $Z_X$ for a variable with this law. By the physical corner interpretation of $C=(a,Nt)$ and by (8), the contribution of this site to the limiting gain is exactly
$$
                           c_D A_*\,\mathbb E P(|Z_X|).
$$
Indeed along $P_d$ the two coordinates change by $1/M,1/k$ in the unit torus, and $\Phi$ is invariant under simultaneous negation and each integral translation. Nonfixed sites each contribute at most $c_D A_*P_*$.

We prove the following lower bound for the singular mass:
$$
                 M_0\ \ge\ \frac{A_*^2}{2s}
                                \sum_{X\ {\rm fixed}}\mathbb E|Z_X-Z_X'| .
                                                                    \tag{14}
$$
Here $Z_X'$ is an independent copy. To handle coincident cuts, partition the sites into maximal chains with step exactly $T_\infty$ on the limit group. Equivalently, use the successor edges having $s_X=0$. A chain cannot contain two distinct fixed sites, since twice the difference of their phases is an integer whereas $z$ is irrational.

For a chain containing a fixed site, use its exact grid center $C$ and step $Q$ to make reference points $C_1,\ldots,C_r$ at all sites of the chain. Put $C_0=C_1-Q$. For integers $|j|\le Rk$ with $R$ fixed, write $u_i(j)=F(C_i+jP_d)/A$ at its $r$ sites. Add $u_0=0$, $u_{r+1}=1$. We have
$$
             H_{C_i+jP_d}=A(u_{i+1}(j)-u_i(j))+O(1/k),
                        \qquad 0\le i\le r.                        \tag{15}
$$
Indeed the reference points differ from the rounded limiting sites by $O(1)$ steps, and (15) follows by the cumulative primitive formula, including the reference jumps. More explicitly, just before each site arc the primitive error is $O(1/k)$. Within the arc add its cumulative and subtract the reference step. At an internal cut the two reference steps give exactly the signed interval in §3, so they cancel from $H$. At the initial and final cuts there is just a rise or a fall. This proof uses the actual cumulative even if the centers of other clusters are much farther than $k$ steps from the reference points.

If the list of differences in (15) were nonnegative, they would partition the unit mass. Their sums before and after the fixed site's cumulative $u$ would be $u,1-u$, so the sum of their squares would be at most $u^2+(1-u)^2$. In general the excess in this upper bound is at most a constant times the sum of the negative parts, since the length is fixed and all entries are bounded. Thus the sum of the $G$ values in (15) is at least
$$
                   2A^2u(1-u)-C/k-C\sum_{i=0}^r H_{C_i+jP_d}^- .
$$
The last two errors sum to $O_R(1)$ over the indicated $j$ by (10) and (8). These cut lists for different fixed sites are disjoint, since any shared limit cut would give a single chain. Their normalized negative mass is negligible. Sum, multiply by $k/(gN)$ and use convergence of the cumulative at continuity points, first for bounded $R$ and then as $R\to\infty$. The absolute normalization satisfies $k^2/(gN)\to1/(2s)$. For any cumulative distribution $F_X$ the identity
$$
         \int_{\mathbb R}2F_X(t)(1-F_X(t))\,dt=\mathbb E|Z_X-Z_X'|
$$
follows by measuring the interval between the samples. This proves (14), since the lists shrink to the cuts where $M_0$ is measured. Formally apply the weak limit to closed neighborhoods of the cuts for the positive part, then shrink the neighborhoods.

With independent symmetric signs, averaging the absolute difference for fixed radii $a,b'\ge0$ gives $(|a-b'|+a+b')/2=\max(a,b')$. Thus (13)–(14) bound the radii at any $b$ fixed sites by the budget in (1). Allowing all remaining sites the maximum gain gives the high term as an upper bound.

For any sequence of configurations above the threshold, [CycleGrids §3](CycleGrids.md) gives a limiting mass $r$ with $\mathcal M_g(r)\ge m_*'$. By the two-root test of CycleCounts, either $r\le r_-$ or $r=r_*$. Indeed the profile is strictly below $m_*'$ between the two roots and every subsequent endpoint is strictly lower. For the even first step use the first-step quadratics there. In the former case the gain is bounded by $c_D gP_*r_-$, and in the latter the parameter is exactly $m_*'$ and (4) applies. This proves the upper bound in (2). For fixed $\tau<0$ the positive $\Delta=-\tau/k$ contradicts (9) in the latter case, giving just the first term. For either sign the first term is always attainable in the limit by using fixed levels decreasing to $m_*'$ from above, at continuity points in CycleGrids Theorem 1. These are strictly feasible relative to the requested spacing for sufficiently large grids.

## 6. A matching construction in the square

For $\tau>0$ take finite laws on a bounded range with strict inequality in (1). Use the evenly spaced sites of §2 with exactly $b$ fixed sites and positive margins. As in §3 place the nonfixed atoms near physical minimizers. At each fixed site give its prescribed radius an independent symmetric sign and approximate the signed law by grid locations about $Nt-1/2$, in units of $k$ steps. Use reflection pairs including for radius zero. Average the masses and reference primitives over the resulting finite choices to obtain $x^0,f^0,H^0,Y^0$. The steps representing the distributions have size $O(k)$, so the strict margins persist. Thus $0\le H^0\le A$, $Y^0\ge0$ and the primitives have the required oddness. Only the two ends of the transitions at each fixed site have nonbinary $H^0$. In particular
$$
    \lim\frac{k}{gN}\sum_I G(H_I^0)=
         M=\frac{A_*^2}{2s}\sum_i\mathbb E\max(R_i,R_i') .
$$
This is the equality calculation of (15) for singletons. Each transition is the cumulative or its complement and all deviations are in bounded multiples of $k$ steps.

The dual placement of the necessary diagonal slacks is essential. Set
$$
 B_I'=\theta'_k G(H^0_{\mathcal I I}),\qquad
 \bar B'_a=\frac1N\sum_{I\text{ on }a}B_I' .
$$
Then $k\bar B'_a\to\theta M$ on **every** layer and
$$
             \sup_{J}\left|\sum_{I\in J}(B_I'-\bar B'_a)\right|
                                  =o(N/k)                         \tag{16}
$$
where $J$ runs over consecutive segments in that layer. Indeed the positive arrays before applying $\mathcal I$ have bounded variation along $P_d$. The character proof of §4.2 gives the uniform weak limit for the rescaled measures. The limiting conditional measures have no atoms, so this convergence is uniform on intervals by subdivision into small fixed arcs.

Correct the derivative masses by
$$
   x_I=(1-\eta_k)x_I^0+\eta_k hA/N+(B_I'-\bar B'_a)/N,
            \qquad 0<\eta_k=o(1/k).
$$
Use the primitive equal to $(1-\eta_k)f^0$ plus the layerwise zero-mean primitive of the last term. The latter is $o(1/k)$ uniformly by (16). The mass correction respects $I\mapsto-I-P_d$ since $H^0_{-J-Q}=H^0_J$ and $\mathcal I P_d=Q$, so the final primitive is odd. Choose $\eta_k$ tending to zero slowly enough to dominate the supremum of this last primitive by a factor tending to infinity while retaining $\eta_k=o(1/k)$. Consequently
$$
           H=H^0+o(1/k),\qquad
           Y=(1-\eta_k)Y^0+\eta_k A e_Z+o(\eta_k)\ge0 .
$$
Here $A e_Z\to1$. For the diagonal test,
$$
        N d_I x_I\ \ge\ \theta'_k G(H_{\mathcal I I})
                              -\theta M/k+o(1/k).
$$
The two initial terms of $x$ are nonnegative and the factor error on the bounded remainder after multiplication by $N$ is $O(1/N)$. Since $\theta M<\tau$, the diagonal inequalities hold strictly. The horizontals have length at least $u>\ell t_k(\tau)$ and all other pairs have fixed slack. The total absolute mass correction tends to zero, so (8) gives the desired gain.

For completeness (1) has a maximum. A bounded budget bounds all first moments, giving tightness. The cost is lower semicontinuous under weak convergence by truncation and the objective is bounded continuous. For $\tau>0$, first shrink the radii by a common factor just below one and then truncate and approximate the laws by finite laws. This proves sufficiency of the preceding construction for the maximum, with arbitrarily small loss. The same scaling gives left continuity in $\tau$, and compactness gives right continuity also at zero. Density of $(x/s,x)$ for $x\ge0$ on the unit torus gives the limit at infinity. As a useful quantitative estimate, for $0\le\tau'\le\tau$ with $\tau>0$, replace each radius by zero with probability $\sqrt{1-\tau'/\tau}$. The cost decreases by at least the required fraction, so
$$
   0\le\mathcal W_b(\tau)-\mathcal W_b(\tau')
       \le b\,\operatorname{osc}(P)\sqrt{1-\tau'/\tau}.
$$

The construction at zero was given in §3. Uniform convergence on compact nonnegative intervals now follows by monotonicity and continuity of the limit. To see the assertion on individual jumps even on approaching zero through positive arguments, bound the jump by the variation between two nearby nonnegative arguments, one strictly smaller than the chosen argument, and use the uniform error. This finishes the proof of Theorem 1. $\square$

## 7. Reducing the corner optimization to at most three radii

The remaining optimization in (1) has a short description even far beyond the first pass through the square.

**Theorem 2.** Suppose $b>0$. At any finite budget, there is an optimizer in (1) with at most $b+1$ support points in total, counted separately on the $b$ laws. Thus at most one law needs a mixture, and then only of two radii. With $D_0=P'(0+)$ the function $\mathcal W_b$ is Lipschitz with constant $D_0/\kappa$. For
$$
                         0\le\tau\le b\kappa/2
$$
the unique optimizing laws are all point masses at $\tau/(b\kappa)$ and
$$
                  \mathcal W_b(\tau)=b P(\tau/(b\kappa)).          \tag{17}
$$

**Proof.** Among the maximizers minimize the cost, by the same compactness argument as in §6. For a law of cumulative distribution $F_R$ its cost in units of $\kappa$ is
$$
           \int_0^\infty (1-F_R(t)^2)\,dt .
$$
This is strictly concave in the law since unequal cumulative distributions differ on a set of positive length. If the supports had at least $b+2$ points, choose that many positive-mass disjoint neighborhoods on the disjoint union of the half-lines. Use the restrictions of the given measures to those neighborhoods. Some nonzero signed linear combination has zero total on each half-line and zero integral against $P$ over the union, by $b+1$ linear equations. A sufficiently small perturbation in either direction preserves positivity. Both resulting tuples have the original objective and at least one has smaller cost, a contradiction.

With $\mathcal U$ as in [VacancyScore §2](../square/VacancyScore.md), between successive wall crossings the derivatives satisfy
$$
  P'=-\frac4s(\mathcal U_1+\mathcal U_2/s),\qquad
  P''=-\frac43\left(\mathcal U_{11}+\mathcal U_{22}
                                  +4\mathcal U_{12}/s\right)
$$
at the fractional coordinates $(x/s,x)\bmod1$. This follows from the directional equation by convolution and passage to the uniform limit on compact inner segments. In particular $|P'|\le D_0$ everywhere off the walls. In fact $|\mathcal U_i|$ is maximal at a corner, by monotonicity in coordinate $i$ and, on the wall, integration of the increasing function $\sqrt{1+w^2}-|w|$ of $-|w|$ over the translated unit interval in the other variable. The extreme interval has zero at one endpoint. Thus
$$
                   D_0=\frac4s(1+1/s)\int_0^1(\sqrt{1+w^2}-w)\,dw .
$$
Scale the optimal radii at $\tau>0$ by $\tau'/\tau$ for $0\le\tau'\le\tau$. The objective decreases by at most $D_0(1-\tau'/\tau)\sum_i\mathbb E R_i\le D_0(\tau-\tau')/\kappa$, proving the Lipschitz estimate.

On each segment the second derivative is strictly negative. Indeed $1/\sqrt2\le\mathcal U_{ii}\le2$ by [WholePeak §7](WholePeak.md), and $|\mathcal U_{12}|\le 2-\sqrt2$. To see the latter bound write this derivative as the alternating sum of distances to the four corners. In a quadrant, for coordinates $u,v\le1/2$ after reflection, its magnitude is
$$
       \int_u^{1-u}\int_v^{1-v}\frac{xy}{(x^2+y^2)^{3/2}}\,dy\,dx
       \le 2-\sqrt2 .
$$
Now $\sqrt2>4(2-\sqrt2)/s$. In particular $P$ is strictly concave on $[0,1]$ and increasing through $1/2$ by the signs of $\mathcal U_i$.

Every tangent at $0\le x\le1/2$ strictly dominates $P$ at all other radii. It suffices beyond $1$ to check the lowest of those tangent lines there, the one at $1/2$. The pure coordinate estimate of WholePeak §7 gives
$$
       P(1/2)>.336-.067-4(1/2-1/(2s))^2>.09.
$$
For $w\in[1/(2s),1/2]$, applying Jensen's inequality to the two summands in the wall integral for $\mathcal U_{11}(w,1/2)$ gives
$$
  \mathcal U_{11}(w,1/2)\ \ge\
   \frac w{\sqrt{w^2+1/12}}+\frac{1-w}{\sqrt{(1-w)^2+1/12}}>1.5 .
$$
Here the mean square transverse distance is $1/12$, the first term is at least $1/\sqrt2$ and the second at least $s/2$. Thus $P'(1/2)\ge(6/s)(1/2-1/(2s))$, and $P(1/2)+P'(1/2)/2>.4>P_*$. The last bound uses VacancyScore (7). This proves the global tangent assertion. Apply it with $x=\tau/(b\kappa)$ and use $\sum_i\mathbb E R_i\le\tau/\kappa$. Equality requires every radius to equal $x$ almost surely, which also suffices. $\square$

Consequently the corner contribution on the first half pass is strictly concave and analytic away from zero. This statement concerns the limiting function. An increasing sequence of finite staircases can have exactly this kind of limit.
