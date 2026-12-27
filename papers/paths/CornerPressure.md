# A rapid continuous loss in the square, and a restriction on all nearby jumps

This note uses contact forces to distinguish two kinds of score loss in the **actual optimizers** of the square. On six sequences, including the sequence of Paper VI, there is a spacing interval of order $k^{-6}$ across which the distance sum decreases by more than a positive constant, entirely continuously. In contrast, on the order-four window of Paper VI a positive score loss is carried asymptotically by genuine jumps.

The main estimate is that near the first endpoint any packing carrying a nonzero nonnegative self-stress is concentrated at a single radius. The separation inequalities charge the larger of two independent sample radii. Force balance with a comparison packing bounds the charge by the smaller one. The discrete estimates below locate the radius to a bounded number of index steps at the corner scale. A self-stress is necessary for jamming and can also occur without jamming.

## 1. Results

Use [OneCorner](OneCorner.md), with primitive seeds
$$
       (1,2),\ (-2,3),\ (2,3),\ (-1,3),\ (3,4),\ (-1,4)
$$
of norms $D=11,23,23,26,39,47$, respectively. Each sequence uses all sufficiently large positive powers of $2+\sqrt3$ in the sense of that note. Let $s=\sqrt3$, $L=1-z$, $A_*=1/z$, $\theta=D/(4s)$, $\kappa=\theta A_*^2/(2s)$, $c_D=Ds/128$. For unit-square spacings write
$$
 \Delta(t)=\frac N{2B}((\ell t)^2-u^2),\qquad
              \Delta(t_k(r))=-\kappa r/k .                        \tag{1}
$$
Here $u/\ell=t_k(0)$ is the quadratic root in OneCorner. We use $r$ in radius units, so this $t_k(r)$ is the $t_k(\kappa r)$ of [CornerScale](CornerScale.md). Let
$$
       P(r)=-\Phi(r/s,r),\qquad P_*=-\min\Phi,\qquad
       W(r)=\max_{\mathbb E\max(R,R')\le r}\mathbb E P(R)
$$
with nonnegative $R$ and an independent copy $R'$. The reference grid is $X$.

**Theorem 1.** For every sufficiently large term, on the entire closed interval
$$
                    [\,t_k(2.35),\,t_k(.80)\,]                    \tag{2}
$$
the actual $F_n$ is Lipschitz with constant $O(k^6)$. Both ends are interior continuity points. In particular there are no genuine jumps there, and
$$
       \int_{t_k(2.35)}^{t_k(.80)} -F_n'(t)\,dt
               > .011 c_D A_* > .0026 .                           \tag{3}
$$
The width is asymptotic to $1.55D\kappa/(48 k^6)$. Thus the order $k^6\asymp n^3$ of the required Lipschitz constant at this interval is sharp.

**Theorem 2.** On every compact subinterval of
$$
                         \{r>0: W(r)>P(r)\}
$$
the same jump exclusion and Lipschitz estimate hold. More generally, for any sequence of genuine jumps at $t_k(r_k)$ with $0<r_k=o(\sqrt k)$,
$$
              W(r_k)-P(r_k)\longrightarrow0 .                    \tag{4}
$$
In particular if $r_k\to\infty$ then $P(r_k)\to P_*$. If $b_k\to\infty$ and $b_k=o(\sqrt k)$, the radii of all genuine jumps with $0\le r\le b_k$ can be covered by $O(b_k)$ intervals of total length $o(b_k)$, with a specific prescription in §6. No upper bound on the number per interval is asserted.

For the first two seeds the low competitor matters at small $r$. The interval (2) lies where it is strictly beaten. The other four seeds have $t_k(0)=T_n$.

## 2. Diagonal pressure and bounded discrepancy

Work with any packing satisfying the one-site hypothesis of OneCorner §2, aligned at the origin. In particular the actual parameter tends to the first endpoint, the mass tends to $A_*$ and the limiting atom is at zero. Put
$$
                 e=-\Delta\ge0,\qquad D_0=Ne,\qquad
                         \mathcal E=1+Ne^2 .
$$
We have $e=o(1)$ and use (4)–(8) of OneCorner, with the same $x_i,H_i,Y_i,G,d_i,\theta'_k$, and $x_i^0,H_i^0$ at the centered reference. The estimates in (8) there follow from (5) without any smallness assumption on $Ne$. In particular
$$
  \sum |H-H^0|=O(D_0),\quad \sum|G(H)|=O(1+D_0),\quad
  \sum|x|=O(1),\quad \operatorname{Var}H=O(1),\quad
                       \sum x_i^-=O(e).                            \tag{5}
$$
Variation is the sum of absolute successive differences on a cycle. The enlarged coordinates can have nonzero normal retreats on the nominal walls.

Suppose there is an equilibrium as in OneCorner (9). Allow applied forces of size at most $\varepsilon/N$ per site, $0\le\varepsilon\le1$, and normalize the sum of contact loads to $N$. For zero applied force this means a nonzero nonnegative self-stress. Denote by $\alpha_i$ the nonnegative loads distributed among positive reflected diagonals as there. We have
$$
 \sum_{\rm horizontal}\lambda_E=O(1),\qquad
       \alpha_i=O(1),\qquad \sum_i\alpha_i=N+O(1).
$$
We claim that for every cyclic interval $J$,
$$
              \left|\sum_{i\in J}(\alpha_{Ti}-1)\right|
                           \le C(1+\varepsilon |J|).              \tag{6}
$$
For this claim test with $J_0p_i+\bar J_0p_{Ti}$ for arbitrary odd arrays $p$, denoting the two vectors of OneCorner §2 by $J_0,\bar J_0$ in this proof. As in (9) of that note let $\dot x_i=p_{i+1}-p_i$. All active wall terms vanish. The coefficient from the diagonal work is
$$
       a_i+\sum_{m=i-T+1}^i b_m,\qquad
       a_i=\alpha_i D_i\cdot J_0,\quad
       b_m=\alpha_{Tm}D_{Tm}\cdot\bar J_0 ,
$$
where $D_i$ are actual diagonal vectors in reflected coordinates. Thus $a_i=\alpha_i+O(1/N)$ and $\sum |b_m|=O(1)$. The horizontal work adds $\sum_{m=i-Z+1}^i c_m$ for some coefficients with $\sum|c_m|=O(1)$. In fact the two terms from a horizontal are differences of $p$ on starts $m,Tm$ of length $Z$ since $TZ=Z\bmod N$. This holds also on nominal walls for these tangent velocities. The applied work adds coefficients $d_i'$ of supremum $O(\varepsilon)$, since $p$ is reconstructed by partial sums from $p_0=0$. Symmetrize all coefficients under $i\mapsto-1-i$. The diagonal ones already have that symmetry, and the reflected horizontal term has the same form with $c_m$ reflected about $-Z/2$. Since $\dot x$ ranges over all symmetric arrays of sum zero, the total coefficient is constant.

For each fixed start $m$, the count of $Ti\bmod N$ in $[m,m+T)$ for $i\in J$ differs from $|J|T/N$ by at most one. Indeed the indicator minus its mean is
$$
  \{(Ti-m-T)/N\}-\{(Ti-m)/N\}.
$$
The sum telescopes. Increasing the length to $Z=T+1$ costs at most one further unit of discrepancy since $T$ is invertible. Thus both convolutions have bounded discrepancy, proving (6) after centering. The same argument applies to a grid window of length $T$ convolved with any weights of bounded absolute sum. On a subinterval the bounded part of (6) may be summed against a weight of bounded variation at cost $O(\|\cdot\|_\infty+\operatorname{Var})$. The part from $d_i'$ costs at most $O(\varepsilon)$ times the absolute weight sum, by the decomposition just proved.

### Comparison with the centered reference

The pressure gives an upper bound for $D_0$:
$$
       D_0\le\theta'_k\sum_i(H_i-H_i^0)^2+
                              O(1+\varepsilon D_0).              \tag{7}
$$
Indeed use the velocity from the actual positions to the centered reference $X^0$. Active wall contributions vanish. Its sum of site norms is $O(B(1+D_0))$ by (8) of OneCorner and the bound $O(B)$ for total normal retreat in CycleGrids (6). For any loaded edge the target length is at least $u$. The work identity gives
$$
          2Be\le \sum_E\lambda_E |D_E-D_E^0|^2
                       +O(\varepsilon B(1+D_0)/N).
$$
The $D_E$ are actual edge vectors. The horizontal contribution is $O(B^2)$ by the load bound. For the diagonals, replacing actual by restored vectors costs $O(B^2)$ in the sum since each change of a vector is $O(B)$, total normal retreat is $O(B)$ and individual loads are bounded. Thus in the weighted sum one may use the differences
$$
        B\,[J_0(x_i-x_i^0)+\bar J_0(H_{Ti}-H^0_{Ti})] .
$$
All terms containing $x_i-x_i^0$ in the square have sum $O(B^2)$ by (5). Multiply by $N/(2B)$, and use (6) on the bounded-variation weight $(H-H^0)^2$ to remove the remaining $\alpha_{Ti}$. This proves (7).

## 3. A lower bound with bounded error

The separation inequalities, without any equilibrium assumption, imply a converse to (7) with an additional nonnegative term. Set $l=N-T$. On indices other than $0,l$ put
$$
     u_i=H_i\quad(0<i<l),\qquad
     u_i=A-H_i\quad(l<i<N).
$$
Call these ranges low and high. Take the cutoff $R=\lceil C_0(1+D_0)\rceil$ for a sufficiently large fixed $C_0$. Inner indices are the indices at distance $1$ through $R$ from either $0$ or $l$, outer indices are all remaining ones except $0,l$. Since $R=o(N)$ the two neighborhoods are disjoint for large grids. Define
$$
           U_i=\sum_{j=i}^{N/2-1} x_j^+,\qquad 1\le i\le R .
$$
At each $i$ in that range,
$$
        0\le U_i\le A/2+O(e),\qquad
                  u_{\pm i}=u_{l\mp i}=U_i+O(e).                 \tag{8}
$$
In fact the window starting at $i$ contains the right tail of the cluster and that starting at $-i$ omits the left tail. The reflection of the mass is about $-1/2$. The other endpoints are a fixed positive phase distance from zero, so the total error bound follows from OneCorner (5). Also $H_{-T-i}=H_i$. The same estimates hold to any sufficiently small fixed multiple of $N$ in place of $R$.

We claim
$$
 D_0\ \ge\ 4\theta'_k\sum_{i=1}^R U_i(A-U_i)
           +2\theta'_k\sum_{\rm outer} u_i^2 - O(\mathcal E).       \tag{9}
$$
To prove it take $w_i=A_*/L$ on the outer low interval and zero elsewhere. Set
$$
                     C_i=\frac1N\sum_{m=i-T+1}^i w_m .
$$
There is an exact identity $N\sum C_i x_i=\sum w_i H_i$. Also $C_i\ge0$, the mean of $C$ is $1+O(R/N)$, and its samples on the $T$ rotation have bounded discrepancy by the proof of (6). Multiply (4) of OneCorner by $C_i$ and sum. The factor $d_i=1+O(1/N)$ costs only $O(1)$ by the absolute mass bound. Remove the $C_{Ti}$ from the penalty sum by (5), bounded discrepancy and summation by parts. The mean factor errors are $O((1+D_0)R/N)=O(\mathcal E)$. We obtain
$$
           D_0\ge\theta'_k\sum_i G(H_i)-\sum_i w_i H_i
                                      -O(\mathcal E).             \tag{10}
$$

The two band identities needed to expand (10) are
$$
 \begin{aligned}
 \sum_{\rm outer,\ high} u_i
         &=\sum_{\rm outer,\ low} H_i+O(\mathcal E),\\
 \sum_{\rm outer,\ high} u_i^2
         &=\sum_{\rm outer,\ low} H_i^2+O(\mathcal E).
 \end{aligned}
$$
For the first use $\sum (H_i-H_i^0)=0$ and cancel the inner terms by (8) at cost $O(Re)$ plus the two cut values. For the second use (8) up to a small fixed multiple of $N$, costing $O(e(1+D_0)+Ne^2)$ by (5). On the rest $u_i=O(e)$ by the exterior mass bound. Moreover all outer $|u_i|$ are bounded by $C/C_0+O(e)$ by the first moment in OneCorner (5). Thus (9) follows from (10) and (8) once we show
$$
           \sum_i a_i H_i\ge-O(\mathcal E),\qquad
   a_i=\mathbf1_{\rm outer,\ low}
           \big(2\theta'_k A-A_*/L-6\theta'_k H_i\big).             \tag{11}
$$
Indeed the quadratic part in the outer penalty is $-\theta'_k\sum_{\rm outer} u_i^2$. Moving the desired extra $2\theta'_k\sum_{\rm outer} u_i^2$ to the same side gives the factor six.

### Obtaining (11) from actual horizontal edges

Write $a_*=2\theta A_*-A_*/L>0$. By choosing $C_0$ large, $a_i$ lies between $.9a_*$ and $1.1a_*$ on its support, with mean tending to $La_*$ by (5). It has bounded variation. Choose a fixed continuous piecewise linear function $0\le b\le1$, supported on a compact subinterval of $(0,L)$ and of integral $>.85L$. Use its grid values $b_i$, and put $\nu=\sum a_i/\sum b_i$. For large grids
$$
          K_i=a_i b_{Ti}+b_i a_{Ti}-\nu b_i b_{Ti}\ge0 .
$$
Indeed on the support of $b$ we have $a_i\ge .9a_*$ and $\nu<1.5a_*$. The weights satisfy $K_{Ti}=K_i$ and are supported on pairs of outer low indices.

Test the second line of (4) in OneCorner with $K_i$. The total error of the quadratic terms is $O(1)$ by boundedness. At omitted indices each $Y_i\ge-O(e)$ by (5) and the window formula, so the omission costs $O(ke)=O(\mathcal E)$. Replacing $Y$ by $H$ costs $O(1)$ in total by $\sum|x_i|=O(1)$. Thus $\sum K_i H_i\ge-O(\mathcal E)$.

For clarity, the two sampling estimates of [MovingPeak (6)](MovingPeak.md) hold here for $T/N$ since $z$ is quadratic irrational and $T/N=z+O(N^{-2})$. Bounded-variation step functions sampled on this rotation have discrepancy $O(\operatorname{Var}\log(2N))$ on segments of length at most $N$. For a fixed continuous piecewise linear function the discrepancy is bounded, by the absolutely summable small-divisor estimate there. Both statements may be centered at the grid mean, since $T$ permutes the grid. In the first estimate extend a varying array by cellwise constant values. Writing bars for grid means gives
$$
 \begin{aligned}
 \sum a_i H_i b_{Ti}&=\bar b\sum a_i H_i+O(1),\\
 \sum b_i H_i a_{Ti}&=\bar a\sum b_i H_i+O(e\log(2N)),\\
 \sum b_i H_i b_{Ti}&=\bar b\sum b_i H_i+O(1).
 \end{aligned}
$$
Indeed $aH$ has bounded variation, and $bH$ has supremum and variation $O(e)$ since both window endpoints on its support stay away from the cluster. The last two main terms cancel with the factor $\nu$. Since $e\log(2N)=O(\mathcal E)$ and $\bar b$ is bounded below, this proves (11), and hence (9). $\square$

## 4. Concentration under pressure

Let $\mathcal E'=1+Ne^2+\varepsilon D_0$. Equations (7), (8) and (9) yield
$$
       \sum_{i=1}^R U_i(A-2U_i)+\sum_{\rm outer}u_i^2
                           \le C\mathcal E' .                     \tag{12}
$$
Here one can divide the second sum by four first. The negative part of the first sum is at most $O(Re)=O(\mathcal E)$, so changing that factor only changes the constant. For some integer $q$, $0\le q\le R$,
$$
 \begin{gathered}
   \sum_{i=1}^R |U_i-(A/2)\mathbf1_{\{i\le q\}}|
       +\sum_{\rm outer}u_i^2\le C\mathcal E',\\
              |D_0-\theta'_k A^2 q|\le C\mathcal E' .             \tag{13}
 \end{gathered}
$$
In fact $U_i$ is nonincreasing. Use the last index with $U_i\ge A/4$, or zero if none. The distance of $U_i$ to the closer endpoint of $[0,A/2]$ is bounded by $C(U_i(A-2U_i))_++O(e)$. Substitute the resulting step in (7) and (9) to obtain the second line. The factor is $4\theta'_k(A/2)^2$ on each of the $q$ retained indices.

A useful interpretation of the first sum in (13) uses the positive mass on the right half, with indices capped at $R$. Its total is $A/2+O(e)$ and its tails are $U_i$. Therefore
$$
             \sum_{j=0}^{N/2-1} x_j^+|\min(j,R)-q|
                                 \le C\mathcal E' .                \tag{14}
$$
This follows by summing the tails on either side of $q$, with an error $O(Re)$ for the total. There is a reflected copy on the left. In particular with no applied force and $D_0=O(k)$ the first moment of the **main cluster** within $R$ steps is bounded by a constant. The estimate caps the distance of the remaining mass, since very small distributed slacks far from the cluster need not have bounded full moment.

If $D_0\to\infty$, $\varepsilon=o(1)$, the chosen cutoff constant can be taken so large that $q<R/2$ by (13). Then the positive mass beyond $R$ is $O(\mathcal E'/R)$ by (14). For $D_0$ bounded we can use OneCorner (5) directly. Thus along any such sequence, if either
$$
 \begin{aligned}
  &r_k=O(1),\qquad \varepsilon=o(1), \qquad\text{or}\\
  &r_k=o(\sqrt k),\qquad\varepsilon=0,
 \end{aligned}
$$
where $e=\kappa r_k/k$, we have
$$
          S-S(X)=c_D A_* P(r_k)+o(1).                            \tag{15}
$$
Indeed $\mathcal E'=o(k)$ under both sets of assumptions. Also
$$
 \frac{D_0}{k\theta'_k A^2}
     = \frac{N}{2sk^2}\frac{\theta A_*^2}{\theta'_k A^2}r_k
     = r_k+O(r_k/N).
$$
The position at index $q$ is $(q/M,q/k)$ modulo the period-two torus, within $o(1)$ of $(r_k/s,r_k)$ by (13). Equation (14) places all but vanishing mass in $o(k)$ steps of that index and its reflection. Use uniform continuity of $\Phi$, simultaneous sign symmetry, (5) and the score formula (8) of CornerScale. The reflected position differs from exact negation by one step. In the bounded $D_0$ case $r_k\to0$, and the same conclusion follows from (5) of OneCorner.

## 5. From concentration to actual jump exclusion

On compact nonnegative intervals of $r$, the gain divided by $c_D A_*$ tends uniformly to $W(r)$ for the last four rows by OneCorner (11). For the first two it tends to
$$
                \max\{W(r),P_*r_-/A_*\}
$$
by CornerScale (2), where $r_-$ is the mass on the lower branch in that note. For $r_k\to\infty$, $r_k=o(\sqrt k)$, the same normalized gain tends to $P_*$. This follows by monotonicity from every fixed radius for the lower bound, and by the limiting one-site mass bound for the upper bound since $\Delta\to0$.

Consider global optimizers at possible genuine jumps. Their spacing must equal the prescribed spacing, as any strict optimizer precludes a right drop. At the first two seeds any sequence with limiting mass at most $r_-$ has a strictly increasing velocity of bounded score cost in $\Delta$, by the proof of [CornerExclusions §2](CornerExclusions.md). In that argument just the lower score bound from the low competitor and the low mass hypothesis are needed. For the other four the only possible mass is $A_*$. Thus any jump sequence as in (4) has, after extraction and symmetry, the one-site high limit. A positive increase of every active length by an allowed velocity would preclude the jump by a short ray. By the linear alternative there is a nonzero nonnegative self-stress. Pure wall reactions without contact forces cannot balance, so normalization as in §2 is possible. Use (15) and the limiting gain bounds to get (4).

For the Lipschitz assertion we prove quantitative opening on any compact interval as in Theorem 2, enlarged slightly within the indicated open set. Use the actual comparison at an optimizer with the prescribed spacing attained. There must exist an allowed velocity $V$ in enlarged units with
$$
             D_E\cdot V_E\ge B/N\quad\text{on all contacts},
               \qquad D\mathscr S[V]\ge-C k                       \tag{16}
$$
for a common $C$, where $\mathscr S$ is the score after rescaling to the unit square. Otherwise take a failing sequence with $C\to\infty$, $k\to\infty$ and limiting $r$ in this compact set. The low case has the opening already. In the high case the linear alternative as in OneCorner (10) gives an equilibrium of total contact load $N$ with applied force $p\nabla\mathscr S$, $0\le p<B/(Ck)$. The force per site is $o(1/N)$ since $n/\ell=O(k)$ and $B=O(1/N)$. Thus (15) applies and contradicts the strict inequality $W(r)>P(r)$. This proves (16). Short motions give a uniform $O(k)$ bound on the negative derivative in $\Delta$ wherever it exists, as well as right continuity. Slack optimizers remain feasible on the right. Adding on the finitely many semialgebraic pieces and using left continuity gives the Lipschitz assertion in unit-square spacing since $d\Delta/dt\asymp k^5$.

## 6. Long intervals of radius and the meaning of (4)

Here is one precise covering interpretation. Given $b_k$ as in Theorem 2, choose $a_k=\sqrt{b_k}$. In $[a_k,b_k]$ set $\eta_k$ equal to $1/k$ plus the maximum of $P_*-P(r)$ over the jump radii there, taking the maximum to be zero if empty. Equation (4) gives $\eta_k\to0$. Alternatively one may use the uniform absolute score errors from (15) and the gain comparisons of §5 on this range, with $P_*-W(a_k)$ added. Use as covering sets $[0,a_k]$ and
$$
         \{r\in[a_k,b_k]: P(r)\ge P_*-\eta_k\}
$$
on each interval between consecutive crossings of the walls in the lift $(r/s,r)$. This uses $O(b_k)$ intervals since $P$ is strictly concave on each segment. Its second derivative is at most $-c<0$ with one common constant by CornerScale §7. Hence distances between two points of any one such superlevel interval are at most $\sqrt{8\eta_k/c}$ by testing their midpoint. The total length is $O(a_k+b_k\sqrt{\eta_k})=o(b_k)$. This specifies the geometry of the restriction. Merely knowing a finite set of jumps for fixed $k$ would give a cover of arbitrary small length without any restriction on the positions or the number of pieces.

The result also gives a test on any fixed open gap of the running maximum. If an earlier radius $a$ has $P(a)>P(r)$ throughout a compact interval to its right then that entire interval is eventually free of genuine jumps in the coordinate (1). Testing mixed laws in $W$ can enlarge the excluded portion.

## 7. A fixed amount of continuous loss

The following bounds are certified at the end of this section:
$$
 \begin{gathered}
       P(.68)>.301,\qquad P(2.50)>.333,\qquad
                \max_{[.80,2.35]}P<.290,\\
         \max_{[0,.55]}P<.270,\qquad
                         \max_{[0,2.35]}P<.305 .                  \tag{17}
 \end{gathered}
$$
Since $W(r)\ge P(.68)$ for $r\ge.8$, the Lipschitz conclusion holds on a neighborhood of (2). The low alternative for the first two seeds is less than $.26$ in normalized score. In fact $r_-/A_*=1/(\theta L)-1$ there by CycleCounts (4), $\theta L>.61$ and $P_*<.4$.

To bound $W(.80)$ from above let $a=\Pr(R\le.55)$, $b=\Pr(R>2.35)$. By independence and survival integration,
$$
           .55(1-a^2)+1.80(2b-b^2)\le\mathbb E\max(R,R')\le.80.
$$
Consequently the objective is bounded by
$$
         .305-.035a+.095\left(1-\sqrt{(1.55-.55a^2)/1.80}\right)
                              <.312 .
$$
The upper bound follows from (17) and $P_*<.4$. The last expression is convex in $0\le a\le1$ and both endpoint inequalities follow by squaring. For $W(2.35)$ put probability $\sqrt{.15/1.82}$ at $.68$ and the remaining probability at $2.50$. The cost is $2.35$, giving
$$
             W(2.35)>.333-.032\sqrt{.15/1.82}>.323 .
$$
Thus the normalized limiting difference is strictly greater than $.011$. This yields (3) for large terms by the value limits and absolute continuity, using $c_D A_*=Ds/(128z)>.24$ on all six seeds. The width follows directly from (1). This finishes both theorems. $\square$

### Integer bounds for (17)

Use [corner_constant.py](../../scripts/peak_paths/corner_constant.py) as justified in [CornerExclusions §3](CornerExclusions.md) with its stricter corner-only test $.65690<\Phi(0,0)<.65721$. The second replay [corner_arc.py](../../scripts/peak_paths/corner_arc.py) integrates the directional equation from CornerScale §7 using integers, with unit $1/S$ for $S=10^{14}$. Write $N_0=10000$, $H_0=128$. On the lift away from a wall,
$$
  P'(r)=-4(\mathcal U_1(x,y)+\mathcal U_1(y,x)/s)/s,\quad
          (x,y)=(r/s,r)\bmod1,
$$
$$
  \mathcal U_1(x,y)=\int_0^1
        \big(\sqrt{x^2+(v-y)^2}-\sqrt{(1-x)^2+(v-y)^2}\big)\,dv .
$$
Here $|P'|<2.5$ by the exact expression for $D_0$ in CornerScale §7 and $|P''|<8$ between crossings by the Hessian estimates there. Use midpoint sums with $H_0$ subintervals for each inner integral. For each convex square root separately the midpoint underestimate is at most $1/(4H_0^2)$. Indeed on a cell of width $h$ the error is bounded by $h^2/8$ times the increase of the derivative, using a supporting line at the midpoint and the two extremal slopes. The total slope increase is at most two. Since both errors are nonnegative, their difference has the same absolute bound. After the coefficients, the derivative error from the integrals is less than $1/H_0^2$.

For rounding, downward square root of $3$ has error below $1/S$. The coordinate $r/s$ for $r\le2.5$ is therefore within $3/S$ including rounding. The code checks its midpoint samples are more than $100/S$ from the seam. All other grid arguments before the square roots are exactly representable in the chosen units. Each distance is 1-Lipschitz in position and rounded down to $1/S$. Thus the two arithmetic evaluations of $\mathcal U_1$ cost less than $10/S$ each including the final division. In the derivative formula each $|\mathcal U_1|\le1$, so $1000/S$ covers the total rounding error in a sample.

For the outer integral use $N_0$ subintervals per unit. The midpoint error on a smooth cell is bounded by $2/N_0^2$ using the derivative bound on $P'$. Only the crossing at $s$ falls inside a cell. It costs at most $5/N_0$. The total error at every tested node, excluding the initial value, is at most
$$
       2.5(2/N_0+1/H_0^2+1000/S)+5/N_0<.0012 .
$$
For the upper bounds allow an additional $.0003$ to move to any point of a cell by the bound on $P'$. The tests in (17) then use exact integer comparisons. Neither replay estimates a jump by sampling the finite optimal function.

## 8. Where unstressed edges can occur on the first two sequences

There is another consequence of the contact calculation, independent of the size of the radial cutoff. Assume the high one-site limit as in §2 and zero applied force. In the first two rows $z>1/2$. Uniformly in the positive diagonal index,
$$
 \alpha_i\ \ge\ 2\theta A_*\left(
      \min(\|i/N\|_{\mathbb T},L)-L+\frac1{2\theta}\right)-o(1).
                                                                    \tag{18}
$$
Thus every positive diagonal that is **not** a contact has phase in an arc about zero of length at most $2L-1/\theta+o(1)$. These lengths tend to $.1461541\ldots$ and $.1568563\ldots$ respectively. In particular the adjacent strings of diagonals at indices $\pm T+o(N)$ have uniformly positive loads. The statement refers to the positive diagonal on the reflected grid. The axis reflection gives the assertion for the other orientation.

**Proof.** Keep the exact coefficient equation of §2 in the form
$$
       a_i+\sum_{m=i-T+1}^i b_m+\sum_{m=i-Z+1}^i c_m=\Lambda_k .
$$
The horizontal $c_m$ are nonnegative because each horizontal oriented in reflected coordinates has both products with $J_0,\bar J_0$ positive. For every loaded horizontal, its actual horizontal projection equals its restored projection. At either nominal vertical wall, a site with a positive incident load must have its true horizontal coordinate on the wall. Otherwise all its loaded contacts would have outward pressure in the same horizontal direction without any counteracting reaction, since all nominal short edges have a horizontal component bounded away from zero. Hence on a loaded horizontal $Y_m+Y_{Tm}\le O(1/N)$ by the length bound. Each term is at least $-O(e)$ by (5), so $\sum c_mY_m=o(1)$, also after symmetrization.

For diagonals the expansion of the vector in §2 of OneCorner gives
$$
          b_m=\frac{\theta'_k}N\alpha_{Tm}(2H_m-A)+b'_m,\qquad
                           \sum |b'_m|=O(B).
$$
Indeed $E_0\cdot\bar J_0=-BA|J_0|^2/2$, and the terms from $x$ and from total wall retreat satisfy this error bound by bounded loads. We also have $\sum a_i x_i=o(1)$. To verify the effect of normal retreats in this last assertion, use as test velocity the restoration of just these normals. Its work against active walls is zero. Every diagonal product is bounded below by a positive multiple of the sum of its incident retreats. Horizontal work is bounded below by $-O(B^2)$ in total, since horizontal projection can only increase and the transverse component and change are both $O(B)$. Therefore the sum of incident retreats weighted by diagonal loads is $O(B^2)$. On a loaded diagonal the excess of the **restored** squared length above the prescribed value, divided by $2B$, thus has weighted sum $O(B)$. The exact first line of OneCorner (4) with the corresponding slack, together with (5), proves $\sum a_i x_i=o(1)$.

Multiply the coefficient equation by $x_i$ and sum. The two convolutions test $H_m,Y_m$. By (6) and the binary limit for $H$ we obtain
$$
        A\Lambda_k=\theta A_*^2 z+o(1),\qquad
                              \Lambda_k=\theta+o(1).
$$
Taking grid means now gives
$$
         \theta=1+z\big(\theta(2-A_*)+\sum c_m\big)+o(1),
                 \qquad \sum c_m=A_*(2\theta L-1)+o(1).
$$
Finally (6) gives a uniform approximation on all windows:
$$
        \sum_{m=i-T+1}^i b_m=
        \theta A_*\left(z-2\int_{i/N-z}^{i/N}\mathbf1_{(0,L)}(x)\,dx\right)
           +o(1).
$$
Here the indicator is periodic. The integral equals $\min(\|i/N\|_{\mathbb T},L)$ because $L<z$ and $L+z=1$. Subtract at most the full horizontal load coefficient sum in the equation for $a_i$. This proves (18), including for packings that do not fix the nominal wall coordinates in advance. $\square$
