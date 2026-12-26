# Many jumps inside the four-atom peak

This research note develops the construction of Paper V. The estimates are analytic, with an integer certificate for the finite extremal inequality. All asymptotics in this note are along
$$
 M+\sqrt3 k=(3+4\sqrt3)(2+\sqrt3)^{2j},\qquad n=(M+1)(k+1)/2 .
$$
The main theorem is $J(n)\gg k\asymp\sqrt n$ along this sequence. We give the dependencies explicitly. The only new finite calculation is [PathBound](PathBound.md).

## 1. Inputs and scales

Use [TwoPeaks](../square/TwoPeaks.md), [PeakSeparation](../square/PeakSeparation.md),
[PeakLocalization](../square/PeakLocalization.md) and [InfiniteJumps](../square/InfiniteJumps.md).
All separations before rescaling are in the square of side $\ell$, and all scores are in the unit square. In particular
$$
 N=2Mk,\quad Z=2L'k,\quad T=Z-1,\quad T^2\equiv1,\quad TZ\equiv Z\pmod N,
 \qquad T/N=z+O(N^{-2}).
$$
Keep the letters $u,A,B$ of the exact four-site construction and put $a=u/\ell$. In this proof $t$ denotes a phase as in [PathBound](PathBound.md), and we write $s$ for a unit-square separation. Use all the constants of that supplement and put
$$
 Q=2\theta K^2,\quad
 \Gamma(s)=\frac{N^2}{2BQ}((\ell s)^2-u^2),\qquad
 \Gamma_*=D(t_0)p^2 .
$$
Here $Q$ is a constant, and $p=2-\sqrt2$. The symbol $p(m)$ below denotes physical position. In particular the parameter $\Delta$ of PeakSeparation is $Q\Gamma/N$.

The score primitive $P$ of InfiniteJumps satisfies
$$
 \|P\|_\infty=O(k),\quad |P_{i+1}-P_i|=O(1),\quad
 P_{-1-i}=P_i=P_{i+N/2},\qquad
 P_i/\ell=\Phi(p(i))+o(1)
$$
uniformly, with $p(i)=(i/M,i/k)\bmod 2$. The continuous function $\Phi$ has period one in both variables. Its minimum is strictly below $-0.31$, and no minimizer is on a wall. Write
$$
 c_* =39\sqrt3/128,\qquad S_{\max}=-4Kc_*\min\Phi>6.4 .
$$
There is a fixed $s_0<S_{\max}$ sufficiently close to $S_{\max}$ for which the following reductions apply to **every** packing of score at least $S(X)+s_0$ and separation strictly greater than $a$. Indeed the matching theorem of Paper IV and TwoPeaks apply to arbitrary competitors. The low branch has limiting gain at most $1.4$. On the remaining branch, after a symmetry and passage to a subsequence, use the variables $x_i$ of PeakSeparation and the four centers of PeakLocalization. The score gain is bounded above to $o(1)$ by $-Kc_*$ times the sum of the four limiting $\Phi$ values. Thus all four centers stay a fixed positive physical distance from the walls if $s_0$ is sufficiently high. This argument and all subsequent subsequence estimates are uniform in the usual contradiction sense.

The four centers are consequently two horizontally adjacent sites, up to bounded diagonal steps, and their reflections. Translate by $N/2$ if necessary (a horizontal midline reflection) and choose which reflected pair to use. As in InfiniteJumps §5, one can take the **reference indices**
$$
                c,\quad c+T,\quad -1-c-T,\quad -1-c                \tag{1}
$$
in this order with $t=c/N\in[t_0,t_2]$. A bounded change in $c$ is allowed. In fact both distances to the ends of this phase interval in index units are $\gg k$ because the breakpoints multiplied by $N$, with $Z/N$ in place of $z$, are integers within a bounded horizontal index distance of a wall, since $Z/2\equiv1\pmod M$ and $k$ is even. This also shows that the other two gaps in (1) are shorter than $T$ by at least a fixed multiple of $k$. More explicitly, the gaps in (1) are $T,N-1-2c-2T,T,2c+1$. In choosing $c$ use one plus a median of the positive masses in the first cluster, normalized to mass one. The $O(1)$ freedom follows from the first moment bound.

Write $y=Tc/N\bmod1$. A useful separation fact is that for $|j|=o(k)$, the index $T(c+j)$ is at distance $\gg k$ in index units from all the sites (1) and their shifts by any bounded multiple of $T$. Indeed $T$ acts on the physical indices by $(i,l)\mapsto(i,-l)$, while reflection of a center changes both signs up to bounded steps. Proximity would put a center near a wall. This argument also covers the case when limiting phases coincide.

Put $x^*_i=A$ at (1) and zero elsewhere. Use
$$
 W_i^h(x)=\sum_{d=0}^{h-1}x_{i+d},\qquad H_i=W_i^T(x)-A,
 \quad h_i=W_i^T(x^*)-A\in\{0,A\},\quad E_i=H_i-h_i,\quad
 G(w)=w(A-w).
$$
The total mass is $4A$, $x_{-1-i}=x_i$, and PeakLocalization gives
$$
 \sum x_i^-=O(1/N),\quad
 \sum_{i\in B_j}x_i=A+O(1/N),\quad
 \sum_i d(i)|x_i|=O(1),\quad
 \sum_i|E_i|=O(1),\qquad \Gamma=O(1).                            \tag{2}
$$
Here $d$ is cyclic index distance to (1) and $B_j$ are nearest-center arcs. To change the original arcs one uses the first moment bound. Moving a mass by one changes two windows, which gives the bound for $E$. In a primitive $b$ defined by $b_{i+1}-b_i=x_i-x_i^*$ choose the additive constant so that $b_{-i}=-b_i$. Then
$$
 |b_i|\le C/(1+d(i)),\qquad \sum |b_i|=O(1).
$$
Indeed sum from the intervening midpoints, where the values are $O(1/N)$ by (2) and oddness. The same tail summation shows that away from radius $R$ of (1) the variation is $O(1/R)$. We use cyclic total variation, counting the extra cuts when restricting a function to a bounded number of intervals.

The exact inequalities of PeakSeparation give
$$
 N d_i' x_i\ge Q\Gamma/N+\theta'_k G(H_{Ti}),\quad
 d'_i=1+O(1/N),\quad \theta'_k=\theta+O(1/N),\quad A=K+O(1/N).   \tag{3}
$$
The rates follow from the smooth implicit equations in TwoPeaks §5. For $Y_i=W_i^Z(x)-A$, on ordinary horizontal starts,
$$
 Y_i+Y_{Ti}\ge-O(N^{-1})(Y_i^2+Y_{Ti}^2).                        \tag{4}
$$
All starts except a bounded number of wall rows and columns satisfy (4), by PeakSeparation (3). In particular for starts with both horizontal endpoints in the same open square or the same open reflected copy there is no exception. Also,
$$
                    S-S(X)=-\frac{nB}{4\ell}\sum_i P_i x_i+O(k^{-2}).    \tag{5}
$$
For this two-sided version of InfiniteJumps (6) note that restoring the wall normals costs only $O(B/k)$ in total displacement before rescaling. In fact on each diagonal the nonnegative linear gain from restoration is bounded by a constant times the squared length excess of the restored edge over the actual separation. This holds because both diagonal components stay bounded away from zero. This observation alone only gives $O(B)$ on all diagonals. To gain the extra factor, edges meeting a wall have starting indices away from the four centers by $\gg k$, since the centers stay away from the walls. On such indices the sum of $|x_i|$ is $O(1/k)$ by (2), and $\sum |G(H_i)|=O(1)$, so (3) and the exact squared length formula give $O(B/k)$, sufficient for (5). The score change is $O(nB/(k\ell))=O(k^{-2})$.

## 2. Sampling tools and a test identity

For later precision we record two elementary uniform bounds. For a periodic function $F$ of bounded variation and any consecutive segment of at most $N$ integers,
$$
 \left|\sum_{j\in I}(F(Tj/N)-\textstyle\int F)\right|
                   \le C\operatorname{Var}(F)\log(2N).             \tag{6}
$$
If $F$ is continuous piecewise linear, the right hand side can be replaced by $C(\operatorname{Var}(F')+\|F'\|_\infty)$ with no logarithm. For (6), $z$ is badly approximable by its quadratic equation. Use continued fraction denominators up to $N$, with bounded quotients. On a block of denominator length $b$ the points are within $O(1/b)$ of a translated equal grid, including the $O(b/N^2)$ error from the rational step. This gives bounded interval count error and the variation estimate. Greedy subtraction uses $O(\log(2N))$ blocks. For the second bound first use $z$ itself. The Fourier coefficients are $O(\operatorname{Var}(F')/m^2)$ and $\sum_{m>0}1/(m^2\|mz\|_{\mathbb R/\mathbb Z})$ converges by separation on dyadic blocks. The Lipschitz error of replacing the step sums to $O(\|F'\|_\infty)$. This argument also works for smooth test functions. In both estimates an additional weight on the segment costs its supremum plus its variation, by summation by parts.

For a test of PathBound sample its density at grid starts, deleting starts within $R$ indices of any of a fixed number of specified cuts, including all boundaries relevant to the test and to the low/high labels of its four translates. Use $R\ge 20$ large enough, $R=o(N)$. Denote the samples by $a_i$ and put
$$
 w_i=\sum_{j=0}^3a_{i-jT},\qquad C_i=N^{-1}\sum_{d=0}^{4T-N-1}a_{i-d}.
$$
Then $0\le w_i\le g$, supported on $h_i=0$, and $C_i=C(i/N)+O(R/N)$ uniformly. This follows by endpoint comparison using $T/N=z+O(N^{-2})$ and the bounded number of cuts. We may additionally require $w_i=0$ on any prescribed union of boundedly many intervals with $O(R)$ indices in total, by deleting the finitely many inverse images. By the four consecutive window identity in PeakSeparation (8) and (3),
$$
 Q\Gamma+\theta\sum_m C(Tm/N)G(H_m)
                      \le \sum_i w_i E_i+O(R/N).                \tag{7}
$$
Indeed $\sum w_i H_i=N\sum C_i x_i$, $\int C=1$, $\sum |G(H_i)|=O(1)$, and $T^2\equiv1$. This is an inequality for actual packings even when wall points have moved inward.

## 3. Weighted comparison outside the six cuts

We will prove a uniform upper estimate for the separation when $\Gamma\ge\Gamma_*-C_0/k$, for any fixed $C_0$. As throughout the proof we require score gain $\ge s_0$. Put
$$
 q=c-(N-3Z)/2,\qquad
 \rho(r)=N^{-1}+\sum_{d(i)\ge r}|x_i|,\quad \rho_0=\rho(8).
$$
By §1, $q\gg k$, $t-t_0=q/N+O(1/N)$, and $\rho(r)=O(1/r)$ for $1\le r\le N$. Recall that $b$ denotes the primitive in §1. On $d(i)\ge r+2$ both its sup norm and its variation are $O(\rho(r))$, by summing from the four midpoints.

Write $\mathcal A$ for (1), $\mathcal D=\mathcal A\cup(\mathcal A-T)$ for the cuts, and $\chi_i=\mathbf1_{h_i=0}$. Then $E_i=b_{i+T}-b_i$. The corresponding long-window error relative to $x^*$ is $b_{i+Z}-b_i$. Its reference label agrees with $h_i$ except at cuts. The following estimate uses both horizontal and diagonal edges. Let $\Omega$ be a union of boundedly many intervals of total size $o(N)$ containing the radius $r+5$ neighborhoods of the cuts, and set $w_i=0$ there by the deletions of §2. Suppose $r\ge10$. Uniformly in the test,
$$
 \theta\sum_{i\notin\Omega} C(Ti/N)G(H_i)-\sum_i w_i E_i
    \ \ge\ \theta K\sum_{i\in\Omega} E_i
               -O\left(\rho(r)+\frac{\log N}{N}\right).           \tag{8}
$$
In fact the sup norm and variation of $E$ on this exterior are $O(\rho(r))$. Expand $G(h_i+E_i)=A(2\chi_i-1)E_i-E_i^2$ and use (2). By the no-logarithm estimate of §2 we can replace $C(Ti/N)$ by its mean one in the linear term at cost $O(\rho(r))$. Since $\sum E_i=0$, it remains to prove
$$
  \sum_i a_i' E_i\ge -O(\rho(r)+(\log N)/N),\quad
  a_i'=(g\chi_i-w_i)\mathbf1_{i\notin\Omega}\ge0.                 \tag{9}
$$
This weight has a bounded number of constant pieces and its grid mean tends to $g(1-e)-4K>0$.

### 3.1 Paired horizontal comparisons, including the missing wall starts

For any uniformly bounded nonnegative weights $a'',a'''$ supported where $a'>0$,
$$
              \sum_i a''_i a'''_{Ti}(E_i+E_{Ti})\ge-O(\rho(r)).
                                                                    \tag{10}
$$
At ordinary starts use (4), with $Y_i=b_{i+Z}-b_i$ and similarly at $Ti$. The total error of replacing these by $E_i,E_{Ti}$ is $O(\rho(r))$ by variation and the permutation property. The quadratic term has this bound too, by (2).

The omitted starts and their $T$-images are in boundedly many rows and columns. Each such set has cyclic spacing at least $k$ or $M$ in index units. Here is a direct way to charge their negative contributions to variation. For a low index $i$ in this union where $a'_i>0$, choose
$$
                 j=M+d k,\qquad Tj=j-2M\pmod N
$$
within $O(k)$ of $i$ so that $j$ is ordinary. The congruence follows modulo $2M$ and $2k$. The vertical residue is $M\bmod k$, away from the walls, and two successive choices of $d$ cannot both put the horizontal index within a bounded distance of a wall since $k/M\to1/\sqrt3$. Both $j,Tj$ are within $C_1k$ of $i$. Exclude first the $O(1)$ indices on each row or column within $C_1 k+3$ of a boundary of $\{a'>0\}$. Their cost is $O(\rho(r))$. For all others both new starts stay in the same low exterior interval. Use (4) there. The two differences from $E_i$ cost at most a constant times the variation of $E$ and of the shifted $b$ on this interval within $C_1 k+2$ of $i$. These neighborhoods have bounded overlap. The quadratic error is $O(k\rho(r)^2/N)$ in total. Thus the sum of $E_i^-$ on the omitted low indices under consideration is $O(\rho(r))$. This applies to both coordinates in (10).

### 3.2 Mixing without a logarithm on the variable part

There is an interval of length bounded below, a fixed positive phase distance away from all the cuts, on which $a'$ is bounded below by a positive constant. This follows from the mean bound and the bounded number of pieces. Choose a nonnegative continuous piecewise linear tent $P_0$ supported there, of integral one and uniformly bounded slopes. Write $a''$ for the restriction of $a'$ to a sufficiently small fixed phase neighborhood of all the cuts and $m$ for its grid mean. Choose this neighborhood so small that $a'-a''-mP_0\ge0$ and this remainder has grid mean bounded below.

Apply (10) to $a''$ and $P_0$. In the first term mix $P_0$ using the no-logarithm estimate in §2 with $a'' E$ of variation $O(\rho(r))$. In the second change index by $T$ and mix $a''$ against $P_0 E$ of variation $O(1/N)$ using (6), extending grid weights to step functions on grid cells. This gives
$$
         \sum a''_i E_i +m\sum P_0(i/N)E_i
                       \ge -O(\rho(r)+(\log N)/N).
$$
Finally use (10) with both weights equal to $a'-a''-mP_0$. The terms coincide by $T^2\equiv1$ and their mixing error is $O((\log N)/N)$ by (6), since the weight vanishes near every cut. Divide by twice its grid mean. Addition proves (9), hence (8).

### 3.3 Positive cost on intervening annuli

If $I$ consists of boundedly many intervals at distance at least $r+J_0+5$ from every cut, then
$$
 \theta\sum_{i\in I} C(Ti/N)G(H_i)
       \ \ge\ \theta K\sum_{i\in I}|E_i|-O(\rho(r)+|I|/N).        \tag{11}
$$
Here $J_0$ is the fixed constant in [PeakLocalization (5)](../square/PeakLocalization.md). As for (8), replace the kernel by its mean after linearizing. We need only control wrong signs. On high windows $E_i\le O(1/N)$. Indeed a length $T$ window cannot meet three small fixed phase neighborhoods of centers, and the exterior has total absolute mass $O(1/N)$ by (2). On low windows the estimate cited above gives
$$
        E_i^-=H_i^-\le C/N+
          C\sum_{j=0}^{J_0}(|x_{i+j}|+|x_{i+T+j}|).
$$
Its proof chooses a nearby ordinary start whose conjugate is inside a low interval away from the cuts. The error parameter there is $O(1/N)$. Summation gives (11). All constants can be used along extracted subsequences as in §1. In particular one can fix $J_0$ before the fixed annular radii below.

## 4. The integer core and three choices of cutoff

Set
$$
              \gamma=\Gamma-D(t)p^2,\qquad \rho_*=\rho(\alpha k),
$$
where $\alpha>0$ is a sufficiently small fixed constant. Take it so small that the two shorter gaps are below $T$ by at least $100\alpha k$, the physical distances from all centers to the walls in index units are at least $100\alpha k$, and $q\ge100\alpha k$. We use the physical separation fact in §1 also for $|j|\le\alpha k$, decreasing $\alpha$ if necessary. Indeed each physical coordinate then changes by at most $\alpha k$ index steps. All pairs of distinct cuts in $\mathcal D$ are separated by at least $50\alpha k$.

For $m=c+j$ form a triple at $m-T,m,m+T$ and another by reflection of starts $i\mapsto-i-T$. For $|j|\le R\le\alpha k$ these are disjoint and their union $\mathcal C_R$ is the union of the radius $R$ neighborhoods of the six cuts, up to a shift of one on the reflected side. Let $u_j,v_j$ be the fractions of the respective positive cluster masses strictly before $c+j,c+T+j$ on their nearest-center arcs. Thus $u_{-1}\le1/2\le u_0$ exactly. The three values of $H$ are
$$
              A(u_j,v_j-u_j,1-v_j)+O(\rho_*).                    \tag{12}
$$
For example the first window contains the previous cluster and the indicated prefix of the first cluster up to masses at distance at least $\alpha k$. The middle window uses the suffix of the first and the prefix of the second. The last uses the suffix of the second and the next cluster. Equation (2) handles the negative parts and normalization. Reflection gives exactly the same three values.

The long window at $m$ has excess $A(v_{j+1}-u_j)+O(\rho_*)$. At $Tm$ it has excess $O(\rho_*)$ if $y+jz$ is outside the closed high set of PathBound. In fact the endpoints are away from every center by at least $\alpha k$, and the grid and model labels can differ only within $O(1)$ indices of a cut, since the phase error in $jT/N$ is $O(R/N^2)$. The start $m$ is ordinary. By (4) this gives $v_{j+1}\ge u_j-O(\rho_*)$ whenever required. Extend the two sequences to zero and one outside $[-R,R]$. This preserves the inequalities.

At the three conjugate indices $Tm-1,Tm,Tm+1$, the weights $C$ differ from $C(y+jz)$ by $O(1/N)$. The reflected indices are their negatives minus one. Using
$$
       G(Au)+G(A(v-u))+G(A(1-v))=-2A^2 f(u,v)
$$
and (12), we obtain for every test
$$
 \theta\sum_{i\in\mathcal C_R}C(Ti/N)G(H_i)
          =-Q\sum_j c_j f(u_j,v_j)+O(R\rho_*).                   \tag{13}
$$
By [PathBound (6)](PathBound.md), for some such test this is at least
$$
                  -QD(t)p^2+c_2\rho_0-O(R\rho_*),                \tag{14}
$$
where $c_2>0$. Indeed the mass outside radius 8 is controlled by the four cumulative tails in that bound and $O(1/N)$, using reflection. The error there is $O(\rho_*+R\rho_*^2)$.

### 4.1 An estimate with two radii

Take $R$ above a fixed threshold $R_0\ge 40+2J_0$ and at most $\alpha k$, and $\Omega\supset\mathcal C_R$ as in §3. The threshold may be included. Delete test starts so $w=0$ on $\Omega$. Combining (7), (8), (11) and (14), and decreasing an absolute positive constant $\kappa$ if necessary, gives
$$
 \gamma+\kappa\rho_0+\kappa\sum_{\Omega\setminus\mathcal C_R}|E_i|
   \ \le\ C\left(
       \rho(R/2)+R\rho_*+\frac{|\Omega|+\log N}{N}
                    +\left|\sum_{\Omega}E_i\right|\right).       \tag{15}
$$
In applying (8) and (11) one can use $r=R/2$. All constants are independent of $R$ and of the outer radius in the choices below. For (15) with the middle annulus empty take $\Omega=\mathcal C_R$. More generally when $\Omega=\mathcal C_U$, $R\le U\le\alpha k$, one has
$$
                          \left|\sum_\Omega E_i\right|
                                    \le C U\rho_* .               \tag{16}
$$
For each triple telescope to $b_{m+2T}-b_{m-T}$. Both indices are at distance $\ge\alpha k+2$ from the centers. The reflected triple contributes the same amount.

First choose $R=\lfloor\sqrt k\rfloor$, $\Omega=\mathcal C_R$. Then $\gamma\le O(k^{-1/2})$. Since $\Gamma\ge\Gamma_*-C_0/k$, we have $t\to t_0$ and $q=o(N)$.

### 4.2 A large neighborhood accounting for the almost coincident cuts

Now take $R=R_0$ fixed. Put $c_0=(N-3Z)/2$. Use as $\Omega$ the union of the five intervals
$$
             c_0+jT+[-10q,10q],\qquad -1\le j\le3 .
$$
They are disjoint eventually. The centers in (1) are $c_0,c_0+T,c_0+2T,c_0+3T$ with respective offsets $q,q,2-q,2-q$. This is why five intervals suffice to treat six cuts. In summing $E_i=b_{i+T}-b_i$ the three internal center transitions and the incoming transition cancel. Both end intervals of $b$, at $j=-1,4$, are a fixed positive phase distance from the centers, so
$$
                           \left|\sum_\Omega E_i\right|=O(q/N).
$$
Let $D_b=\sum_{\Omega\setminus\mathcal C_{R_0}}|E_i|$. Since $\rho_*\le\rho_0$, (15) gives
$$
                    \gamma+\kappa D_b\le C(\rho_0+q/N).          \tag{17}
$$

For any center $a'$ and $R_0+3\le |j|\le 2\alpha k$ start at $a'+j$ and add $T$ until reaching the end interval of $b$ at $c_0+4T$. At most four additions suffice. Each starting index lies in $\Omega\setminus\mathcal C_{R_0}$, since the offset relative to the corresponding cut is either $j$ up to one unit or differs from $j$ by $\pm(2q-2)$ up to one unit. The intervals at different chain positions are separated by a fixed fraction of $N$. Each $E$ value is used with bounded multiplicity. Thus
$$
       \sum_{R_0+3\le d(i)\le 2\alpha k}|b_i|
                    \le C(D_b+k/N),\qquad
                   k\rho_*\le C(D_b+k/N).                       \tag{18}
$$
For the second bound sum on each side between $\alpha k/2$ and $3\alpha k/4$. The absolute primitive there bounds from below the positive mass farther than $\alpha k$ on that half of the nearest-center arc minus $O(1/N)$, by the midpoint bound and total negative variation. Negative mass itself is $O(1/N)$. Consequently
$$
                       \gamma+c_3 k\rho_*\le C(\rho_0+q/N)       \tag{19}
$$
for a fixed $c_3>0$. No separate estimate of the signed error at either of the two coalescing cuts was needed.

### 4.3 Absorption at a fixed intermediate radius

Choose an integer $P$ sufficiently large compared with $R_0$, independent of $k$. First take $R=P$, $\Omega=\mathcal C_P$ in (15) and use (16). Next take $R=R_0$, $\Omega=\mathcal C_P$. We get
$$
 \begin{aligned}
 \gamma+\kappa\rho_0
     &\le C(\rho(P/2)+P\rho_*+(\log N)/N),\\
 \gamma+c_4 P\rho(P/2)
     &\le C(\rho_0+P\rho_*+(\log N)/N).
 \end{aligned}                                                    \tag{20}
$$
Here $P$ denotes a radius, distinct from the indexed score primitive. To see the second inequality, use offsets $P/4\le |j|\le P/3$ at each center. Translate by $T$ once or twice to exit the pair of centers. The intervening starts are in $\mathcal C_P\setminus\mathcal C_{R_0}$, and the final primitive is $O(\rho_*)$ by the gap bounds. Sum and use the same tail comparison as in (18), this time for mass at distance at least $P/2$. This proves
$$
         P\rho(P/2)\le C\left(
             \sum_{\mathcal C_P\setminus\mathcal C_{R_0}}|E_i|
                    +P\rho_*\right)
$$
with a constant independent of $P$.

Add the second inequality of (20) to the first with multiplier $C'/P$ large enough in its numerator to absorb $\rho(P/2)$. Choose $P$ so large that the new multiple of $\rho_0$ on the right is below $\kappa/2$. Divide by the positive coefficient of $\gamma$. Now add (19) with a fixed numerator over $k$ to absorb $\rho_*$. For large $k$ this yields
$$
              \gamma+c_5\rho_0\le
                     C\left(\frac{\log N}{N}+\frac{q}{Nk}\right).
$$
Since $t\to t_0$ and $\Gamma\ge\Gamma_*-C_0/k$, the definition of $D$ forces $q=O(k)$. We have proved
$$
 \boxed{\quad\Gamma\le D(t)p^2+O((\log N)/N),\qquad
        q=O(k),\quad \rho_0=O(1/k),\quad \rho_*=O(1/N).\quad}      \tag{21}
$$
The last bound follows by (19). Also $D_b=O(1/k)$ by (17). The reasoning is uniform over all high-score competitors in this range. One may take the entire argument on any subsequence violating a claimed uniform bound, using the further subsequences from §1, which contradicts the violation.

### 4.4 The score at a specified index

For later use take $R=R_0$ and $\Omega=\mathcal C_R$. Apply (13), (7), (8), (16) and (21) **before** selecting any test in (14). Since $\gamma\ge-C_0/k$,
$$
          \sum_j c_j f(u_j,v_j)\ge D(t)p^2-O(1/k)
$$
for every test. Thus by PathBound (7), if $d_y=\operatorname{dist}(y,\mathcal Y)>C/k$, the truncated cumulative sequences are within $O(1/(kd_y))$ in sup norm of one of the two profiles. Fix $q$ and the corresponding four reference sites. Define a reference score
$$
              G_k(q)=-\frac{nB}{4\ell}\,2A(P_c+P_{c+T}).
$$
By (2) and (5) the gain is in an interval of radius $O(1/k)$ about $G_k(q)$, for every $y$. If $d_y>C/k$ one can instead use **two** intervals, each of radius $O(1/(k^2 d_y))$. Their centers are obtained by evaluating the linear part of (5) on the two profiles with mass $A$ per cluster, placing the increments $u_{j+1}-u_j$ at $c+j$ and $v_{j+1}-v_j$ at $c+T+j$, and reflecting.

Here is the tail justification for this precision. Subtract the primitive value at the reference site on each arc. Total cluster errors cost $O(k/N)$ in the primitive sum. At distance $\ge\alpha k$ the bound $\rho_*=O(1/N)$ gives the same cost. Between $2R_0+10$ and $\alpha k$, sum the positive tail masses on each side. By the midpoint and negative variation estimates each is bounded by the corresponding absolute primitive plus $O(1/N)$, up to an index shift by one. Summing from $R_0+3$ counts each mass at least half its distance. Thus (18) gives first moment $O(1/k)$ in that range. At remaining bounded offsets outside $[-R_0+1,R_0-1]$ use $\rho_0=O(1/k)$. At the inner offsets the bounded differences of the primitive and the cumulative estimates give error $O(1/(k d_y))$ in the primitive sum. Multiplying by $O(1/k)$ proves the assertion.


### 4.5 Removing the logarithm in the separation bound

In fact
$$
                     \Gamma\le D(t)p^2+O(1/N).                   \tag{21a}
$$
It suffices to consider $\gamma\ge0$. In that case the inequality before (21) gives $\rho_0=O((\log N)/N)$. We already have $\rho_*=O(1/N)$. We will apply (20) again with its two **fixed** radii, improving the exterior estimate only for the chosen tests.

In either application with $R=R_0$ or $P$, choose the test of (14) using [PathBound §7](PathBound.md). In a fixed triangle and along convergent barycentric coordinates, every vertex with positive limiting weight uses a corner leaf eventually. Otherwise there is a uniform strict improvement in (14) along a subsequence, which contradicts (15) with that improvement, since $\gamma\ge0$ and its right side tends to zero. Thus there is a fixed-length interval near $.55$ on which $C(x)$ and $C(x+z)$ are bounded below and $g-w(x)$ is bounded below. This interval is uniformly away from the limiting cuts. Shrinking it by a bounded factor we may assume that $a'$ and both sampled kernels $C_i,C_{i+T}$ there are bounded below. The sampling deletions remove only boundedly many indices for fixed radii. We may also exclude $i$ with $Ti$ within 12 indices of any cut, a bounded further number by permutation.

To see why both kernels matter, put
$$
           \lambda_i=N d'_i x_i-Q\Gamma/N-\theta'_k G(H_{Ti})
                         \ge0 .
$$
Equation (7) remains true with $\sum C_i\lambda_i/d'_i$ added on the left by its exact derivation. Thus in (15) the same term divided by $Q$ may be retained on the left. In both applications the right side is $O((\log N)/N)$, by (16) and the improved $\rho_0$. On the interval just found,
$$
            \sum_i(\lambda_i+\lambda_{i+T})=O((\log N)/N).
$$
Now $E_{i+1}-E_i=x_{i+T}-x_i$ there. Subtract the two diagonal equations. Their penalties have arguments $H_{Ti+1},H_{Ti}$ by $T^2\equiv1$. The sum of the absolute differences of those arguments is $O(\rho_0)$ by the exclusions on $Ti$ and the definition of $H$. Replacing $d'_i,d'_{i+T}$ by one costs $O(1/N)$ in the sum of the equations, since the interval and its translate by $T$ are away from the sites and $\sum |x_i|=O(1/N)$ on those sets. Dividing by $N$ gives
$$
              \operatorname{Var}_{\rm interval} E
                                  =O((\log N)/N^2).              \tag{21b}
$$

We can now replace the error in (9) by $O(\rho(r))$. Choose a tent $P_0$ of integral one and uniformly bounded slopes supported strictly inside this interval. Choose a nonnegative continuous piecewise linear minorant $P_1$ of the step weight $a'$ by tapering to zero close to the ends of its constant pieces. Allow a plateau on the tent support, restricting to one constant piece if needed. Its slopes and number of pieces can be bounded uniformly. Make the mean $m$ of the nonnegative remainder $a''=a'-P_1$ so small that $P_1-mP_0$ is nonnegative and has mean bounded below. This is possible with fixed taper widths because there are uniformly boundedly many pieces and $a'$ is bounded below on the chosen support.

Apply (10) to $a''$ and $P_0$ as in §3.2. The first mixing error is $O(\rho(r))$. For the second, on the tent support write $E$ as a constant of size $O(1/N)$ plus a remainder of supremum and variation $O((\log N)/N^2)$ by (21b). For the constant part, mix the smooth $P_0$ against $a''$ by the no-logarithm estimate after changing index by $T$ if necessary. This costs $O(1/N)$, including replacement of the integral by the grid mean. For the remainder, (6) costs $O((\log N)^2/N^2)$. This proves
$$
                  \sum(a''_i+mP_0(i/N))E_i\ge-O(\rho(r)).
$$
Use (10) again with both weights $P_1-mP_0$, which admits the no-logarithm estimate. Adding gives the promised improvement. The proof of (20) now gives the two inequalities with $1/N$ replacing $(\log N)/N$. The fixed $P$ can be chosen sufficiently large for absorption with the new constants. In this choice the interval and slope bounds are independent of $P$, because they follow from the fixed phase subdivision, and the excluded set has boundedly many intervals of size $O(P)$ together with a bounded number of individual points. Terms with constants depending on fixed $P$ multiplying $1/N$ cause no problem. Since $\rho_*=O(1/N)$, the absorption proves (21a).


## 5. Construction realizing the moving bound

Here we use the same three-window algebra as [SplitPeaks](../square/SplitPeaks.md) with just two splitting positions and a nonconstant correction. Fix $0<b_1<b_2<\infty$. Let
$$
 c=(N-3Z)/2+q,\qquad b_1 k\le q\le b_2 k,\qquad
 y=Tc/N\bmod1\in[.199,.201],\quad t=c/N.
$$
Every interval of consecutive $q$ of sufficiently large fixed length contains such a $y$, by irrational rotation. The two gaps of (1) other than the prescribed $T$ gaps are shorter than $T$ by $\gg k$. The conjugate centers used below stay away in phase from the four sites, from one another and from their reflections. In particular for $y$ in the indicated interval the points $y,y+z,-y,-y-z$ are mutually distinct modulo one and all are disjoint from (1) in the limit. No physical distance to a wall is required for constructing a lower bound.

Set $\epsilon=C_6/N$ for a sufficiently large fixed constant $C_6$. Give the first cluster masses $Ap,A(1-p)$ at $c-1,c$. Give the second masses $A(p+\epsilon),A(1-p-\epsilon)$ at $c+T,c+T+1$. Copy by $i\mapsto-1-i$ to obtain $x^0$. Its short-window excess $H^0$ is binary except on (12) and the reflected triples with $j=0,1$, where the exact fractions are
$$
              (u_0,v_0)=(p,0),\qquad (u_1,v_1)=(1,p+\epsilon).
$$
Its long windows all have mass at least $A$. At the middle cut between the two clusters this uses $v_1-u_0=\epsilon>0$.

Write $q_j=T(c+j)$ mod $N$ and $W=Qp^2(1-100\epsilon)$. On the three indices $q_j-1,q_j,q_j+1$ put a correction $s$ of sum $-W$ for $j=0$, $-W/2$ for $j=1$. Take the two outer entries to be $\theta'_k G(H^0_{Ti})+\epsilon$ when the penalty is positive and zero otherwise. Set the middle entry by the sum. Reflect the list by $i\mapsto-1-i$, putting zero elsewhere. Each nonzero entry exceeds $\theta'_k G(H^0_{Ti})$ by at least $\epsilon$ eventually. Indeed the triple sum of the required penalties is $-2\theta'_k A^2 f(u_j,v_j)$, with $f(p,0)=p^2$ and $f(1,p+\epsilon)=(r-\epsilon)^2$. The factor 100 gives more than the required margin since $p^2=2r^2$ and $C_6$ is chosen large enough to cover the $O(1/N)$ coefficient errors.

We describe the correction on the remaining grid explicitly. Put
$$
 \beta=KW+\epsilon,\qquad d=(3W-\beta)/4 .
$$
Let $s^0$ denote $s$ with each triple collapsed to its center. Put
$$
 R_m=\beta T/N+(d/A) W_m^T(x^0)+W_m^T(s^0),\qquad
 L_m=\theta'_k(A-2H_m^0)R_m,\qquad \bar L=N^{-1}\sum L_m .
$$
Finally define
$$
           x_i=(1+d/(AN))x_i^0+s_i/N+
                         (\beta+L_{Ti}-\bar L)/N^2 .              \tag{22}
$$
The total is $4A$, since $4d-3W+\beta=0$. The reflection identity follows from $T^2\equiv1$ and the short-window reflection $m\mapsto-m-T$. Thus (22) represents an actual odd potential as in SplitPeaks §1. The coefficients and total variation of $L$ are bounded. Its centered contribution to any window of length $T$ or $Z$ is $O(1/N^2)$ with constant independent of $C_6$ for large $k$. In fact $a_T=(T^2-1)/N$ is an integer coprime to $T$, and $T/N=a_T/T+1/(NT)$. Over $T$ consecutive samples one therefore has a translated equal grid up to errors $1/N$. Adding one sample gives the assertion also for $Z$.

For clarity we verify the cuts in this use of (22). In a short window, a nonzero part of a triple can be cut off from its center only when the conjugate index belongs to the positive support of $x^0$. In fact $s_+=0$ for $j=0$ and $s_-=0$ for $j=1$. The first triple is cut between the minus and middle indices if the start or end is $q_0$, with conjugates of the start $c$ or $c-1$. The other is cut between the middle and plus indices at $q_1+1$, with conjugates $c+T+1$ or $c+T$. Reflection gives the same statement. Hence off the positive support,
$$
             H_m=H_m^0+R_m/N+O(1/N^2) \qquad(i=Tm).
$$
In (3), the positive support has a diverging left side, and nonzero $s_i$ have the strict margins just proved, absorbing the $O(1/N)$ errors by the choice of $C_6$. At every other index $H^0_{Ti}$ is binary and the term $L_{Ti}$ cancels the first-order penalty. Thus all diagonal squared lengths reach the level specified by
$$
                 Q\Gamma=\beta-\bar L-O(\epsilon)                 \tag{23}
$$
with a sufficiently large fixed constant in the subtraction.

For a long window the cut at $q_0$ corresponds to starts $q_0$ or $q_0-Z=q_{-1}-1$, and that at $q_1+1$ to starts $q_1+1$ or $q_0$. The respective conjugate starts are $c,c-1-T,c+1+T,c$. The original long-window excesses there are $A\epsilon,Ap,A(1-p-\epsilon),A\epsilon$, so the two paired excesses sum to a positive amount $\gg\epsilon$ even after the corrections. This includes the possibility of cutting both triples and the reflected cases. Otherwise use the collapsed sums. A $Z$ window can contain both $q_0,q_1$ only if it starts at $q_0$, already treated, and likewise for their reflections. Of the other pairs, only the two half-weight centers can both occur, since their limiting positions are $y+z,1-y-z$, while $1-y-z-y>z$ and $2y>z$. Thus the negative amount is at most $W$. An original positive excess is at least a constant times $\epsilon$. At a zero excess the new excess is at least
$$
           (\beta Z/N+d-W)/N-O(1/N^2)
                  =(z-1/4)\epsilon/N+O(1/N^2).
$$
This suffices for (23) on choosing $C_6$ large enough, since the required squared length increment is $O(B/N^2)$ and $z>1/4$. All constants in these errors can be taken uniform for $0<\epsilon\le .001$. The horizontal comparison is valid even at walls because normal displacements vanish. Every remaining pair has a fixed margin.

To compute the mean in (23), discard $O(1)$ window endpoints and replace the grid by the circle. All errors in the mean are $O(1/N)$ by the bounded number of intervals. Use
$$
 R(x)=\beta z+d\,\#\{\text{sites in window}\}-\nu([x,x+z]),
$$
where $\nu$ has weights $W,W/2$ at $y,y+z$ and their reflections. Its total is $3W$, so $\int R=0$. The high interval $[t-z,-t]$ sees no center of $\nu$ and $[1-t-2z,t+z]$ sees exactly the two half weights, by the strict bounds on $y$ and $t\to t_0$. Thus
$$
 \int_{\rm low}R=(1-e)W-3zW+2(t-t_0)W+O(\epsilon)
                 =(L-e+2(t-t_0))W+O(\epsilon).
$$
It follows that $\bar L=g\int_{\rm low}R+O(1/N)$ and that our separation has
$$
                   \Gamma\ge D(t)p^2-O(1/N).                 \tag{24}
$$
All constants are uniform over the indicated $q$. By (5), or the equal-wall Taylor expansion directly, the score gain of this construction is
$$
                  G_k(q)+O(1/k)=-4Kc_*\Phi(q/M,q/k)+o(1) .                    \tag{25}
$$
Indeed the $O(1/N)$ total mass correction costs $O(1/k^2)$ in score and the bounded offsets cost $O(1/k)$. The base index $(N-3Z)/2$ has coordinates $(-3,0)$ modulo $(M,k)$ and $\Phi$ has period one.

## 6. From a continuous limit to many discontinuities

For $b>0$ choose the separation $s_k(b)$ by
$$
          \Gamma(s_k(b))=\Gamma_*-2gp^2\,bk/N .
$$
On any fixed compact interval of positive $b$ this is above $a$ and strictly below $T_n$, by TwoPeaks. It decreases strictly with $b$. Put
$$
 M(b)=\max_{0\le x\le b}[-4Kc_*\Phi(x/\sqrt3,x)] .
$$
Here $M(b)$ denotes a function, distinct from the integer $M$. This is a continuous nondecreasing function, with supremum $S_{\max}$ by irrationality. Its initial value is strictly less, since a corner does not minimize $\Phi$. Thus there are fixed $0<b_-<b_+$ with
$$
           s_0<M(b_-)<M(b_+)< S_{\max}.
$$
Increase $s_0$ beforehand if necessary, so $s_0>1.4$ and the initial value is below $s_0$.

On $[b_-,b_+]$ define $H_k(b)=\max_{0\le q\le bk}G_k(q)$ over integers. We claim
$$
 F_n(s_k(b))-S(X)=H_k(b)+O(1/k),\qquad
                    H_k(b)\longrightarrow M(b)                   \tag{26}
$$
uniformly. Indeed $G_k(q)=-4Kc_*\Phi(q/M,q/k)+o(1)$ uniformly for $0\le q\le Ck$, from the formula for $G_k$ and §1, and its consecutive differences are $O(1/k)$. Uniform continuity gives the convergence of the running maxima. An integer realizing $H_k(b)$ has $q/k$ bounded below because the initial value is strictly below $s_0$. Decrease it by a sufficiently large bounded number of steps, staying in a fixed compact subinterval of positive $q/k$, so that $y\in[.199,.201]$ and $q\le bk-C_7$ for a sufficiently large fixed $C_7$. By (24) its construction is feasible at $s_k(b)$. This gives the lower estimate in (26), even with error $O(1/k)$.

In particular **every global maximizing configuration** in the window has gain at least $s_0$, and its actual separation has $\Gamma\ge\Gamma_*-C_0/k$ for a suitable fixed $C_0$. Apply (21a) to this actual separation. We get
$$
               0\le q\le bk+C_8.
$$
Now §4.4 and the consecutive difference estimate prove the upper bound in (26). The maximal jump strictly inside the window is $O(1/k)$, since every jump of $H_k$ is $O(1/k)$. The same bound holds at either end on the truncated domain.

There is a second, independent constraint on the **range** of the left side of (26). Its Lebesgue measure is $O((\log k)/k)$. In fact there are $O(k)$ possible $q$. Their $y$ coordinates are pairwise separated by $\gg1/k$, because $T/N=z+O(N^{-2})$ and $z$ is badly approximable. For the bounded number within $C/k$ of $\mathcal Y$ use the intervals of length $O(1/k)$ of §4.4. At distances between $j/k$ and $(j+1)/k$ there are $O(1)$ further possibilities per $j$. By §4.4 each adds at most two intervals of length $O(1/(kj))$. Summation proves the assertion.

For a monotone function, the missing values between its endpoint values are precisely the gaps at jumps, up to their endpoints. In the present problem there are finitely many Nash pieces by Paper II, and the integral of the absolute derivative over them equals the measure of the range. This follows by change of variables on each strictly monotone piece, taking one-sided limits at its ends. Continuous slope changes and equal-score branch switches have no atom. The value function in separation is left-continuous by compactness. Thus all the jumps counted in the increasing parameter $b$ are genuine right drops in separation, with the same sizes.

Write $I_k=(s_k(b_+),s_k(b_-))$. We have proved
$$
 \begin{aligned}
 \sum_{s\in I_k}\big[F_n(s)-F_n(s+)\big]&\longrightarrow
                            M(b_+)-M(b_-)>0,\\
 \max_{s\in I_k}\big[F_n(s)-F_n(s+)\big]
            &=O(1/k),\\
 \int_{I_k} -F_n'(s)\,ds &= O((\log k)/k).
 \end{aligned}
$$
In particular
$$
       \boxed{\displaystyle
           J\big((M+1)(k+1)/2\big)\gg k\asymp\sqrt n.}
$$
The unit-square width is $\Theta(k^{-8})$, since $\Gamma'(s)\asymp k^7$ here. This interval lies inside the gap from $a$ to the endpoint of the high class. Indeed all its interior points have high-score optimizers with strictly greater separation than $a$, so by TwoPeaks they belong to the high class. One can slightly enlarge the parameter interval while retaining the strict score inequalities. The estimate for the maximal jump refers to $I_k$ alone. The argument does not give an effective first population, or a result for all large populations.
