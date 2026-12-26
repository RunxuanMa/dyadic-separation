# Loss decomposition on the entire interval from $a$ to $b+$

This note extends the comparison in [MovingPeak](MovingPeak.md) to all scores above the low class, including physical positions on horizontal walls. We use [Endpoint](Endpoint.md) and [LowPeak](LowPeak.md). All constants and limits refer to the parameter 39 sequence. Let
$$
 d_n(s)=F_n(s)-F_n(s+),\qquad
 S_{\max}=-4Kc_*\min\Phi,\qquad S_{\rm lo}=-R(\mu_4)c_*\min\Phi .
$$

**Theorem.** On the full interval in the question,
$$
 \begin{aligned}
 F_n(a)-F_n(b+)&\longrightarrow S_{\max}-S_{\rm lo}>5.7,\\
 \sum_{a\le s\le b}d_n(s)&\longrightarrow S_{\max}-S_{\rm lo},\\
 \max_{a\le s\le b}d_n(s)&=\Theta(k^{-1}),\\
 \int_a^b -F_n'(s)\,ds&=O(k^{-1/3}\log k).
 \end{aligned}                                                     \tag{1}
$$
The derivative is integrated over the finitely many smooth pieces with the usual one-sided limits. In particular the true right drops carry asymptotically all this loss. The initial jump at $a$ has order $1/k$ and $b$ is a point of continuity. The bracket in the question is strictly inside the feasible interval by [TwoPeaks](../square/TwoPeaks.md).

## 1. The running comparison

Write $\mathcal L_k(s)=F_n^{\rm lo}(s)-S(X)$ and use the scales of MovingPeak, with $h$ in place of its running parameter to avoid confusion with the endpoint. Thus
$$
 \Gamma(s_k(h))=\Gamma_*-2gp^2hk/N,\qquad
 c_0=(N-3Z)/2,\quad c=c_0+q,\quad
 G_k(q)=-\frac{nB}{4\ell}\,2A(P_c+P_{c+T}),\qquad
 H_k(h)=\max_{0\le q\le hk,\ q\in\mathbb Z}G_k(q).
$$
The letter $P$ denotes the discrete score primitive in [InfiniteJumps §2](../square/InfiniteJumps.md). For $a\le s\le b$ we prove the following **uniform** estimates.
$$
 \begin{aligned}
  \Gamma(s)\ge\Gamma_*:\qquad
             F_n(s)-S(X)&=\mathcal L_k(s),\\
  s=s_k(h),\quad 0\le\Gamma(s)\le\Gamma_*:\qquad
             F_n(s)-S(X)&=\max(\mathcal L_k(s),H_k(h))+O(1/k).
 \end{aligned}                                                     \tag{2}
$$
Here $\mathcal L_k\to S_{\rm lo}>0$ uniformly and its variation is $O(1/N)$ by LowPeak. We first prove the estimates on the competition used in (2).

## 2. Horizontal wall positions and the path bound

Take any high-class configuration of actual separation $s>a$ and nonnegative gain. The reflection classification in Endpoint §§1–2 and the score bounds in its §6 imply that we have two exchanged pairs away from the vertical walls. Indeed the other types have at least two centers tending to corners, and if one center of exchanged pairs tends to a vertical wall they all do. Both conclusions contradict nonnegative gain. The uniform versions follow by subsequence extraction. Thus we have the four indices (1) of MovingPeak, with its median convention, and $q\gg k$. Both nonprescribed gaps are shorter than $T$ by $\gg k$, using just horizontal residues as in that note. We shall use (2)–(4) there. In its score formula (5) we provisionally allow $O(1/k)$ error by the total normal retreat bound.

We give the details needed to extend MovingPeak §§3–4. The exterior estimates use no lower bound on the physical distance of the centers to horizontal walls. In the inner comparison take the constant $\alpha>0$ there sufficiently small, imposing just the **vertical** wall distances, $q\ge100\alpha k$ and the gap bounds. At a radius $R\le\alpha k$ use $i=c+j$, $|j|\le R$. No such horizontal start crosses a vertical wall. A start on a horizontal wall also satisfies
$$
                  Y_i+Y_{Ti}\ge-O(1/N)
$$
by the actual length test in Endpoint (3).

The index $Ti$ stays at distance at least $10\alpha k$ from the three reflected cuts, by horizontal residues. For a direct cut $c+dT$, $d=-1,0,1$, if $Ti$ is within $10\alpha k$ of it then
$$
                       T(i-d)=i-d\pmod N.                        \tag{3}
$$
Indeed $(T-1)(i-d)$ is within $12\alpha k+2$ of zero and is divisible by $2M$. A fixed index of $T$ is a multiple of $k$. Hence at most one integer $j_0$ in $[-R-1,R+1]$ has $T(c+j_0)=c+j_0$. If such an integer exists, replace $y=Tc/N$ in the tests at this radius by
$$
                  y'=t-j_0z,\qquad t=c/N .
$$
Otherwise use $y'=y$. Their circle distance is $O(R/N)$, since $T/N=z+O(N^{-2})$.

For precision on the cutoff, if the replacement has been made, its size is at most $(R+1)/N+O(R/N^2)$. Thus for the indices far from all cuts the new high and low labels are unchanged. At the close indices in (3), $j=j_0+d$. When $d=\pm1$, $y'+jz=t\pm z$ belongs to the closed high set in PathBound. At $d=0$, $Ti=i$ and the displayed horizontal inequality applies to twice the desired long excess. This gives the link inequality $v_{j+1}\ge u_j-O(\rho_*)$ whenever required for the new tests, with $\rho_*=\rho(\alpha k)$ in MovingPeak. The three-window expansions there still hold. The cost of changing $y$ to $y'$ in (13) of that note is $O(R/N)$ by the uniform Lipschitz bound of the kernels and $\sum|G(H_i)|=O(1)$. It is included in $O(R\rho_*)$. All tests in (7)–(11) there are sampled at the unchanged four-site phase $t$ with this choice of second phase. Thus (14)–(16) apply with unchanged orders.

## 3. Independent cutoffs at the two offsets

Set $\gamma=\Gamma(s)-D(t)p^2$. We claim there exist fixed $\eta_0>0$, $C>0$ such that, for the configurations in §2,
$$
 \Gamma(s)\ge\Gamma_*-\eta_0\quad\Longrightarrow\quad
       t<t_1,\qquad
       \Gamma(s)\le \Gamma_*-2gp^2q/N+C/N.                     \tag{4}
$$
Recall $t_1=t_0+10^{-4}$. To prove existence it suffices to consider sequences with $\liminf\Gamma(s)\ge\Gamma_*$ and exclude a violation with the additive constant tending to infinity. Use $R=\lfloor\sqrt k\rfloor$ first in (15)–(16) of MovingPeak. As there $\gamma\le O(k^{-1/2})$, whence $t\to t_0$ and $q=o(N)$.

Use the fixed $R_0$ from that note. We modify only the large set $\Omega$ in §4.2 there. Take the ten intervals
$$
         c_0+jT+u+[-3\alpha k,3\alpha k],\qquad
         -1\le j\le3,\qquad u\in\{q,\,2-q\},
$$
with integer offsets. They are disjoint by $q\ge100\alpha k$, $q=o(N)$ and irrationality, and contain $\mathcal C_{R_0}$. The telescoping of $E_i=b_{i+T}-b_i$ now takes place separately at the two offsets. At $j=-1,4$ both end intervals for the primitive are a fixed phase distance from all centers. Consequently $|\sum_\Omega E_i|=O(k/N)$. The argument giving (18) of MovingPeak applies literally on the ten intervals. From each offset one moves by $T$ at most four times to the end interval, staying within its own list. Thus, with $D_b=\sum_{\Omega\setminus\mathcal C_{R_0}}|E_i|$,
$$
 \begin{aligned}
 \gamma+c_2 D_b &\le C(\rho_0+k/N),\\
 k\rho_*+\sum_{R_0+3\le d(i)\le2\alpha k}|b_i|&\le C(D_b+k/N),\\
 \gamma+c_3 k\rho_* &\le C(\rho_0+k/N).                          \tag{5}
 \end{aligned}
$$
Here $\rho_0=\rho(8)$, and $b_i$ in this note always denotes the mass primitive from MovingPeak.

The fixed-radius estimate (20) in MovingPeak is unchanged. Its two applications use fixed radii, so any change of second phase is $O(1/N)$, with constants allowed to depend on the fixed radii in the additive error. Absorbing as in §4.3 there, with (5) in place of (19), yields
$$
                 \gamma+c_4\rho_0\le C(\log N)/N .               \tag{6}
$$
To prove (4) we can suppose $\gamma\ge0$ since $t-t_0=q/N+O(1/N)$. Then $\rho_0=O((\log N)/N)$ and $\rho_*=O(1/N)$ by (5)–(6). This is exactly the input of MovingPeak §4.5. In both fixed-radius applications we may extract convergent triangles for the second phases separately. A strict leaf of positive limiting weight contradicts $\gamma\ge0$ as before. The common interval there stays away from the phase cuts, and the exterior comparisons including the charging of missing wall starts do not use any position bound on the horizontal walls. Retaining the diagonal slack and applying (21b) there again replaces $(\log N)/N$ by $1/N$ in (6). This proves (4). In particular $\Gamma(s)\ge\Gamma_*$ is impossible for a high competitor of nonnegative gain, since $q\gg k$.


## 4. The comparison from the moving edge back to $a$

From the first moment bound and the provisional score formula in §2 we have, at the reference index of every high competitor under consideration,
$$
                          S-S(X)=G_k(q)+O(1/k) .                  \tag{7}
$$
Here we use $|P_{i+1}-P_i|\le C$, reflection symmetry, and the $O(1/N)$ errors in each cluster mass. Consecutive differences of $G_k$ are $O(1/k)$.

Shrink $\eta_0$ if needed. First take $0\le h$ with $2gp^2hk/N\le\eta_0$. In the upper bound in (2) a high optimizer has nonnegative gain from the low comparison. Apply (4) to its actual separation to get $q\le hk+O(1)$. This proves the needed upper bound by (7). For the lower bound we need only consider an integer attaining $H_k(h)\ge\mathcal L_k(s_k(h))$. It satisfies $q\ge c'k$ for a fixed $c'>0$ by $\Phi(0,0)>0$ and uniform convergence of $P/\ell$. Move $q$ downwards by a bounded number of units until
$$
             y\in[.199,.201],\qquad q\le hk-C_0
$$
for a sufficiently large fixed $C_0$. This is possible by irrationality of the limiting phase step. The construction of MovingPeak §5 still gives separation parameter at least $\Gamma_*-2gp^2q/N-O(1/N)$ and gain $G_k(q)+O(1/k)$, hence suffices.

To check uniformity of this use of the construction, it is enough that $c'k/2\le q\le \delta_0 N$ for some sufficiently small fixed $\delta_0>0$. The two nondesignated gaps have margins at least a fixed multiple of $k$, and all the conjugate centers used for the corrections have fixed phase margins from the original centers and one another. The high interval $[t-z,-t]$ sees no correction center and $[1-t-2z,t+z]$ sees precisely the two half weights, since the inequalities used for $y$ have fixed margins at $t_0$. The computation in (24) there includes the full term $2(t-t_0)$ and has error $O(1/N)$ uniformly. Choose $\eta_0$ so that $\eta_0/(2gp^2)<\delta_0$. The first line of (2) already follows from (4) and the definition of the high class.

To extend to all $h$ in (2), put
$$
                 B_k^*=-\frac{nB}{4\ell}\,4A\min_i P_i .
$$
Always $H_k\le B_k^*$, and $F_n(a)-S(X)\le B_k^*+o(1/k)$ by [SplitPeaks §6](../square/SplitPeaks.md). At $h=\eta_0 N/(2gp^2 k)$ we have $H_k(h)\ge B_k^*-O(1/k)$. In fact from a minimum of $P$ use boundedly many horizontal moves by $Z$ to put the phase in a fixed interior subinterval of $(t_0,t_0+\eta_0/(2gp^2))$. Each such move costs $O(1)$ in the primitive by [InfiniteJumps (10)](../square/InfiniteJumps.md), since the minimum is away from walls, the two initial differences towards its neighbors are nonnegative and their sum is bounded. The extra move by $T=Z-1$ also costs $O(1)$. Thus both values in $G_k$ are within $O(1)$ of the minimum. Monotonicity now proves (2) all the way to $a$.

It follows that every jump in $[a,b]$ has size $O(1/k)$, since $\mathcal L_k$ is continuous there and each increase of $H_k$ is $O(1/k)$. In using the right trace at $a$ use (2) up to its endpoint, and at $b$ use LowPeak. The known first jump gives the matching lower bound for the maximum in (1).

## 5. The measure of the attained scores

Let $1\le U\le k^{1/3}$. First consider $0\le h\le U$. We prove that the measure of the range of $F_n(s_k(h))$ on this interval is
$$
                            O(U^2(\log k)/k) .                   \tag{8}
$$
The low branch contributes $O(1/N)$. For high optimizers, (4) gives $q\le Uk+O(1)$, and $\gamma\ge-O(U/k)$. We can use (5)–(6), uniformly by the same subsequence proof since $U/k\to0$. Thus
$$
             \rho_0+D_b=O(U/k),\qquad \rho_*=O(U/N).
$$
At every fixed $q$ one interval of length $O(1/k)$ suffices by (7). If $q$ is not within 20 of a multiple of $k$, the sharper score expansion in MovingPeak (5) has error $O(U/k^2)$. Indeed the diagonal starts meeting a wall then have distance at least 8 from every reference center. The horizontal residues of the centers are away from vertical walls and the vertical residues are $\pm q$ up to at most two steps. Their total absolute mass on wall starts is at most $\rho_0$, so the same restoration calculation as there costs $O(BU/k)$ in total normal displacement. The exceptional $q$ number $O(U)$.

For the other indices put $d_y=\operatorname{dist}(Tc/N,\mathcal Y)$ with the finite set of [PathBound §6](PathBound.md). When $d_y>C U/k$, the two-interval bound in MovingPeak §4.4 now has radii
$$
                          O(U/(k^2 d_y)).
$$
Indeed at the fixed inner radius the path bound has deficit $O(U/k)$ for every test by (7), (8), (13) and (16) of MovingPeak and the new tail estimates. Its replacement phase is within $O(1/N)$ of the given phase. Also $t-t_0=O(U/k)$. Thus the cumulative profile errors are $O(U/(kd_y))$ by PathBound (7). The first moment estimate on the intervening offsets in MovingPeak §4.4 is $O(U/k)$ by (5) here. The farther tail costs $O(k\rho_*)=O(U/k)$ in the primitive sum. This gives the asserted radii after accounting for the wall correction.

The $O(Uk)$ choices of $q$ have second phases pairwise separated by $\gg1/(Uk)$ since $z$ is badly approximable and $T/N=z+O(N^{-2})$. There are $O(U^2)$ within $CU/k$ of the finite set, and $O(U^2)$ more in each distance band $[jU/k,(j+1)U/k]$. Summing the interval lengths, including $O(U)$ horizontal wall exceptions, proves (8).

### 5.1 The remaining score loss

For a quantitative bound we use the uniform estimate
$$
                         |P_{i+Z}-P_i|=O(\log k).                 \tag{9}
$$
Here are details accounting for the wall tangent terms. The first differences of this array are $\Psi_{i+Z}-\Psi_i$ in InfiniteJumps (4). Outside a fixed number of vertical columns at or straddling walls, the latter differences on each horizontal row have supremum and total variation $O(1/k)$. A horizontal shift by two in the unreflected average direction cancels all except a bounded number of entering and leaving columns of sources. Each surviving direction has bounded variation along the row, since the direction from a fixed point rotates through at most a half turn, allowing a zero at coincidence. There are $O(k)$ survivors, divided by $n\asymp k^2$. The constant row weights, including doubling a tangent component, preserve the bound. Set the entries in the exceptional columns to zero in this row estimate. On each exceptional vertical column the original differences have supremum and total variation $O(1)$ down the column, directly from the same bounded variation of each direction, with finitely many wall changes.

On a cyclic interval of phase indices compare the sum of these differences with the interval fraction times the full sum. Along a row the phase step is $Z/N$ and along a column it is $(2-Z)/N$. These differ from $z,-z$ by $O(k^{-2})$. On segments of length $O(k)$ the interval count discrepancy is $O(\log k)$ by the denominator block argument of MovingPeak §2. Summation by parts and the preceding variation bounds give error $O(\log k)$ after adding all rows and exceptional columns. The full sum vanishes. Thus the array on the left in (9) has oscillation $O(\log k)$ and mean zero, proving (9).

Take $U=k^{1/3}$. There exists $0\le q\le Uk$ for which $c_0+q$ has the same vertical residue modulo $2k$ as a minimizing index of $P$ and differs from its horizontal residue by $O(k/U)$ modulo $2M$. Indeed fix the vertical residue and increase $q$ by $2k$ repeatedly. The normalized horizontal step $k/M$ is within $O(k^{-2})$ of the badly approximable $1/\sqrt3$, so the maximum gap in a segment of $\gg U$ steps is $O(1/U)$ by taking a denominator length comparable to $U$. The horizontal difference is even. Thus $O(k/U)$ horizontal moves and (9) approximate the minimum to $O((k/U)\log k)$, also for the additional move by $T$. We have
$$
            H_k(U)\ge B_k^*-O((\log k)/U).
$$
By (2), monotonicity and the upper bound at $a$, the entire remaining loss between $a$ and $s_k(U)$ is $O((\log k)/U)$. Above $s_k(0)$ there is only $O(1/N)$ loss. Together with (8) this gives the last bound of (1) by the range identity in MovingPeak §6.

## 6. Distribution of the jump loss

The limits of the scores at $a,b+$ follow from §4, uniform convergence of the primitive, and LowPeak. The strict numerical bound uses $\min\Phi<-.31$, $4K>39.71$, $R(\mu_4)<4.30$ and $c_*=39\sqrt3/128$. Subtracting the continuous variation gives (1). This comparison includes every continuous fold and every equal-score switch, which contribute no atoms.

There is also a limiting distribution. Assign each jump in $[a,b]$ its mass $d_n(s)$ at
$$
           h_k(s)=\frac{N}{2gp^2 k}\big(\Gamma_*-\Gamma(s)\big).
$$
There are no jumps with $h_k(s)\le0$ for large $k$ by (2), since $H_k(h)$ is uniformly below the low score on some fixed neighborhood of zero and any possible endpoint ambiguity there is excluded by $q\gg k$ and (4). The measures converge weakly on $[0,\infty)$ to the Stieltjes measure of
$$
        \mathcal M_*(h)=\max\left\{S_{\rm lo},\
                 \max_{0\le x\le h}[-4Kc_*\Phi(x/\sqrt3,x)]\right\}.
$$
Indeed on each compact interval this follows from (2), convergence of the running maximum as in MovingPeak §6 and the vanishing continuous contribution. Endpoint conventions cost at most $O(1/k)$. The limiting increase on the whole half-line equals $S_{\max}-S_{\rm lo}$ by irrationality, which also gives tightness by (1). The limiting function is Lipschitz, by integration of the bounded directional derivative in InfiniteJumps (7). In particular any fixed interval of $h$ with positive limiting increase contains $\gg k$ distinct jumps for large terms. This statement is about the distribution of the score losses. It leaves open the unweighted asymptotic count of jumps.


## 7. Many jumps individually larger than $100/k$

One can also count only jumps exceeding a specified size. In the following statement, a jump of size exactly $100/k$ may be discarded.

**Theorem.** For all sufficiently large terms,
$$
  \#\{s:s_k(.48)<s<s_k(.46),\ d_n(s)>100/k\}=\Theta(k).            \tag{10}
$$
The sum of those jumps is greater than $1/100$. The order remains $\Theta(k)$ on the larger interval $[1/\ell,T_n)$.

**Proof.** Write $f(x)=-4Kc_*\Phi(x/\sqrt3,x)$. It is strictly increasing for $0\le x\le1/2$. Indeed with $\mathcal U$ the potential of the uniform unit square,
$$
 f'(x)=\frac{16Kc_*}{\sqrt3}\left(-\mathcal U_1-\mathcal U_2/\sqrt3\right)
                    (x/\sqrt3,x)
$$
by InfiniteJumps (7), using subscripts for the two derivatives. These derivatives are negative below the respective midlines. More precisely $\mathcal U_{ii}\ge1/\sqrt2$ in the open square. Integrating first in coordinate $i$ gives, at coordinate $w$, the sum $w/\sqrt{w^2+v^2}+(1-w)/\sqrt{(1-w)^2+v^2}$ integrated over the other coordinate difference $v$, with $|v|\le1$. This also gives $\mathcal U_{ii}\le2$. Hence on $[.46,.48]$
$$
 f'(x)\ge\frac{16Kc_*}{\sqrt6}
       \big[1/2-.48/\sqrt3+(1/2-.48)/\sqrt3\big]>8 .
$$
Moreover $f(.46)>.95>S_{\rm lo}$. For the latter inequality use $R(\mu_4)<4.30$ and $-\min\Phi<.40$. For the former, the pure coordinate part of $\Phi$ at the center is below $-.336$ and the mixed part everywhere has modulus below $.067$, by [the integer computation](../../scripts/check_vacancy_score.py) of [VacancyScore §5](../square/VacancyScore.md). The preceding second derivative upper bound implies that at the indicated point
$$
 \Phi(.46/\sqrt3,.46)\le
   -.336+4(1/2-.46/\sqrt3)^2+4(.04)^2/3+.067<-.0458 .
$$
All strict comparisons here follow, for example, using $1.73205080<\sqrt3<1.73205081$ and $2.44948<\sqrt6<2.44950$.

Consequently every global optimizer on the indicated interval is high, and $q/k=h+o(1)$ uniformly. In fact $q\le hk+O(1)$ by (4), and a strictly smaller limiting argument would contradict (2), (7) and the strict increase of $f$. For the range cover of §5 there is now a useful restriction on the number of intervals needed. Apart from $O(1)$ exceptions, one interval per $q$ suffices and only the phases
$$
          y\in I\cup(-I),\qquad I=[z-t_0,1/2-z]                 \tag{11}
$$
are possible. To verify this use the proof of PathBound (7). The distance to the finite vertex set is greater than $C/k$ after excluding $O(1)$ indices, where $C$ can be an arbitrarily large fixed constant. At the fixed inner radius the phase replacement also has size $O(1/k^2)$. Both end vertices of the incident edge at $t=t_0$ must therefore use corner leaves, since a strict leaf would improve the bound by a fixed multiple of the distance to the vertex set, whereas the deficit is $O(1/k)$. By the edge check in PathBound §§5–6 the two vertices are in the same component of (11) and have the same orientation. The possible isolated phase for either side cannot give such an edge. Thus the profile used for the score interval is prescribed by that component. The phase $y$ stays between those vertices since the distance to them exceeds the $O(1/k)$ displacement of the ends of the edge slice. The $O(1)$ exceptional indices, including the horizontal wall exceptions of §5, each require only one interval of length $O(1/k)$.

The length of (11) is $2-7z=L-e<.074$. By the uniform rotation count (6) of MovingPeak and $q/k=h+o(1)$, the entire range on $[.46,.48]$ is therefore covered by at most
$$
                   \big[(L-e)(.48-.46)+o(1)\big]k
$$
closed intervals of total length $O((\log k)/k)$. The complement of this cover between the endpoint values has at most one more component than the number of intervals. Its total length tends to $f(.48)-f(.46)$. Each component lies within a single jump gap by monotonicity and right or left continuity as appropriate. Discard components of length at most $100/k$. The remaining length has lower limit at least
$$
      f(.48)-f(.46)-100(L-e)(.48-.46)>(8-7.4)\cdot.02=.012 .
$$
The retained components are disjoint. If several are in the same jump gap, their combined length is bounded by that jump. Endpoint jumps cost $O(1/k)$. This proves the lower bound on the sum even with the endpoints removed. The maximum jump bound in (1) proves the lower bound on the count. The total variation on $[1/\ell,T_n]$ is $O(1)$ by TwoPeaks §§2 and 6, as observed in Paper V §8, proving the asserted upper bound there. This proves (10).

An alternative last step is [formalized in Lean](lean/README.md). Enlarge every covering interval downwards by $100/k$ and add the gaps of larger jumps. By taking the last spacing above a given level, these intervals cover every level strictly between $F_n(s_k(.46))$ and $F_n(s_k(.48)+)$. The loss between those limits eventually exceeds $4/25$ since $f(.48)-f(.46)>.16$ and each endpoint jump is $O(1/k)$. The original cover has total length at most $1/2000$ with at most $.00149 k$ intervals for large $k$. This gives a strict lower bound of $1/100$ on the total size of the retained jumps, with both endpoints excluded.

### Consequence in the capacity window of Paper V

Let $\mathcal P(L)=2L^2/\sqrt3+(1+1/\sqrt3)L$. There is an absolute $c>0$ such that, for every fixed $C>39/(8\sqrt3)-1/2$, the number of populations $2\le n\le X$ satisfying
$$
 \#\{s\in(0,T_n):|\mathcal P(1/s)-n|\le C,\
                     d_n(s)>90/\sqrt n\}\ \ge c\sqrt n
$$
is $\Theta_C(\log X)$. Indeed $100\sqrt n/k\to100\sqrt{\sqrt3/2}>90$. Every spacing of (10) has $1/s=\ell+O(k^{-3})$ and hence the same limiting capacity difference as the first jump in Paper V §8. The lower bound follows by counting the geometric sequence of populations and the upper bound by the matching and arithmetic argument there. This does not bound the number of smaller jumps, or the number of populations with jumps outside the specified capacity window.

### Congruence classes and parity

Both $J(2m)$ and $J(2m+1)$ are unbounded, even when one counts only jumps above the threshold in (10). Indeed the recurrence
$$
 \binom{M_{j+1}}{k_{j+1}}
   =\begin{pmatrix}7&12\\4&7\end{pmatrix}
                      \binom{M_j}{k_j},\qquad (M_0,k_0)=(3,4)
$$
keeps $4\mid k_j$ and alternates $M_j$ between $3$ and $1$ modulo four. Thus $n_j$ is even for even $j$ and odd for odd $j$. In fact it alternates between $2$ and $3$ modulo four by the same calculation modulo eight. The first three populations are $10,1435,268474$. The asymptotic theorem does not assert its conclusions for these initial examples.

More generally fix $m\ge1$. Each residue of $n_j$ modulo $m$ that occurs at all occurs periodically, since the matrix has determinant one and permutes the state space modulo $2m$. Thus for every such residue the limsup of $J(n)/\sqrt n$ is strictly positive even within that class. This does not imply that every residue occurs or that the liminf of $J(n)$ over the integers is positive.
