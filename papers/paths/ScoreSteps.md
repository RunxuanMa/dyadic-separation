# The sizes of jumps in the moving interval

We sharpen [WholePeak §7](WholePeak.md) and isolate a short proof that does not require the low-class optimum, the high-class endpoint, or the separate jump at $a$. The only low-class estimate needed here is the bound $1.4$ from Paper V. Use [MovingPeak](MovingPeak.md) and put
$$
 r=\sqrt2-1,\quad p=1-r,\quad
 \lambda=1-7z/2,\quad \omega=11z-3=(\sqrt3-1)\lambda,
 \qquad f(h)=-4Kc_*\Phi(h/\sqrt3,h).
$$
Throughout this note $h$ is the moving coordinate, $\Gamma(s_k(h))=\Gamma_*-2gp^2 hk/N$, and $d_n(s)=F_n(s)-F_n(s+)$. The spacing $s$ decreases as $h$ increases. Write $a_1=.445,\ a_2=.48$ and let $I_k=(s_k(a_2),s_k(a_1))$. We use $h_s$ for the inverse coordinate. All statements are along the sequence of norm $-39$ in Paper V, with $k\to\infty$.

**Theorem.** The following bounds hold on this open interval.
$$
\begin{aligned}
 \max_{s\in I_k}d_n(s)&\ll k^{-1},\\
 \int_{I_k}-F_n'(s)\,ds+
        \sum_{s\in I_k:\ d_n(s)\le200/k}d_n(s)&\ll (\log k)/k,\\
 \sum_{s\in I_k:\ d_n(s)>200/k}d_n(s)&\longrightarrow f(a_2)-f(a_1)>.64,\\
 \liminf\ \sum_{s\in I_k:\ d_n(s)>300/k}d_n(s)
                 &\ge (16+2r)\omega\, [f(a_2)-f(a_1)]>.29 .
\end{aligned}                                                     \tag{1}
$$
In particular there are $\Theta(k)$ jumps strictly larger than $300/k$. The same order holds for jumps larger than $270/\sqrt n$ in the entire terminal interval $[1/\ell,T_n)$. For the latter use $300\sqrt n/k\to300\sqrt{\sqrt3/2}>270$ and the bounded variation in Paper V §8.

We also obtain a restriction on the normalized sizes. For each positive integer $m$ let $b$ be either $\lfloor m(\sqrt3-1)\rfloor$ or its ceiling. Form the discrete set
$$
 \mathcal S=\{0\}\ \cup\
 \left\{11m+\tfrac72 b+\epsilon(\tfrac32+2r):
   \begin{array}{ll}
    \epsilon=0 & (b\ \text{even}),\\
    \epsilon\in\{-1,1\} & (b\ \text{odd})
   \end{array}\right\}.                                          \tag{2}
$$
Then
$$
 \sum_{s\in I_k}\operatorname{dist}
       \left(d_n(s),\,\frac{f'(h_s)}k\mathcal S\right)
                     \ll \frac{\log k}{k}.                        \tag{3}
$$
Only a bounded initial part of $\mathcal S$ is needed. A jump can skip several candidate scores. The formula includes all such possibilities and does not assert realization of every size. The verification of the numerical bounds and the four return intervals is in [returns.py](../../scripts/peak_paths/returns.py).

## 1. A score comparison above both wall and low competitors

We first check
$$
                 f(a_1)>1.45,\qquad \min_{[a_1,a_2]}f'>18.5 .      \tag{4}
$$
Write $s_0=\sqrt3$ and $\mathcal U$ for the potential of the uniform unit square. The directional derivative in [InfiniteJumps (7)](../square/InfiniteJumps.md) gives
$$
         f'(x)=\frac{16Kc_*}{s_0}
          (-\mathcal U_1-\mathcal U_2/s_0)(x/s_0,x).
$$
The function is strictly increasing from $0$ to $1/2$, by symmetry and strict convexity in each coordinate in the formula for $\mathcal U$. More precisely
$$
 \mathcal U_{11}(w,y)=\int_{-y}^{1-y}
   \left(\frac{w}{\sqrt{w^2+v^2}}+
         \frac{1-w}{\sqrt{(1-w)^2+v^2}}\right)\,dv .
$$
It increases in each argument up to $1/2$. For $w$ this follows by concavity of $u/\sqrt{u^2+v^2}$ in $u\ge0$ and symmetry of the sum. For $y$ use that the integrand decreases in $|v|$. Interchange arguments for $\mathcal U_{22}$. Thus on the required segments from the evaluation point to the midlines the two pure second derivatives are bounded below by $\mathcal U_{11}(.25,.44)$ and $\mathcal U_{11}(.44,.25)$ respectively, both above $1.64$. Integrating gives the derivative bound of (4) since
$$
 \frac{16Kc_*}{s_0}\,1.64\left(\tfrac12-.48/s_0+(.5-.48)/s_0\right)>18.5.
$$
For $A(w)=\int_0^1\mathcal U(w,y)\,dy$, $A''(w)\le A''(1/2)<1.66$. By [VacancyScore §5](../square/VacancyScore.md) and [its integer check](../../scripts/check_vacancy_score.py) the pure coordinate part of $\Phi$ is below $-.336$ at the center and the mixed part is bounded by $.067$ in absolute value. This gives
$$
 f(a_1)>4Kc_*\big[.336-.067-
         3.32((.5-a_1/s_0)^2+(.5-a_1)^2/3)\big]>1.45 .
$$
In returns.py the two lower quadratures split each half of the integral at zero into 2048 equal subintervals and use the farther endpoint. The upper quadrature uses the nearer endpoint on $[0,1]$ and the exact integral of the weight $1-v$ for $A''$. Integer square roots round the ratios down in units of $10^{-12}$, with one extra unit for the upper sum.

## 2. The only packing estimates used here

We detail the dependence on the earlier notes to avoid any use of an endpoint result. Define
$$
 c_0=(N-3Z)/2,\quad c=c_0+q,\quad y_q=Tc/N\bmod1,\qquad
 G_k(q)=-\frac{nB}{4\ell}\,2A(P_c+P_{c+T}).
$$
Hereafter $A$ without an argument is the finite cluster mass. Write $D_k(h)=F_n(s_k(h))-S(X)$. All estimates in this section apply also on a slightly larger closed parameter interval.

* The construction of MovingPeak §5 uses $q\le hk-C$ within bounded distance of $hk$ with $y_q\in[.199,.201]$. The fixed constant $C$ absorbs the uniform separation error. Such $q$ exist by bounded return time to an open interval under an irrational rotation and $T/N\to z$. Thus $D_k(h)\ge G_k(\lfloor hk\rfloor)-O(1/k)=f(h)+o(1)$ by (25) there.
* By (4) the low class is excluded by [TwoPeaks §6](../square/TwoPeaks.md). Every optimizer has gain exceeding $1.4$ and actual spacing strictly larger than $a$. The high-class localization then gives exchanged pairs a positive distance away from the vertical walls. Here are the details needed from [Endpoint §6](Endpoint.md). A pair with gap $T+O(1)$ exists and reflection sends medians to medians up to bounded steps. If it is sent to itself then both centers tend to corners, by $2c+Z=O(1)\bmod N$. If a center is fixed by reflection, there must be two fixed centers and both tend to corners. These cases give negative limiting gain since $\Phi(0,0)>.60$ and $\min\Phi>-.40$. For exchanged pairs, if one center tends to a vertical wall they all do, which gives the same contradiction since $\Phi(0,y)>.34$. These three bounds follow from VacancyScore. Only this elementary wall comparison is used.
* Apply [WholePeak §§2–3](WholePeak.md) to the actual separation. It uses the path estimates of MovingPeak with the horizontal-wall correction and gives $q\gg k$ and $q\le hk+O(1)$. The rough score estimate (7) of WholePeak gives $D_k(h)=G_k(q)+O(1/k)$. Uniform convergence to $f$ and strict increase below $1/2$ imply $q/k=h+o(1)$ for every such optimizer. Hence all four centers are now away from both sets of walls.
* At these interior positions the primitive differences $\Psi$ in [InfiniteJumps (4)](../square/InfiniteJumps.md) give, for $q/k$ in a fixed neighborhood of $[a_1,a_2]$,
$$
              G_k(q+1)-G_k(q)= f'(q/k)/k+O(k^{-2}).             \tag{5}
$$
Indeed the two points corresponding to $c+1,c+T+1$ have coordinates $(q/M,q/k)+O(1/k)$ modulo the unit periods of the reflected field. Each original average direction differs from the continuous field by $O(1/k)$ uniformly there. Tile by equal-area fundamental cells of diameter $O(1/k)$, including an $O(1/k)$ boundary strip error. Outside the cells within distance $O(1/k)$ of the target use the gradient bound $C/|x-y|$ for the direction kernel, which is integrable. The nearby cells give $O(k^{-2})$. The field itself is Lipschitz by the same integral estimate. The coefficient follows from $knB/(4\ell)=39/64+O(1/k)$, $A=K+O(k^{-2})$, and $\Psi=2\mathcal U_1+(2/s_0)\mathcal U_2+O(1/k)$. Thus (4), the lower comparison and (5) give, uniformly,
$$
        q=hk+O(1),\qquad D_k(h)=G_k(\lfloor hk\rfloor)+O(1/k).     \tag{6}
$$
In particular every jump has size $O(1/k)$. These bounds use no regularity of the optimizing branch.

Let
$$
 I_+=[z-t_0,1/2-z],\qquad I_-=-I_+\pmod1.
$$
By [PathBound §§5–6](PathBound.md) and MovingPeak §4.4 the following holds for every $q$ in (6), apart from $O(1)$ exceptional integers. Namely $y_q\in I_+\cup I_-$, with the right profile for $I_+$ and the left profile for $I_-$. To see this, take $d_q$ to be circle distance to the finite set of vertex ordinates on $t=t_0$. If $d_q>C/k$ for a sufficiently large fixed $C$, the two vertices on that edge of the incident triangle must both use corner leaves. A strict leaf would improve the bound by at least a fixed multiple of $d_q$, impossible by the $O(1/k)$ deficit. The edge check and the slopes of the finitely many sides imply the asserted inclusion and sign. Points within $C/k$ of the finite set number $O(1)$ by bad approximability of $z$.

For every integer with $y_q$ in one of these two intervals define a model level
$$
 B_q=G_k(q)+\frac{f'(q/k)}{k}\,\xi_\pm,\qquad
        \xi_+=\tfrac12-p,\qquad \xi_-=-\tfrac12-r.               \tag{7}
$$
The two shifts are the means of the offsets of the two clusters. For the right profile they are the average of $-p$ and $1-p$. For the left profile they are the average of $-1-r$ and $-r$. The two reflected clusters give identical values. Formula (5) applies with the same derivative to each bounded offset of each cluster after accounting for its share of the mass. Thus MovingPeak §4.4 gives a closed interval about $B_q$ of radius
$$
                   O(1/(k^2d_q))                                 \tag{8}
$$
containing every optimal gain assigned to this $q$ for $d_q>C/k$. Use radius $O(1/k)$ about $G_k(q)$ at exceptional indices without the sign requirement. The total length of all these intervals is $O((\log k)/k)$ by $1/k$ separation up to a constant. These assertions concern a cover of scores, including limits of scores. They do not require that a model level be attained.

## 3. The rotation of the two allowed intervals

Write $x\in(0,\lambda)$ for the distance to the left end of either interval. Under addition of $z$ modulo one the first return to their union is as follows, apart from endpoints.

| start | condition | delay | destination | new coordinate |
|---|---|---:|---|---|
| either | $x<\lambda-\omega$ | 11 | same | $x+\omega$ |
| $I_+$ | $x>\lambda-\omega$ | 13 | $I_-$ | $x+\omega-\lambda$ |
| $I_-$ | $x>\lambda-\omega$ | 16 | $I_+$ | $x+\omega-\lambda$ |

For direct verification translate each open subinterval by $jz$ and test disjointness from both intervals up to the indicated return, then subtract the destination's left endpoint. The four calculations in returns.py use coordinates $(a+b\sqrt3)/78$ and comparisons by squaring. In particular the normalized induced map is rotation by $\sqrt3-1$, and a change of sign occurs exactly when it wraps around.

For the actual step $T/N=z+O(N^{-2})$, the table applies on all but $O(1)$ of the $O(k)$ indices considered here. More generally the same is true for any fixed number of consecutive returns. Indeed exclude $O(N^{-2})$ neighborhoods with suitable constant of the finitely many pullbacks of the endpoints and subdivision points. Uniform phase separation bounds the number of exclusions. Equivalently one can use $O(1/k)$ neighborhoods.

Order the model levels by increasing $q$ in the two intervals. Over any bounded number of steps the difference for an individual return, by (5) and (7), is $f'(q/k)/k$ times the corresponding number
$$
               11,\qquad 13-2r,\qquad 16+2r                     \tag{9}
$$
up to $O(k^{-2})$. Here $f'$ is Lipschitz, as follows from the direction kernel estimate. Even at exceptional indices for the return table the model levels are strictly increasing with gaps $\gg1/k$, since $|\xi_+-\xi_-|=2r<1$. Their gaps are also $O(1/k)$ by bounded return times. In $m$ steps of the induced rotation the number $b$ of sign changes is a floor or a ceiling as in (2). The two types of sign change alternate, so each pair contributes $29$ and an unpaired change contributes $13-2r$ or $16+2r$. This proves (2) for all sums of a bounded number of consecutive regular steps with the derivative evaluated at the initial point.

## 4. From the allowed levels to actual jumps

Let $J_k$ be the interval of scores strictly between the endpoint traces taken from the interior of $I_k$, after subtracting $S(X)$. Its length tends to $f(a_2)-f(a_1)$ by (6). Its complement of attained gains consists of the jump gaps, up to endpoints. This follows by taking the last spacing at which a prescribed score can be reached, or by the finite-piece argument in MovingPeak §6. The open jump gaps are pairwise disjoint and their endpoints are limits of attained gains. Use all model levels for $a_1 k-C'\le q\le a_2 k+C'$ with $C'$ large and fixed, enough to include (6) and to bracket $J_k$ by (5)–(6) and bounded return times.

Here is a precise accounting for overlaps. Increase the fixed constant in the exclusion $d_q\le C/k$ so that each remaining radius (8) is smaller than one tenth of the uniform lower bound on gaps between model levels. The remaining intervals are disjoint. Mark the $O(1)$ exceptional intervals of radius $O(1/k)$, the exceptional return sites and an $O(1/k)$ neighborhood of the two ends of $J_k$. For the return table we use a fixed number of steps larger than the maximum number of model gaps met by any jump. This maximum is bounded by (6) and the lower bound on gaps. Enlarge the marked intervals by a sufficiently large fixed multiple of $1/k$ to cover all affected levels and their immediate neighbors. The union of jump gaps meeting these marks has total length $O(1/k)$, by disjointness and the jump cap. In estimating (3) charge this length to the alternative zero.

Each other jump gap either has both endpoints in one covering interval or it joins two different covering intervals. All gaps of the first kind have combined length $O((\log k)/k)$ by (8). For the second kind an interval can be used at most once as the lower interval and once as the upper one, by disjointness of the open gaps. Thus replacing the endpoints by their model levels costs $O((\log k)/k)$ in total. The number of these jumps is $O(k)$. For an endpoint taken as a limit in the cover, choose an index actually occurring on an approaching subsequence, so (6) holds with $h=h_s$. The intervening returns are regular. Applying (9) and replacing $q/k$ by $h_s$ costs $O(k^{-2})$ per jump. This proves (3). Since every positive element of (2) is at least $11$, for jumps no larger than $200/k$ the distance in (3) is at least a fixed positive multiple of the jump, by (4). The range cover bounds the integral of the negative derivative. This proves the first three assertions in (1).

For the last assertion take consecutive model levels arising from a return of length $16$ and lying outside the marked sets. Between their two covering intervals there is an open interval free of attained scores. It is contained in a single jump gap. The length before subtracting the two radii is at least $18.5(16+2r)/k-O(k^{-2})$. By increasing the exclusion constant once more, every such remaining interval has length greater than $300/k$. We may add their lengths even when several lie in the same jump gap. The discarded radii sum to $O((\log k)/k)$ and the marked portions cost $O(1/k)$. The starting subinterval for this return has length $\omega$. Hence
$$
 \frac1k\sum_{\substack{a_1 k\le q\le a_2 k\\
                 \text{return of length }16}} f'(q/k)
                   \longrightarrow\omega\int_{a_1}^{a_2} f'(h)\,dh .
$$
This follows by the rotation discrepancy estimate of MovingPeak §2 and summation by parts. The $O(1)$ changes at the ends are harmless by (5)–(6). This proves the last line of (1), since $\omega>.02698$, $16+2r>16.82$ and $a_2-a_1=.035$.

This argument places no restriction on how many arbitrarily small jumps can occur inside one covering interval. The quantitative bound on their *total size* is what permits the counting conclusion.

## Replay

From the root run the checks in [the proof guide](README.md) for MovingPeak and the score primitive, and

~~~sh
python3 scripts/peak_paths/returns.py
~~~

The new script checks the circle calculation, the one-dimensional monotone quadratures and the numerical inequalities of (1) and (4). It does not check the asymptotic packing estimates, which are proved in the linked analytic supplements.
