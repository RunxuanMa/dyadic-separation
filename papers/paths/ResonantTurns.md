# More downward events and a sharper supporting-slope distribution

**Update.** [PhaseRigidity §8](PhaseRigidity.md) proves the statements here with $A=0$, in particular $J(n)+K(n)\gg\sqrt n$. It gives the modified exterior estimate and explains the lower comparison for $\lfloor c_0\sqrt n\rfloor$ blocks.

Set $s_0=\sqrt3$, $\alpha=s_0/2$, $D=\sqrt n$, $\lambda=\log(2+n)$, and
$$
 t=x/\sqrt{\alpha n},\quad \ell=1/t,\quad
 f_n(x)=F_n(t)/n^2,\qquad f(x)=\tfrac12\mathcal E(\rho_{x^2}),\qquad
 g(x)=(1+1/s_0)\frac{\sqrt\alpha}{x}B_{x^2}.
$$
The continuum quantities are those of [WeightedSurface](WeightedSurface.md). In particular $f+g/D$ is exactly $\mathcal B_n(\ell)/n^2$. Take a compact interval $I_0$ of positive length sufficiently close to one on the left, with $\max I_0<1$. Use $I_2\Subset I_1\Subset I_0$ of positive length. In a neighborhood of $I_0$, $f$ is uniformly strongly concave and $C^{1,1}$ by Paper V and [TurnTransport §2](../square/TurnTransport.md). Require $x^2$ to be in the range of the weighted theorem. Constants may depend on these intervals. The results hold for every sufficiently large integer $n$.

**Theorem 1.** For an absolute $A>0$, the number of genuine jumps and continuous downward turns together satisfies
$$
                J(n)+K(n)\ \gg\ \frac{\sqrt n}{\lambda^A}.        \tag{1}
$$
The events can all be counted inside $I_2$ in the rescaled variable. More precisely one obtains this many disjoint intervals of length $O(1/n)$ in physical spacing, each containing a jump or a downward turn. They can be taken around $t=1/m$ for distinct integers $m$. An interval with neither a jump nor a vertical downward turn must carry total finite slope decrease at least $c n^{5/2}/\lambda^A$ at its finite downward turns, in the original $F_n,t$ units.

**Theorem 2.** Let $L_n$ be the least concave majorant of $f_n$ on $I_0$ and put $h=n^{-1/3}$. Then
$$
  \|L_n-f-g/D\|_{L^\infty(I_1)}\le C h^2,\qquad
  |p-f'(x)|\le Ch\quad(x\in I_2,\ p\in\partial^+ L_n(x)).        \tag{2}
$$
Here $\partial^+$ means the interval of slopes of lines supporting from above. Give each internal point $x$ the length of the interval of slopes supporting $f_n$ at $x$ over $I_0$, with length zero for an empty set. Write $\mu_n$ for the resulting measure. It is concentrated on jumps and downward turns. Uniformly for $[u,v]\subset I_2$,
$$
                       \mu_n([u,v])=f'(u)-f'(v)+O(n^{-1/3}).      \tag{3}
$$
Either endpoint can be removed. In particular each mass is $O(h)$. This changes the power $1/4$ in the supporting-slope error in Paper V to $1/3$ on this band.

**Theorem 3.** Every touching point $f_n(x)=L_n(x)$ in $I_1$ satisfies
$$
             |2\ell-M|+|2\ell-s_0 k|\le C D^{-1/3}\lambda^A       \tag{4}
$$
for some positive integers $M,k$. All the touching points in $I_2$ can be grouped by $M$ into between $c/h$ and $C\lambda^A/h$ nonempty groups. Each lies within $C h^2\lambda^A$ of $2\sqrt{\alpha n}/M$ in $x$. Distinct centers are at least $ch/\lambda^A$ apart. The exponents of the errors in (2)–(3) cannot be improved by a fixed power of $n$. In fact
$$
 \sup_{I_2}(f+g/D-L_n)\ge c h^2/\lambda^{2A/3},\quad
 \sup_{[u,v]\subset I_2}|\mu_n([u,v])-f'(u)+f'(v)|
                                 \ge c h/\lambda^A .              \tag{5}
$$
The counting in (1) includes many points that need not carry supporting slopes.

**Theorem 4.** For every fixed $0<\epsilon<1$, there are constants $c,C>0$ such that for every $1\le r\le c n^{(1-\epsilon)/2}$, there exist $r$ disjoint open intervals $W_i\subset(0,T_n)$ of lengths at most $C r^2/n^2$ with the following property. Write $j_i$ for the sum of the true drop sizes in $W_i$. At a jump measure the outgoing slope from the right trace. Let $v_i$ count infinite downward changes in slope and let $l_i$ be the sum of the finite positive decreases in slope, including those at jumps in both counts. Then
$$
  \frac{j_i}{n^{(3-\epsilon)/2}}+v_i+
        \frac{r^2 l_i}{n^{(7-\epsilon)/2}}\ge c .                 \tag{6}
$$
In particular §5 gives a tradeoff using only the original counts and slope losses at continuous points. The band for Theorem 4 can be chosen depending on $\epsilon$.

## 1. Two comparison estimates

We record a small improvement of the continuity of the boundary coefficient in [OuterResonance §5](OuterResonance.md). In the density range here, $|H_{a'}\triangle H_a|\le C |a'-a|$ and $B_a$ is Lipschitz. Indeed set $\Delta=|H_{a'}\triangle H_a|$, $d_a=|a'-a|$, $u=\rho_{a'}-\rho_a$, $w=(\mathbf1_{H_{a'}}-\mathbf1_{H_a})/a$. Then
$$
    \|u-w\|_1\le C d_a,\qquad
    \|V_{a'}-V_a\|_\infty+|\tau_{a'}-\tau_a|\le C(\Delta+d_a).
$$
For the latter bound use boundedness of the kernel, comparison of quantiles under a uniform change of potential, and the lower area bound per unit level for a fixed potential. The corresponding upper area bound and threshold signs give
$$
 c\Delta^2\le\int[(V_{a'}-\tau_{a'})-(V_a-\tau_a)]w
       \le \mathcal E(u)+C(\Delta+d_a)d_a\le C(\Delta+d_a)d_a .
$$
The middle comparison uses $\int u=0$ and the **difference** of the potentials and thresholds in the error against $w-u$. This proves the assertion by solving the quadratic inequality, and $g$ is Lipschitz.

Write $P_n(x)=f(x)+g(x)/D$ here. For $\ell=\sqrt{\alpha n}/x$ put
$$
        \omega(\ell)=\operatorname{dist}(2\ell,\mathbb Z)
                 +\operatorname{dist}(2\ell,s_0\mathbb Z).
$$
We have the upper estimate, uniform on $I_0$,
$$
         f_n(x)\le P_n(x)+C/D^2-
                              \frac{c\,\omega(\ell)}{D\lambda^A}. \tag{7}
$$
To see this, take an optimizer and let $d=1+((\mathcal B_n(\ell)-S)/n)_+$. The score is at most $\mathcal B_n(\ell)+C n$ by [OuterResonance §1](OuterResonance.md). Also
$$
                          \omega(\ell)\le C d\lambda^A/D.          \tag{8}
$$
Indeed if $d\lambda^A/D$ exceeds a sufficiently small constant this is immediate. Otherwise the cover by finitely many overlapping exterior squares and the period and mirror comparison in [ReflectedFans §1](ReflectedFans.md), before §1.1, give two lattice period vectors to $O(d\lambda^A/D)$. That argument uses (5) of [LatticePhases](LatticePhases.md) and the weighted defect bound. It requires only that this last error be sufficiently small, without any a priori choice of $m,k$. The two mirror comparisons identify the horizontal and vertical axes up to interchange. Thus after interchange the approximating period vectors are horizontal of integer length and vertical of length in $s_0\mathbb Z$. This proves (8) and hence (7).

For the lower comparison take $r$ consecutive equally long blocks in the range of $m$ for which $x_m=\sqrt{\alpha n}/m$ belongs to a fixed subinterval of $I_0$. Whenever $1\le r=o(D)$ there is an integer $m$ in each block with
$$
             0<m-\alpha\lfloor m/\alpha\rfloor\le C r/D,\qquad
                    f_n(x_m)\ge P_n(x_m)-C(1+r)/D^2 .             \tag{9}
$$
This is the translated grid and triangular lattice selection of OuterResonance §§4–5, with the range extension in [TurningPaths §5](TurningPaths.md). The constants do not depend on $r$. For use with a fixed subinterval one can take the same grid argument with a length proportional to $D/r$, and restrict to a middle part of each block.

## 2. Downward events around integer widths

Use (9) inside the middle of $I_2$ with $r=\lfloor c_0 D/\lambda^A\rfloor$. Use original separations
$$
           t_m=1/m,\qquad t_m^\pm=t_m\pm 1/(10m^2).
$$
These open intervals are disjoint for distinct integers $m$ large enough. At both ends the distance of $2/t$ to the integers is bounded below by an absolute constant. Let $x_m^\pm=\sqrt{\alpha n}\,t_m^\pm$. The $C^{1,1}$ bound on $f$ and the Lipschitz bound on $g$ show that
$$
     \left|P_n(x_m)-\tfrac12(P_n(x_m^-)+P_n(x_m^+))\right|
                                                              =O(D^{-2}).
$$
By (7) and (9), choosing $c_0$ sufficiently small,
$$
      F_n(t_m)-\tfrac12\big(F_n(t_m^-)+F_n(t_m^+)\big)
                                          \ \gg\ n^{3/2}/\lambda^A.   \tag{10}
$$
A strict midpoint inequality forces a genuine jump or a continuous downward turn inside the interval by Paper V, or by the first maximum after subtracting the chord in [JumpGlue](../../Separation/JumpGlue.lean). This proves (1).

For the rate version, on any interval $[a,b]$ with midpoint $t$ and no jump or vertical turn in its interior, the difference of left and right secant slopes is at most the sum of all downward changes of slope at finite turns inside. Indeed the derivative is nondecreasing on each smooth piece, and upward changes only decrease this difference. One may replace $F_n(a)$ by $F_n(a+)$, increasing the left secant slope, and use left continuity at $b$. For a version allowing internal jumps one must account for possible slope changes across those jumps, as in §5. Dividing twice (10) by the half-width proves the claimed finite slope bound.


## 3. The envelope and its supporting slopes

For the lower estimate in (2) use $r=\lfloor1/h\rfloor$ in (9) across $I_0$. On both sides of any $x\in I_1$ there are grid points $x_m$ within $O(h)$, with $f_n(x_m)\ge P_n(x_m)-O(h^2)$. Interpolate by a chord. The chord error for $f$ is $O(h^2)$ and that for $g/D$ is $O(h/D)$, giving $L_n(x)\ge P_n(x)-O(h^2)$. For the other direction use, for any $y\in I_0$,
$$
 \begin{split}
   f_n(y)&\le P_n(x)+f'(x)(y-x)-c|y-x|^2+
                           C|y-x|/D+C/D^2\\
          &\le P_n(x)+f'(x)(y-x)+C'/D^2 .
 \end{split}                                                       \tag{11}
$$
This is strong concavity, Lipschitz continuity of $g$, and (7). The affine bound majorizes $L_n$ as well. This proves the first part of (2). To control the slopes at $x\in I_2$ compare the two secants over lengths $h$ with the first estimate on $I_1$. The error from $g/D$ in these secants is only $O(1/D)$. This proves the second part, also on any slightly larger compact subinterval of the interior of $I_1$.

For clarity, the supporting intervals are those for the entire band $I_0$. By upper semicontinuity the envelope is formed by chords of $f_n$. Its internal contact points are jumps or downward turns, by strict convexity on the smooth pieces and the one-sided slope test of Papers II and V. Equivalently, a continuous point where the one-sided slopes allow a common tangent but have no strict decrease cannot admit an upper supporting line, by strict convexity immediately to its left. The contacts are therefore finite and every interior vertex of the polygonal envelope is a contact. At such a vertex the supporting interval has length $L'_{n,-}-L'_{n,+}$. At other interior points the mass is zero. The mass on $[u,v]$ is $L'_{n,-}(u)-L'_{n,+}(v)$. Thus (3) follows from (2), including the endpoint variants.

## 4. Arithmetic localization and lower bounds on the errors

At a contact in $I_1$, (2) implies $d\le1+C n h^2=O(D^{2/3})$ for each optimizer. This and (8) prove (4). The error in the corresponding $x$ position is $O(D^{-4/3}\lambda^A)$. For different integers $M$ the associated $k$ are distinct for large $n$. The integer norm gives
$$
   c/|k-k'|\ \le\ |(M-M')-s_0(k-k')|
                            \le C D^{-1/3}\lambda^A .
$$
The first comparison uses $|M-M'|=O(|k-k'|)$ and irrationality. This proves the center separation, and gives the upper count by packing an interval. Each group has mass at most $O(h)$ by (3) applied to its enclosing interval and the Lipschitz bound on $f'$. A positive total mass is needed on $I_2$ by strong concavity and (3), proving the lower count. The separation and the much smaller group radii leave an interval of length at least $ch/\lambda^A$ without mass in $I_2$. Its middle half gives the second inequality in (5).

For the first inequality in (5) use $l=c_0 h/\lambda^{A/3}$ with $c_0$ small. The number of integers $M\asymp D$ with
$$
                       |M-s_0k|\le C_0 D l^2\lambda^A              \tag{12}
$$
for some positive integer $k$ is $O(1+D^2 l^2\lambda^A)$ by the same norm argument. Use a sufficiently large fixed $C_0$. The union of the intervals of radius $2l$ about their centers in $x$ has length $O(l+c_0^3)$, so choose $x$ in the middle half of $I_2$ outside it. For $|x-y|\le l$,
$$
                   \omega(\sqrt{\alpha n}/y)\ge D l^2\lambda^A .
$$
Otherwise the nearest integers would give (12) with center within $O(l^2\lambda^A)=o(l)$ of $y$. By (7) and (11), for all these $y$ we have
$$
      f_n(y)\le P_n(x)+f'(x)(y-x)-c l^2 .
$$
Here $D^{-2}=o(l^2)$ and the Lipschitz error is absorbed as in (11). For $|x-y|\ge l$ this follows from the first line of (11) using $1/D=o(l)$. This affine bound over $I_0$ proves the lower estimate at $x$ for the difference between $P_n$ and $L_n$, as required.

## 5. The budget at the sharper scale

Apply [TurningPaths, Theorem 2](TurningPaths.md) and use its notation for the integers $m$. Put
$$
      t=1/m,\qquad
      w=\frac1{m-C_\epsilon' r^2/m^2}-\frac1m\asymp_\epsilon r^2/n^2 .
$$
The right half $[t,t+w]$ has loss at least $c' n^{(3-\epsilon)/2}$. On the left half, by (7), (9) and Lipschitz continuity of $P_n$,
$$
      F_n(t-w)-F_n(t)\le C_\epsilon(n(1+r)+n^2 D w)
                         \le C_3 n(1+r).
$$
Indeed $r=O(D)$, and the lower comparison is at the very same $m$ as in TurningPaths. In this argument take the blocks in the interior of a band that also allows the left comparison. Shrink the constant bounding $r$ so that this loss is at most half of the right half lower bound. The open intervals $W_i=(t-w,t+w)$ are still disjoint because the shifts in reciprocal spacing are $o(1)$.

For reference, on any such interval write $D_+=F_n(t)-F_n(t+w)$ and $D_-=F_n(t-w)-F_n(t)$. Using the full left and right slopes across every break as specified in Theorem 4, if there is no infinite downward change **inside**, then
$$
                   D_+-D_-\le j_i+w l_i .                         \tag{13}
$$
Indeed the smooth pressure in the original units $-F'_n$ is nonincreasing on each smooth piece. For any two regular points $x<y$ inside the interval its value at $y$ is at most its value at $x$ plus $l_i$, by adding the changes across all intervening breaks. The left derivatives are finite by Paper II. Use this with $y=x+w$ and integrate from $t-w$ to $t$. Add the true drops on the right half, including $t$ and excluding $t+w$. Drops on the left half only decrease the difference. This proves (13) without charging either endpoint, using the finite-piece change of variables at those endpoints. When a jump has infinite outgoing slope it was already counted in $v_i$. Equation (6) follows.

For a bound in the original notation let $W=\bigcup_i W_i$, let $J_n(W),V_n(W)$ count genuine jumps and continuous vertical turns there, and at each continuous finite downward turn put $q_t=F'_{n,-}(t)-F'_{n,+}(t)$. A single jump or vertical turn in a window pays for that window. Otherwise (13) forces finite slope loss at least $B_r=c_2 n^{(7-\epsilon)/2}/r^2$ there. Thus
$$
          J_n(W)+V_n(W)+
          \sum_{\substack{t\in W\\\text{finite downward turn}}}
                      \min(1,q_t/B_r)\ \ge\ r .                  \tag{14}
$$
The capping is valid since a sum of nonnegative terms at least one still has sum at least one after each term is capped at one. In particular
$$
            J(n)+V(n)+\frac{r^2 L(n)}{c_2 n^{(7-\epsilon)/2}}\ge r .
                                                                    \tag{15}
$$
The proof of (10) gives the analogous capped bound with $r\gg D/\lambda^A$ and $B_r=c n^{5/2}/\lambda^A$.

For instance choosing any fixed number of windows shows that if $J+V$ stays bounded along a sequence, $L(n)\gg_\epsilon n^{(7-\epsilon)/2}$ there for every fixed $\epsilon>0$. More generally on the range $1+J(n)+V(n)\le c n^{(1-\epsilon)/2}/2$, take $r=2(1+J(n)+V(n))$ to obtain
$$
             (1+J(n)+V(n))L(n)\ \gg_\epsilon\ n^{(7-\epsilon)/2}.
$$
The sharper bounds cover smaller sets of spacings than the original macroscopic budget of Paper V. They leave the distinction between a jump and a continuous downward turn unresolved for a general population.
