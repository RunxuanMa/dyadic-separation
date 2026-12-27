# Sharp concentration of sliding windows on a circle

A single pair of adjoining fractions determines the **entire** distribution that maximizes concentration at fixed mass. This gives a closed formula for the limiting score, for every primitive orbit and at every signed parameter. We also obtain the exact size law of the limiting drops. The passage to finite squares off the critical levels is in [RegularLevels](RegularLevels.md).

## 1. The distribution theorem

Let $0<z<1$ be irrational. On $\mathbb T=\mathbb R/\mathbb Z$ with Haar probability $dx$ take any nonnegative finite Borel measure $\rho$ of prescribed mass $r\ge0$. Write
$$
          V(x)=1+\rho((x,x+z])-rz,\qquad V\ge0\text{ a.e.}
$$
In particular $\int V=1$. Evenness under $x\mapsto-x$ is optional.

Use the following list of pairs on the lower side of $z$. Start with
$$
 (H,P)=(0,-1),\qquad(q,c)=(1,1).
$$
At each step define
$$
 \begin{gathered}
     (h,p)=(H+q,P+c),\quad L=c-qz,\quad
     \delta=hz-p,\quad \delta_0=Hz-P=\delta+L,\\
     A=1/\delta_0,\qquad B=1/\delta,\qquad
     r_0=HA,\qquad r_1=hB,\qquad D_r=r_1-r_0 .
 \end{gathered}                                                    \tag{1}
$$
Record this interval $[r_0,r_1]$. Replace $(H,P)$ by $(h,p)$ and $(q,c)$ by $(q,c)+\lfloor L/\delta\rfloor(h,p)$, then repeat. All the quantities in (1) are local to the step. In particular $B$ here denotes an inverse length on the circle.

Throughout, $Hc-Pq=Hp-hP=1$ and $0<L<\delta_0\le1$. These hold initially and the update preserves them by irrationality. Thus $p=\lfloor hz\rfloor$, $hL+q\delta=1$ and
$$
             D_r=AB,\qquad A=q+Lr_0,\quad B=q+Lr_1 .              \tag{2}
$$
The intervals cover $[0,\infty)$ consecutively since $h$ increases and $B>1$. The initial interval goes from $0$ to $1/z$.

**Theorem 1.** Select the interval containing $r$ and put $t=(r-r_0)/D_r$. Up to rearrangement, the most concentrated possible $V$ is
$$
      V_*=(1-t)A\,\mathbf1_{I_0}+tB\,\mathbf1_{I_1},
       \qquad I_1\subset I_0,\qquad |I_0|=1/A,\quad |I_1|=1/B.   \tag{3}
$$
Precisely, for all measurable $E$ of length $u$,
$$
        \int_E V\le (1-t)\min(1,Au)+t\min(1,Bu).                  \tag{4}
$$
One even measure attains the right sides simultaneously for suitably chosen sets of each length. In particular $V_*$ maximizes $\int\varphi(V)$ for every continuous convex $\varphi$ on $[0,B]$. The sharp variance is
$$
           \boxed{\quad \max \int(V-1)^2=A-1+(B-A)t^2 .\quad}    \tag{5}
$$
For $0<t<1$ equality in (5) holds precisely for mixtures $(1-t)\rho_0+t\rho_1$ of admissible endpoint measures of masses $r_0,r_1$ with binary windows $V_0=A\mathbf1_{I_0}$ and $V_1=B\mathbf1_{I_1}$ as in (3). For the equality statement the $I_i$ can be arbitrary measurable sets of the indicated lengths, nested up to null sets. If $\rho$ is even, both endpoint measures can be taken even. At an endpoint equality simply means that the corresponding window is binary.

## 2. Proof

### Two bounds on concentration

The sum of $q$ consecutive length-$z$ windows covers $c$ turns except for an arc of length $L$. Since each $V$ is nonnegative,
$$
                    0\le V\le q+Lr .                            \tag{6}
$$
This proves (4) at $u\le 1/B$ by (2), and the case $u\ge1/A$ follows by integration over the whole circle.

For the middle lengths it is essential to allow the mass to vary temporarily. On a fixed finite support the nonnegative weights satisfying $V\ge0$ form a compact polytope. The arcs avoiding the endpoints give finitely many inequalities. An unbounded sequence, normalized to total mass one, would give an atomic probability with constant window mass $z$. Its distributional derivative identity would make the probability invariant under translation by $z$, which is impossible on a nonempty finite support.

At any nonzero vertex let $b$ be the number of positive sites. Its mass and window have the form
$$
   d=\lfloor bz\rfloor,\qquad C=1/(bz-d),\qquad
                    R=bC,\qquad V\in\{0,C\}\ \text{a.e.}         \tag{7}
$$
Here $\gcd(b,d)=1$. We recall the reason from [PhaseFrontier §3](PhaseFrontier.md). On the positive sites one needs $b$ independent tight equations, whose subsets all have weight $Rz-1$. If this is zero all tight subsets are empty, so $b=1$. Otherwise the subsets are nonempty, proper consecutive segments in circular order, and none contains another strictly. Each first index occurs at most once, hence exactly once. The last indices in periodic lifts increase strictly with the first, so each subset has the same number $d$ of sites. The weights $d$ positions apart are equal and a common divisor greater than one would permit two-sided changes on residue classes preserving all tight sums and the total mass. Thus all weights are equal. Every window contains at least $d$ sites and at most $d+1$. Indeed if a window contained $d+2$ consecutive sites, a tight arc containing just the middle $d$ would have to fit strictly between the two outer sites at distance less than $z$. This proves (7) by taking means. The zero vertex has $R=0,C=1,V=1$.

**The gap between fractions.** If $r_0<R<r_1$, then $C<A$. For $H>0$, the fraction $d/b$ lies strictly between $P/H$ and $p/h$ because $R=1/(z-d/b)$. The determinant one identity gives
$$
                 (b,d)=i(H,P)+j(h,p),\qquad i,j\ge1
$$
with integral coefficients. Hence $bz-d\ge\delta_0+\delta$. For $H=0$ there are no nonzero vertices with $R<1/z$. This proves the assertion.

Now take $1/B<u<1/A$. For **every** vertex, with no mass restriction, we have
$$
 \int_E V\le \min(1,Cu)\le
            G_u(R):=Au+\frac{R-r_0}{D_r}(1-Au).                  \tag{8}
$$
Indeed for $R\le r_0$ use $C\le q+LR$ and $Lu>(1-Au)/D_r$. In the open middle interval use the gap between fractions. For $R\ge r_1$ use $G_u(R)\ge1$. The second inequality in (8) is strict except at the two endpoint masses. By linearity the bound by $G_u$ holds for every admissible finite measure. It gives (4) at the required mass.

Any admissible measure is a weak limit of admissible finite measures at the same mass. Convolve with a smooth approximate identity, mix in a proportion tending to zero of the uniform measure of the same mass and discretize each density so finely that the two cells at the ends of any window cost less than the positive slack. Window functions converge in $L^2$ by bounded convergence off the countable endpoint exceptions. This proves (4) in general.

### Realization and equality

Use $b=H$ or $h$ with its corresponding numerator $d=P$ or $p$, and $C=A$ or $B$. For $b>0$ put mass $C$ at each
$$
           (i-(b-1)/2)z+d/2\bmod1,\qquad 0\le i<b .
$$
The measure is even. Before projecting to the circle, the arcs of starts seeing the successive sites concatenate to an interval of length $bz=d+1/C$ centered at $-z/2+d/2$. After $d$ complete turns the remaining arc has center $-z/2$ modulo one. Thus the windows are binary and the two high arcs are nested. At $H=0$ use the zero measure with window identically one. This proves simultaneous sharpness after mixing.

For the convex assertion apply (4) to $\{V>w\}$ to obtain $\int(V-w)_+\le\int(V_*-w)_+$ for every $w$. Continuous convex functions are uniform limits of affine functions plus nonnegative combinations of these hinges, by piecewise linear interpolation. For the square integrate twice the hinge in $0\le w\le B$. Equality requires equality at every $w$ by continuity. The right derivative of the hinge integral is minus the measure of $\{V>w\}$, so the distributions then agree. Direct integration gives (5).

For $0<t<1$ choose any $u$ strictly between the two cutoffs in (8) and take a set $E$ of the largest values of $V$ of that length, splitting a level set if necessary. At equality its integral is $G_u(r)$. Decompose finite approximants into convex combinations of their polytope vertices. The mean deficit in (8) tends to zero. In fact outside the two endpoint masses the second inequality has a gap at least $c_u(1+R)$ for some $c_u>0$. For bounded $R$ this follows from (7), since $b\le R$ gives a finite list, and for large $R$ from the positive slope of $G_u$. The total coefficient and the weighted mass of all remaining vertices thus tend to zero. At the endpoint masses the coefficients tend to $1-t,t$. Taking the weak limits of the respective normalized mixtures gives
$$
                  \rho=(1-t)\rho_0+t\rho_1 .
$$
These limits are admissible by convergence of the window functions. For even $\rho$ one may symmetrize the decomposition.

For any such decomposition, by (6) and the mean one identities,
$$
          \int V_0^2\le A,\quad \int V_1^2\le B,\quad
                            \int V_0V_1\le A .
$$
All three bounds must be equalities in (5), forcing the two binary distributions and the nesting of their high sets. The converse follows by integration. At the endpoints the assertion follows from (6) alone. This completes the proof. $\square$

## 3. The whole signed score profile

Let $\theta>0$. Use $\mu=\theta\int(V-1)^2-r$ as in [AllLevels](AllLevels.md), and $R(m)=\max_{\mu\ge m}r$ with even measures. For clarity assume $\theta L\ne1$ at every step, as holds on all primitive Pell orbits. Set
$$
 m_0=\theta(A-1)-r_0,\qquad m_1=\theta(B-1)-r_1,\qquad
                  w=\theta L .
$$
The largest parameter at mass $r=r_0+D_r t$ is precisely
$$
              \mathcal M(r)=m_0+D_r(wt^2-t).                     \tag{9}
$$
The joins are continuous. The $L$'s decrease weakly to zero since the update only subtracts nonnegative multiples of $\delta$ and $hL\le1$. Endpoint values increase until the first step with $w<1$, then decrease strictly to $-\infty$. The maximum parameter is $m_0$ at that first decreasing step, with unique maximizing mass $r_0$. Indeed (9) is convex within each step. In particular this argument covers a maximum at zero.

**Corollary 2.** On every decreasing step, for $m_1<m\le m_0$ one has
$$
  R(m)=r_0+\frac{2(m_0-m)}
                   {1+\sqrt{1-4w(m_0-m)/D_r}},\qquad R(m_1)=r_1 . \tag{10}
$$
The right drop at $m_1$ is
$$
              \boxed{\quad R(m_1)-R(m_1+)=
                              AB(2-1/w)_+ .\quad}                \tag{11}
$$
In particular the rules recover the signed drop test of AllLevels and add the entire graph between the drops.

**Proof.** No later step reaches a level strictly greater than $m_1$. The decreasing root in (9) is (10). The two roots at $m=m_1$ are $1$ and $1/w-1$, so the difference in (11) follows on taking a right limit. The rule uses no selection among configurations of equal score. $\square$

For a primitive orbit, use $s=\sqrt3$, $D=3y^2-x^2$, $z$ from AllLevels, $\theta=D/(4s)$, $c_D=Ds/128$ and $P_*=-\min\Phi$. By [TwoAtoms §2](TwoAtoms.md), on compact intervals strictly inside the feasible range avoiding the drops, the actual optimal gains over the complete grid converge uniformly to $c_D P_* R(m)$. Pointwise convergence there suffices by monotonicity and continuity. At a drop the two **iterated** one-sided limits in the scaled variable $m$ have difference $c_D P_* AB(2-1/w)$. For instance the values of $R(m_1+)$ are as follows, rounded for orientation.
$$
\begin{array}{c|c|r|r}
  (x,y)&D& h& R(m_1+)\\ \hline
  (1,2)&11&2&6.180538\\
  (-2,3)&23&2&2.051429\\
  (-2,3)&23&4&21.603781\\
  (3,4)&39&4&4.293397\\
  (-1,4)&47&4&7.353380\\
  (-1,4)&47&7&49.121453\\
  (19,12)&71&12&231.845682
\end{array}
$$
The first two agree with [TwoAtoms](TwoAtoms.md), and the fourth with [LowPeak](LowPeak.md). In particular the specialized window variance bounds used in those arguments now follow from a common theorem. The distinction between an iterated limit and the size of an individual finite jump is essential. For parameter 39 the loss splits among many jumps, as proved in [WholePeak](WholePeak.md).

## 4. Distribution of relative loss

Count primitive orbits by $0<D\le Y$, retaining those giving a signed drop. Discarding $D\le47$ for this distribution changes the proportions by $o(1)$. Every remaining retained orbit has one drop by [AllLevels §2](AllLevels.md). Define its relative loss
$$
               W=\frac{R(m_1)-R(m_1+)}{R(m_1)} .
$$
It is the fraction lost of the limiting **gain** over the reference grid. Put
$$
                e_0=3-s,\qquad a_*=\frac{2s}{2+s}.
$$

**Theorem 3.** As $Y\to\infty$, $W$ has limiting density
$$
                  \frac{\mathbf1_{0<u<a_*}}{(2a_*-u)\log 2}\,du  \tag{12}
$$
independently of $D/Y$, which tends to the uniform law on $[0,1]$. In particular the limiting median and mean are
$$
       a_*(2-\sqrt2)=.54372886\ldots,\qquad
       a_*(2-1/\log2)=.51729226\ldots .
$$
The same law holds on restricting the ordinary representative to any prescribed primitive residue pair modulo a fixed integer. At a fixed positive cutoff for $W$ below $a_*$, the fraction of **all** primitive orbits with a drop exceeding the cutoff $u$ tends to $\log(2-u/a_*)/\log(2+s)$.

**Proof.** Use the representative $(b,h)$ from AllLevels (5), $E=sh-b\in(e_0,2e_0)$. Then
$$
 \delta=1/(b+sh),\quad L=(1+s)\delta,\quad
 A=B/(2+s),\quad w=E/(2e_0).
$$
From (11) we obtain
$$
              W=\frac{A}{h}(2-2e_0/E)
               =\left(a_*-\frac{E}{(2+s)h}\right)(2-2e_0/E).
$$
The difference from $a_*(2-2e_0/E)$ tends uniformly to zero as $h$ grows. Only finitely many orbits have a bounded $h$. By AllLevels Theorem 3 the limiting law of $E$ has density $1/(E\log2)$, with the stated independence and residue restrictions. The change of variables gives (12). Integrating the density and using the proportion $\log2/\log(2+s)$ from AllLevels gives the other claims. $\square$

A related joint law includes the location of the drop. Specifically the pair
$$
       \left(\frac{m_1}{D^2},\
             \frac{c_D P_*[R(m_1)-R(m_1+)]}{D^3}\right)
$$
converges in distribution to
$$
     \left(\frac{E-2}{4s E^2},\
       \frac{sP_*}{128(2+s)E^2}(2-2e_0/E)\right)
$$
for the same random variable $E$. Indeed $B=D/E$ and $h=(D/E+E)/(2s)$. Thus the location and the relative loss have a common arithmetic origin.

These statements count orbits in the limiting problem. They give neither an estimate of the natural density of $\{n:J(n)>0\}$ nor an upper bound on the continuous part of the loss in a shrinking interval.

## 5. Related methods and checks

The finite supports use the circular consecutive-ones property. For related covering problems see G. R. Argiroffo and S. M. Bianchi, [On the set covering polyhedron of circulant matrices](https://doi.org/10.1016/j.disopt.2008.11.001), 2009. The inequalities here have a variable total mass in the right side and arbitrary positions on a circle. We gave the needed vertex argument explicitly. The passage from the concentration curve to convex functionals is the usual majorization principle, proved directly in §2.

[window_order.py](../../scripts/peak_paths/window_order.py) independently enumerates tight subsets on small finite supports, checks the concentration inequalities at the breakpoints, and verifies the nested realization and the numerical table. The proof of Theorem 1 is analytic and holds at arbitrary irrational lengths.
