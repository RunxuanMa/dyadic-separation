# When a corner lowers the high score below its competitor

We classify the limiting drops of [CycleCounts](CycleCounts.md) by what happens at the **explicit finite** spacing in [CornerScale](CornerScale.md). We also prove a jump exclusion on a one-sided neighborhood enlarged slightly to the other side. There are infinitely many distinct orbit parameters with this exclusion, including two thin quadratic families.

## 1. Classification

Use $s=\sqrt3$, $\lambda=2+s$, $e_0=3-s$ and the notation of CornerScale, in particular $g,d,h,H=gh,D=g^2d,b,m_*',r_*,r_-$ and $t_k(\tau)$. Write $t(m)=(1+mB/N)/\ell$ and $t^0=t_k(0)$. In the comparison at $t^0$ the two limiting scores relative to the reference $X$ are
$$
             C_- = c_Dg P_*r_-,\qquad
             C_+ = c_D A_*[(H-b)P_*-b\Phi(0,0)] .
$$
They are **always different**. For $b=0$ the high class wins, $C_+>C_-$. For $b>0$ put
$$
       \chi=\frac{H(r_*-r_-)}{b r_*},\qquad
              \mathcal C=1+\frac{\Phi(0,0)}{P_*}.
$$
Then $C_+-C_-=c_D A_* bP_*(\chi-\mathcal C)$. We call a level low here if $C_+<C_-$. This refers to the branch selected at $t^0$.

**Theorem 1.** The low levels are exactly the following.

* Among ordinary levels in CycleCounts (1), write $B_0+sH$ for the representative in that strip, using $B_0$ to distinguish the integer from the small grid parameter $B$. Take
$$
           R=H+1,\qquad S_0=B_0+3,\qquad F=3R^2-S_0^2 .
$$
Include all levels with $F=2$ or $3$ and $b>0$. Also include $(H,B_0)=(5,7),(6,8),(8,12)$.
* Among the additional levels of [AllLevels Theorem 2](AllLevels.md), include every odd order. Among the additional levels of CycleCounts (2) include every entry except the two with $g=5$.

On every low level there are constants $\tau_0,\eta>0$ such that on the interval
$$
                     [\,t_k(\tau_0),\,t(m_*'+\eta)\,]             \tag{1}
$$
for **every sufficiently large term** there are no true jumps, and $F_n$ has a common Lipschitz bound in the coordinate $m$. In particular $t^0$ itself is a continuity point. The interval extends a distance asymptotic to $gD\tau_0/(48k^6)$ to its left. On every other level $F_n(t^0)-S(X)\to C_+>C_-$, and every optimizer there has limiting mass $r_*$ and exactly $b$ fixed sites.

The strict inequality in this last case compares with the low competitor. It does not bound the best strictly feasible **high** competitor. Conversely (1) does not cover all spacings approaching the level from below, as is clear already from (2) of CornerScale.

**Counting.** Conditional on an ordinary limiting drop, as the orbit cutoff $D\le Y$ grows, the limiting proportions for $b=0,1,2$ are $1/4,1/2,1/4$, respectively. The number of low levels up to $Y$ is
$$
                       \frac{3\log Y}{2\log\lambda}+O(1).           \tag{2}
$$
In particular almost all ordinary limiting drops retain a strictly higher score at the reference than the low competitor. The count is over levels by orbit, before passing to any distribution of genuine finite jumps.

### Proof of the classification and count

We use the strict bounds
$$
                      2.64<\mathcal C<2.9282                       \tag{3}
$$
proved in §3. At an ordinary level put $E=sH-B_0\in(e_0,2e_0)$. Formula (4) and the expressions following (8) of CycleCounts give, for $b>0$,
$$
     \chi=\frac{2(B_0+sH)}{b\lambda}\frac{E-e_0}{E}
         =\frac{2F}{b\lambda E}\left(1-\frac{3+s}{S_0+sR}\right).
                                                                    \tag{4}
$$
In particular $F>0$, and $F=2,3$ give $\chi<2.64$ since $\lambda e_0=3+s$.

For $b=1$, $R$ is even and $F$ is $0,3\bmod 4$. Also $F$ is never $1\bmod 3$. Thus apart from $3$ we need $F\ge8$. For $b=2$, $R,S_0$ are odd so $F=2\bmod8$, and apart from $2$ we need $F\ge18$. For $H\ge100$ let $f=8$ or $18$ respectively. For $F\ge f$ we obtain
$$
    \chi\ \ge\
     \frac{2(2sH-2e_0)}{b\lambda}\frac{f}{2s(H+1)e_0+f}>3,
$$
by $E-e_0=F/(S_0+sR)\ge f/(2sR)$. The displayed bound increases with $H$ and the inequality at $100$ follows by squaring.

The remaining integer arithmetic is reproduced in [corner_test.py](../../scripts/peak_paths/corner_test.py). For $1\le H<100$ run through $H<B_0\le2H$ in the strip, using (4). The cases below $2.64$ with $b>0$ have $(H,B_0,F)$ equal to
$$
  (5,7,8),\ (6,8,26),\ (8,12,18),\ (10,16,2),\ (25,42,3),\ (40,68,2).
$$
All others with $b>0$ exceed $2.9282$. The close case is $(21,35,8)$, giving $4s-4=2.92820323\ldots$.

For additional levels with $b>0$ excluding the even first steps, use
$$
        \chi=\frac{g}{b(\delta+L)}(2-1/(\theta L)).
$$
This gives the two strict sides in (3) as stated. At $g=2,d=3,h=1$ use $u=z/2$, $\chi=2-1/(\theta(1-u))<2.64$. At $g=4,d=2,h=1$ we have $H/b=2$ so $\chi\le2$. Thus all comparisons are strict. CornerScale Theorem 1 and its upper bound by mass class prove the assertion on winners. In particular an additional fixed site would strictly lower the high bound at $\tau=0$.

For the proportions use uniform residues of $(B_0,H)$ in CycleCounts (8). Odd $H$ gives $b=1$, even $H$ and odd $B_0$ give zero, and both even give two. For (2), all positive $S_0+sR$ of norm parameter $2,3$ with $R>0$ are respectively $(1+s)\lambda^j$ and $s\lambda^j$ with integral $j$. To see this reduce by the unit to $-R<S_0\le R$, so $2R^2\le F$ and $R=1$. For $F=2$ both labels are odd. For $F=3$ the parities exchange with each multiplication by $\lambda$ and only even $R$ give $b>0$. All sufficiently large positive exponents give ordinary levels because $E=e_0+F/(S_0+sR)$ and $B_0>H$. Their cutoff variable is $D=(B_0+sH)E\asymp\lambda^j$. Uniqueness in the ordinary strip prevents duplicate orbits. This proves (2).

## 2. Finite exclusion

It suffices to consider any sequence of optimizers whose spacings have $m\to m_*'$ and $t\ge t_k(\tau_0)$. By the strict comparison choose $\tau_0>0$ so small that the high bound in (2) of CornerScale at $\tau_0$ is still below $C_-$. A lower gain limit at least $C_-$ follows by testing fixed parameters decreasing to $m_*'$ from above at continuity points. Every optimizer in the sequence is also feasible at $t_k(\tau_0)$, so the high mass is impossible by the upper bound proof there. By (8)–(9) of [CycleGrids](CycleGrids.md) and the strict gap between the two roots, the limiting mass is exactly $r_-$, the actual parameter tends to $m_*'$ and the primitive maximizes the variance at that mass. Indeed the score bound is $c_DgP_*r$, and $\mathcal M_g(r_-)=m_*'$.

For an ordinary quadratic (3) of CycleCounts, $r_-$ corresponds to the interior root $\tau=1/w-1$ with $2w\tau-1=1-2w<0$. Thus the argument in CycleGrids §6 using Proposition 3 of CycleWindows gives the strict direction (11) there. This includes the first step for odd $g$. For even $g=2,d=3,h=1$ the first step is a single quadratic $\theta u(1-u)r^2-r$, and the smaller root is positive with negative derivative. Use the zero primitive in (11).

For $g=4,d=2,h=1$ put $l=2$, $u=(s-1)/4$, $v=u+1/2$. Here $r_-=lR$ and $R$ is the smaller root
$$
          \theta v(1-v)R^2-R=\frac{\theta(1-u)-1}{u},
                       \qquad .33<R<.34 .
$$
This follows from the first-interval test of CycleCounts, or by inserting $.33,.34$ as in corner_test.py. For clarity, the expression on the left has negative derivative there, and on the rest of the first interval up to $1/u$ the only other crossing is the final endpoint. This follows from the quadratic pieces (4) of CycleWindows and the absence of an interior local maximum as proved in CycleCounts. Equality in the half-turn bound of CycleWindows §2 gives, for almost every start on layer zero, exactly one positive summand among the $l$ values of $V$ in the half turn. Indeed their sum is $lW$, with
$$
                      W\ge1-Rv>.76
$$
by the lift bound $G(t+u)-F(t)\ge-1/2$ in CycleWindows Lemma 2. The active step cannot change with the start. On each layer the oscillation of $V$ is at most $r_-$, since its distributional derivative is a difference of two positive measures of that mass. But the change would require an oscillation at least $l\cdot .76>r_-$. The other half is determined by reflection. Averaging the primitive on each separate layer now gives an odd primitive $f'$ at mass zero with $V'=l$ on the two active layers and zero elsewhere. Hence
$$
      \langle (V-1)(V-V')\rangle=l v(1-v)R^2 .
$$
Consequently the left side of CycleGrids (11) before regularization is $1-2\theta v(1-v)R>0$. Mixing in a small amount of the zero primitive gives the required margin on $V'$.

In each case (12) of CycleGrids and the velocity estimates there give a uniform positive increase in parameter at uniformly bounded score cost on any such sequence, unless the optimizer is already feasible immediately to the right. The same compactness argument gives some fixed $\eta>0$ and uniform bounds throughout (1). Otherwise use $\eta\downarrow0$ and deteriorating bounds to produce a violating sequence with $m\to m_*'$. This uses $t_k(\tau_0)\to t^0$ in the parameter coordinate, and the entire interval is internal for small $\eta$ by the limiting packing theorem. The right continuity and semialgebraic piece argument of CycleGrids §6 proves the Lipschitz assertion. This proves Theorem 1. $\square$

## 3. The corner threshold by integer arithmetic

This section proves (3). The replay [corner_constant.py](../../scripts/peak_paths/corner_constant.py) uses only Python integers and rational numbers until printing. The two evaluation points are $O=(0,0)$ and $Z=(512,479)/1000$. We bound $\Phi(O)$ from below and $\Phi(O)+1.9282\Phi(Z)$ from above. Since $P_*<.4$ by [VacancyScore (7)](../square/VacancyScore.md) and $P_*\ge-\Phi(Z)$ this suffices.

### Pure terms

Write $S=10^{15}$ for the arithmetic unit denominator. Use the pure terms of VacancyScore §5. Here
$$
  \begin{aligned}
    A(x)&=J(x)+J(1-x),\\
    J(x)&=\frac{(3-2x^2)x\sqrt{1+x^2}+\operatorname{arsinh}x
                  +4x^3\operatorname{arsinh}(1/x)+2x^4}{12},
                       \qquad J(0)=0,\\
    \bar A&=(\sqrt2+2+5\operatorname{arsinh}1)/15 .
  \end{aligned}
$$
Indeed differentiation gives $J'(x)=2\int_0^1(1-y)\sqrt{x^2+y^2}\,dy$, and integrating $2J$ on the unit interval gives the displayed mean. Use integer square roots rounded down to units of $1/S$. For each inverse hyperbolic sine argument $x\in[0,3]$ use $2\operatorname{arctanh}(x/(1+\sqrt{1+x^2}))$. The computed argument is below $.73$ and its error is at most $3/S$. The first 60 positive terms of the series rounded down individually before doubling give error at most $120/S$ in addition to a tail bounded by $2(.73)^{121}/(121(1-.73^2))<1/S$ and argument error at most $14/S$. Thus $10000/S$ covers all errors in either pure expression, including the rounding of the result.

### Mixed coefficients

Use the integrals $I_{mn}$ of VacancyScore (17). For $m,n\le K=80$ split the unit square into two triangles, writing $x=r,y=rt$ on one. Integration in $r$ gives
$$
 I_{mn}=I^\triangle(m,n)+I^\triangle(n,m),\qquad
 I^\triangle(m,n)=\int_0^1\frac{t}{(1+t^2)^{3/2}}
     \left(1-\frac{m^2}{m^2-n^2t^2}\frac{\sin(2\pi nt)}{2\pi nt}\right)dt .
$$
At $nt=m$ the subtracted expression is $-1/2$. At $t=0$ the integrand is zero. Use Simpson's rule with $N=32(n+2)$ equal subintervals. The fourth derivative of the integrand is bounded by $2(8+2\pi n)^4$. In fact the bracket before integration in $r$ is
$(1-\cos(2\pi mr))(1-\cos(2\pi nrt))$ with $0\le r\le1$, so after integration its derivatives of orders $j\le4$ are bounded by $2(2\pi n)^j$. For the other factor use $(1+t^2)^{-3/2}=(1+it)^{-3/2}(1-it)^{-3/2}$. The product rule bounds the derivatives by the rising factorial $(3)_j$, and those after multiplying by $t$ by $8^j$ for $0\le j\le4$. Thus the total Simpson error for two triangles is at most $4(2\pi/32)^4/180<.000034$.

The integer approximations to $\sqrt3,\pi$ are within $1/S$, by squaring and the Machin formula. As in VacancyScore §5, cosines of rational turns have error at most $100/S$ by the Taylor polynomial through degree 30 and range reduction. Use a quarter turn shift for sine. At $t=j/N$, $j>0$, $nj\ne mN$, the multiplier of sine is bounded by $N$. Indeed for $nj\le mN/2$ the rational correction factor is at most $4/3$, and otherwise $|mN-nj|\ge1$ bounds that factor by $mN$. The absolute value of the exact subtracted expression is at most one by the formula before integration. The factor $t/(1+t^2)^{3/2}$ is computed within $10/S$ by using the scaled square root of $N^2+j^2$ before cubing. The positive weights of Simpson's rule sum to one. Since $N\le2624$, the total integral error is below $.000035$ as used in the replay.

When $M=\max(m,n)>80$, use $2-\sqrt2$ in place of $I_{mn}$ with error at most
$$
                        .027+\frac{.051}{\min(m,n)^2}.
$$
In fact discarding the higher frequency cosine costs at most $2(1+\log(7M))/(7M)$ by VacancyScore §5, decreasing and less than $.026$ at $81$ (use $\log 567<6.35$). The remaining cosine at frequency $l=\min(m,n)$ integrates against $1-t/\sqrt{1+t^2}$. Two integrations by parts bound its integral by $2/(2\pi l)^2$, using the monotone derivative. These bounds allow also for the square root and the rounding in this error estimate.

For each mixed pair in the replay the two multipliers of $I_{mn}$ in (17) are rounded down to units of $1/S$ after replacing $\sqrt3,\pi$ by the indicated approximations. Each has error below $2/S$. Indeed $|m^2-n^2|/(mn)^2\le1$, $mn\ge1$, $|m^2-3n^2|\ge1$, and $2/\pi^4<.021$. The absolute value of each multiplier is at most $.046$ and $|I_{mn}|\le4(2-\sqrt2)<2.35$. The integral error times the absolute sum of the rounded multipliers, plus $100/S$ per pair, therefore covers the two multiplier errors, the cosine errors at $Z$, and the final roundings of the two terms and the error sum.

### Tail

Let $A_0=1024,L_0=8192$. The replay includes all pairs with $\min(m,n)\le K,\max(m,n)\le L_0$ and all pairs with $n<m<3n,\ n\le A_0$. For $\max(m,n)>K$, the absolute sum of the two mixed contributions is at most $.008$ times
$$
              \frac{4\max(|m^2-n^2|,2mn/s)}{m^2 n^2 |m^2-3n^2|},
$$
by VacancyScore §5. Outside $n<m<3n$ the fraction is at most $6/(m^2n^2)$, giving a remaining sum before the $.008$ factor at most $6/K^2+24/L_0$. Inside that region the fraction is at most $5/(n^2|m^2-3n^2|)$. Use integrality for the nearest integer to $sn$, then distance at least $j/2$ for the $j$-th remaining integer and $m+sn>2n$. The sum for fixed $n>A_0$ is at most $5(1+(1+\log(2n))/n)/n^2<6/n^2$. This gives the remaining $6/A_0$ before multiplication.

With these errors the two computed values are within $.000150$ of the respective actual values. The integer tests give
$$
       \Phi(O)>.656,\qquad \Phi(Z)<-.34,\qquad
                         \Phi(O)+1.9282\Phi(Z)<0 .
$$
This proves (3). All printed decimal values in the scripts are informational.
