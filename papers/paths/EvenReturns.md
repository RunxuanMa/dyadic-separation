# The same return map at every primitive even ordinary level

We use the ordinary strip of [AllLevels](AllLevels.md), without a bound on the order. A discrete horizontal shift has a score cost which is not given by differentiating the continuous potential. After inducing on the admissible interval of a **single** site, we find the same rotation, the same piecewise affine summand and a quadratic correction with a bounded coefficient. This gives a uniform restriction on the phases of **all** packings within a small multiple of $1/k$ of the optimum at the reference spacing. For the application to an infinite family see [ThinPressure](ThinPressure.md).

## 1. Statement

Fix $s=\sqrt3$, $\lambda=2+s$. Take
$$
  h\ge4\text{ even},\qquad b>h,\quad \gcd(b,h)=1,\quad
                     3-s<sh-b<6-2s .
$$
The notation for the square and the ordinary step is as follows.
$$
 \begin{gathered}
 M+sk=(b+sh)\lambda^j,\quad n=(M+1)(k+1)/2,\quad j\to+\infty,\\
 D=3h^2-b^2,\quad \theta=D/(4s),\quad q=b-h,\quad
 1\le p<h,\quad hc-qp=1,\quad l=1+s,\\
 e=1/(b+sh),\quad z=(p+e)/h,\quad c-qz=le,\quad
 A_*=1/e,\quad r=h/2 .
 \end{gathered}                                                    \tag{1}
$$
Here $q,p$ are odd. Both parities of $k$ are allowed. Use the coprime grid and steps $N=2Mk$, $P=1,Q=T=Z-1$ and $\ell,v,B$ of [CycleGrids §2](CycleGrids.md). In particular $Z$ is even, $Z\equiv2\bmod 2M$, $Z\equiv0\bmod 2k$, $T/N=z+O(N^{-2})$. Write $X$ for the complete grid, $u,A,\xi$ for [CornerScale (6)](CornerScale.md), $t^0=u/\ell$ and
$$
      c_1=(2-2/s)\int_{[0,1]^2}\frac{x}{\sqrt{x^2+y^2}}\,dx\,dy>0.
$$

**Theorem 1.** At spacings at least $t^0$, consider any sequence of packings $Y$ satisfying
$$
       \limsup k\,[F_n(t^0)-S(Y)]\le D A_* c_1/640 .              \tag{2}
$$
After square symmetry and extraction, the $h$ mass centers have no fixed sites under reflection. Number them in successor order so that reflection pairs $i,-1-i$. In phase coordinates their limits have the form
$$
   X_i=(i+1/2)z-e S_i,\qquad S_{i+h}=S_i+1,\quad S_{-1-i}=-S_i ,
                                                                    \tag{3}
$$
up to a common half-period. The first half satisfies
$$
                 .32<2S_0\le2S_1\le\cdots\le2S_{r-1}<.68 .        \tag{4}
$$
In particular the two high lengths at the ends of this half are **both** greater than $.32e$. There is no assertion that the intervening lengths are positive.

## 2. Cost of a placement

At this ordinary level the scaled mass has the gap of AllLevels Theorem 1. The explicit spacing has limiting parameter $\theta(A_*-1)-h A_*$ and is strictly interior for large $j$. By CornerScale Theorem 1 the score gain at $t^0$ tends to $c_D h A_* P_*$, with $c_D=Ds/128$, $P_*=-\min\Phi$. The global reduction of CycleGrids and the mass gap force limiting mass $hA_*$ in (2), hence [StrictLinks (1)](StrictLinks.md) and the moment bounds there apply, even at equality of spacings. All physical median positions tend to minimizers of $\Phi$, away from the walls by [InfiniteJumps §2.1](../square/InfiniteJumps.md). Thus no median can be fixed by reflection to bounded error. Reflection reverses the successor cycle and has no fixed vertex, so we may number as stated. The reflected median of index $m$ is $-1-m$ up to bounded errors, by the moment bound. In the following calculation one may choose the reflected medians exactly, changing any of the others by bounded amounts.

Use the zero-mean discrete score primitive $P_m$ of [FourOrbits §§2,4](FourOrbits.md), with the present grid and $\xi$. Distinguish the subscripted primitive from the unsubscripted step. We have
$$
      P_{-1-m}=P_m=P_{m+N/2},\qquad P_m/\ell=\Phi(\pi(m))+o(1),
           \qquad \pi(m)=(m/M,m/k)\bmod 2 .
$$
Indeed the proof there uses only coprimality, opposite parities, an irrational limiting phase step, $M/k=s+O(k^{-2})$ and $\xi-1/(2h_0)=O(B)$, where $h_0=\ell/k$. The same argument as for (3)–(4) there gives
$$
      S(Y)-S(X)\le-\frac{nB}{4\ell}\left(2A\sum_{i=0}^{r-1}P_{m_i}
                              +o(1)\right),
          \qquad \frac{k nB}{4\ell}\to\frac D{64},                 \tag{5}
$$
where $m_i$ are medians. More explicitly the linear score is bounded above by the sum over masses, with nonpositive normal contribution and $O(k^{-2})$ Taylor error. The negative and total-mass errors cost $O(k/N)$ in the primitive sum. Within $\eta k$ steps of a median each primitive increment is $o(1)+O(\omega(\eta))$, $\omega(\eta)\to0$, by the interior gradient formula at a minimizer. Farther away the positive mass is $O(1/(\eta k))$ and the primitive cannot be smaller than the median value by more than $o(k)$. Use the bounded first moments and then send $\eta$ to zero. This also shows that bounded diagonal shifts at such positions cost $o(1)$.

Here is the placement freedom in (5). On the first half let $x_i$ be determined by
$$
           (2m_i+1)/N=(2i+1)Z/N-e x_i \pmod {2}.                  \tag{6}
$$
A common extra 1 on the right can be removed by the half-period symmetry. Use the lifts given by the consecutive displacements. Then
$$
       -O(1/N)\le x_0,\qquad x_{i+1}\ge x_i-O(1/N),\qquad
                          x_{r-1}\le1+O(1/N).
$$
Indeed the first and last advances across the symmetry axes are $2m_0+1$ and $pN-2m_{r-1}-1$ in the corresponding lifts, and all advances are at most $T+O(1)$ by StrictLinks. This gives (3) with $2S_i=\lim x_i$.

Conversely take any $r$ indices satisfying these bounds with any fixed constants and tending physically to minimizers. Bounded diagonal shifts suffice to put them strictly in order, with $x_0$, the successive differences and $1-x_{r-1}$ all at least $10/(Ne)$: first clamp them to an interval trimmed by $20r/(Ne)$ at both ends and then enforce successive spacings of $12/(Ne)$ from the left, rounding in the lattice (6). With the reflected copies this makes every advance shorter than $T$ and keeps their sum $pN$. The signed intervals of CornerScale §3 have positive lengths, with complementary margins bounded below as fractions of $N$ by (3) and the gap formula in AllLevels (4). Thus placing mass $A$ at these indices gives a packing at $t^0$ with zero wall retreats. Formula (5) holds with equality to the given error for it. In particular no such change may save more than $c_1/20+o(1)$ in the first-half primitive sum, by (2) and (5).

## 3. The horizontal summand and the possible linear term

Write $f(a)=\{a\}-1/2$ with braces for fractional part and set
$$
        v_0(a)=f(a)+2f(a+z)+f(a+2z).
$$
At a median and every fixed horizontal shift, with $a=(2m+1)/N$, we have
$$
 \frac{P_{m+Z}+P_{m-Z}-2P_m}{c_1}
                =v_0(a)-v_0(a-2z)+o(1).                         \tag{7}
$$
Indeed the unreversed staircase in FourOrbits §4 is
$8z-C_z(a/2)-2C_{z/2}(a/2)$, with overlapping translates counted, exactly the indicated difference. The proof with the two included corners and two excluded corners there gives it for the present $Z/N\to z$ without any bound on the size of $z$. None of the relevant breakpoints can cost an ambiguity. A median or a bounded horizontal shift is at index distance $\gg k$ from every fixed $(u'+2v' Z/N)N/4$, $u',v'$ integers, since $Z/2$ is a multiple of $k$ and is 1 modulo $M$, and $N/4$ is a multiple of at least one of $M,k$. Proximity would place a coordinate on a wall. In particular one can replace $Z/N$ by $z$ in all fixed tests of this type with the same result. This observation applies to (6), to endpoints $x=0,1$ and to their translates used below. When a limit is at a break we take the actual side before passing to the limit.

For each median put
$$
                  w_m=(P_{m+Z}-P_m)/c_1-v_0(a).
$$
For every fixed integer $d$ equation (7) gives
$$
   (P_{m+dZ}-P_m)/c_1=d\,w_m+\sum_{j=0}^{d-1}v_0(a+2jz)+o(1),    \tag{8}
$$
with oriented sums for $d<0$. In fact $w_m=o(1)$ at every median in (2).

To see this, start with a median minimizing the primitive among the first half. For each required position of a new list take a bounded horizontal translate of this one median, aiming in (6) at strictly increasing interior targets, with small fixed tolerances. We can require all shifts positive, or all negative, by irrationality, with a uniform bound on their absolute sizes for the chosen tolerances by compactness. Choose their sign opposite to $w_m$. The terms other than $d\,w_m$ in (8) are bounded. Section 2 now gives both $w_m=O(1)$ there and an $O(1)$ spread of the first-half primitive values. Repeat with any median as the source, requiring every shift to have absolute size between $R$ and $R+C$ for arbitrary fixed $R$, with $C$ independent of $R$. The oriented sums of $v_0$ are $o(R)$ uniformly in the starting angle, by equidistribution and zero mean. The same comparison bounds $\limsup |w_m|$ by $(o(R)+O(1))/R$. Let $R$ tend to infinity.

## 4. Inducing on one interval

For a position $i$ let $a_i(x)=(2i+1)z-e x\bmod1$, $0<x<1$. Put
$$
 d_0=2-s,\qquad \rho=1-2d_0,\qquad
 H_i(x)=he x^2-(2+4i)e x .
$$
The rotation $a\mapsto a+2z$ induced on $a_0((0,1))$ sends $x$ to $y=\{x+\rho\}$. Its number of steps is
$$
            J(x)=\begin{cases}q+5h/2&x<2d_0,\\ q+3h&x>2d_0.\end{cases}
$$
In fact a return with $2jz$ within $e$ of an integer $w$ has
$(2j,w)=u'(q,c)+v'(h,p)$, where $u'$ is even and $|v'-l u'|<1$. For $j>0$ necessarily $u'\ge2$. At $u'=2$ the two possibilities give exactly the returns above, one on each piece. Larger $u'$ give longer times.

The induced sum starting at any position $i$ is
$$
 \begin{split}
   \sum_{j=0}^{J(x)-1} v_0(a_i(x)+2jz)
      &=F(x)+H_i(y)-H_i(x),\\
 F(x)&=4d_0-1-4x+2\mathbf1_{x>d_0}+\mathbf1_{x>2d_0}.            \tag{9}
 \end{split}
$$
We give the computation. For $i=0$ the left side is the sum of $f(mz-e x)$, $1\le m\le2J+1$, with weights 2 except for weight 1 at each end. Subtracting $H_0(y)-H_0(x)$ leaves slope $-4$ by $e(q+hl)=1$. For a break within a piece one needs $mz$ strictly between an integer and that integer plus $e$. The same determinant calculation now allows $u'=1,2$ and gives $m=q+3h,2q+6h$, respectively. Only the former gives an interior break, a jump of 2 at $d_0$. At $2d_0$ the extra $h/2$ terms start just past $x=1$ in the return coordinate. With $f(0^-)=1/2$ their sum tends to
$$
       2\sum_{m=1}^h f(mz-e-0^+)+ f((h+1)z-e)-f(z-e)
                       =1-(h-2)e .
$$
Here $mp\bmod h$, $1\le m<h$, permutes the nonzero residues and $e<1/h$. The jump of $H_0(y)$ is $-(h-2)e$, leaving 1. The integral of the induced sum is zero: the iterates up to first return partition the circle up to endpoints by irrationality, and the original mean is zero. This determines the constant. Finally going from 0 to $i$ changes the sum by the difference at $y,x$ of the first $i$ terms. Those terms have total slope $-4ie$ with no break since $2i+1<h$. This proves (9). All formulas work as one-sided statements, so bounded iterates may be applied in (8) with $o(1)$ error, using the breakpoint observation after (7).

## 5. A strict improvement outside the middle

For $0<x\le .32$ use respectively $-1,1,-2$ iterates of (9) on
$$
                   (0,.1),\qquad [.1,.25),\qquad [.25,.32].
$$
In each case $y>x$. The total is less than $-.12$. For explicit checks use $he<.34$ and discard the negative linear part of $H_i(y)-H_i(x)$. The three resulting bounds, with $R=2d_0$, are
$$
 \begin{array}{ll}
  -F(x+R)+.34((x+R)^2-x^2),\\
  F(x)+.34((x+1-R)^2-x^2),\\
  -F(x+R)-F(x+2R-1)+.34((x+2R-1)^2-x^2).
 \end{array}
$$
Their maxima are at $.1,.1,.32$ respectively, giving the claim by $1.73205<s<1.73206$. In the last row $x+2R-1>d_0$. For $x\ge.68$ use $x\mapsto1-x$, $i\mapsto r-1-i$, reversing the returns. Indeed $a_{r-1-i}(1-x)=-a_i(x)\bmod 1$, and $v_0(-a-2z)=-v_0(a)$ off the breaks. The strict margins apply also for sequences tending to the endpoints of the indicated ranges.

The changed $x$ may have passed other entries. Sort all $x$ again before using the comparison of §2. Transporting an index from position $i$ to $i'$ uses $(i'-i)Z$ and keeps its $x$ unchanged. By (8) and the last calculation in §4 the cost divided by $c_1$ is
$$
               B_{i'}-B_i-4e(i'-i)x+o(1),
$$
where $B_i$ is the sum of the first $i$ terms at $x=0$ starting in position 0. Here the $w_m$ term still vanishes for every bounded translate by (7). Thus sorting can only decrease the total cost up to $o(1)$, by the rearrangement inequality. Bounded diagonal adjustments handle any coincident or nearly coincident entries. If a limiting coordinate were outside (4), we would save at least $.12 c_1-o(1)$, contradicting the bound $c_1/20+o(1)$ in §2. This proves Theorem 1. $\square$
