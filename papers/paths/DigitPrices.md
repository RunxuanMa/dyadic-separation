# A quadratic form for the score of a return phase

We calculate the **least possible cost** of every limiting coordinate in [PhaseCodes](PhaseCodes.md), including all shifts that use an odd number of unit horizontal steps. The two countable orbits combine into one. An expansion to base $2+\sqrt3$ gives a positive quadratic form in integer digits. In particular a nontrivial digit at an arbitrarily fine scale can have a cost bounded away from zero. We keep the distinction between this cost and the actual score, which can be worse even at the same limiting coordinate.

## 1. The formula

Take a fixed ordinary even primitive level of [EvenReturns (1)](EvenReturns.md). Thus $h=2r\ge4$, $b>h$, $\gcd(b,h)=1$, $3-s<sh-b<6-2s$ with $s=\sqrt3$. Write
$$
 \begin{gathered}
   d=2-s,\quad \lambda=2+s,\quad R=(s-1)/2,\quad
   \alpha=s/6,\quad \beta=(3+s)/6,\\
   q=b-h,\quad hc-qp=1,\quad 0<p<h,\quad
   e=1/(b+sh),\quad z=(p+e)/h,\quad A_*=1/e,\quad D=3h^2-b^2 .
 \end{gathered}
$$
We use $M+sk=(b+sh)\lambda^j$ as $j\to\infty$, $n=(M+1)(k+1)/2$, $N=2Mk$, $T=Z-1$, $t^0,B,\ell,c_1$ and the primitive $P_m$ of EvenReturns. Measure loss in the following units:
$$
                 \mathcal L_k(Y)=
       \frac{32k}{D A_* c_1}\big(F_n(t^0)-S(Y)\big).
$$
Consider **all** packings of separation at least $t^0$ with bounded $\mathcal L_k$. Use the ordered first-half indices $m_i$, $0\le i<r$, from PhaseCodes and write
$$
        (2m_i+1)/N=(2i+1)z-e x_i\pmod1,\qquad 0<x_i<1.           \tag{1}
$$
We distinguish a limiting coordinate $x$ from the finite-grid coordinate when necessary. The code set is
$$
             \mathcal X=\{R+j d\bmod1:j\in\mathbb Z\}.
$$
For $x\in\mathcal X$ set
$$
 y_0=x,\quad y_{l+1}=\{\lambda y_l\},\qquad
            a_l=\lfloor\lambda y_l\rfloor-1\in\{-1,0,1,2\}.
$$
Only finitely many $a_l$ are nonzero. With $u=x-R=\sum_{l\ge0}d^{l+1}a_l$, put
$$
 \begin{split}
   Q(a)&=\sum_{l,m\ge0}d^{|l-m|}a_l a_m,\\
   L_i&=(2+4i)e+\beta-2R(he-\alpha),\\
   V_i(x)&=\alpha Q(a)+(he-\alpha)u^2-L_i u,\\
   b_i&=e(h-2-4i)d,\qquad
   E_i(x)=V_i(x)-\min(0,b_i).
 \end{split}                                                      \tag{2}
$$

**Theorem 1.** Along any sequence under consideration, pass to limiting coordinates $x_i^\infty\in\mathcal X$. Then
$$
                       \liminf\mathcal L_k(Y)
                                  \ \ge\ \sum_{i<r} E_i(x_i^\infty). \tag{3}
$$
For any nondecreasing list in $\mathcal X$ equality is attained in the limit by some packings at $t^0$ along **all** sufficiently large grids. The terms obey
$$
 \begin{split}
 E_i(R)&=(-b_i)_+,\qquad E_i(1-R)=(b_i)_+,\\
                 E_i(x)&>1/15\quad(x\notin\{R,1-R\}).             \tag{4}
 \end{split}
$$
Each choice at a tie has the stated cost. The result computes the entire lower boundary of the cost as a function of limiting placement at $t^0$. Equality in (3) is not asserted at a larger spacing.

**Theorem 2.** Write $\epsilon_k=\sqrt{\log k/k}$. For a fixed bound on $\mathcal L_k$, among the first $\lfloor\log_\lambda(1/\epsilon_k)\rfloor$ digits of each **finite** $x_i$ at most a bounded number are nonzero. In particular the coordinates are covered at resolution $\epsilon_k$ by a polynomial number of intervals in $\log k$. If $\limsup\mathcal L_k<1/15$, then uniformly
$$
                       \operatorname{dist}(x_i,\{R,1-R\})
                                               =O(\epsilon_k).   \tag{5}
$$
If the limsup is also strictly smaller than the least nonzero $|b_i|$, one uses only the lower-cost point at each untied position. The constants in these assertions can depend on the fixed seed and the strict margins.

The set of all sums on the right of (3) at bounded cost has **countable closure**. In particular, if an interval of losses is filled by attained scores as the spacing increases, almost every level in that interval must use a positive excess over the minimum price of the limiting phases.

## 2. One horizontal step and its induced rotation

We use the unit step $H=Z/2$ from [UnitShift](https://github.com/RunxuanMa/dyadic-separation/blob/6f181b4/papers/bulk-jumps/proofs/UnitShift.md) on the parallel research branch. We include the proof of the estimate needed here. Put
$$
   p_m=(P_m-\min_j P_j)/c_1,\quad t_m=(2m+1)/N,\quad
    f(t)=\{t\}-1/2,\quad g(t)=f(t)+f(t+z).
$$
Uniformly where $p_m=O(1)$ and $|J|\le\sqrt k$,
$$
 p_{m+JH}-p_m=\sum_{l=0}^{J-1}g(t_m+lz)
                     +O(|J|\epsilon_k+J^2\epsilon_k^2),            \tag{6}
$$
with signed sums for negative $J$.

Here $m\bmod Mk$ is represented by $i=m\bmod M$, $l=m\bmod k$. The steps $H,1-H$ increase these respective coordinates by one. The half-period and reflection symmetries are $P_{m+Mk}=P_m=P_{-1-m}$. In this rectangle the increment $\Psi_m=P_m-P_{m-1}$ equals
$$
      (1+\mathbf1_{l=0})W_x(i,l)/v
                     +(1+\mathbf1_{i=0})\,2\xi W_y(i,l),
$$
where $W$ is the average of the unit direction from each grid point to $(i/M,l/k)$, with value zero at coincidence, using the checkerboard of parity $i+l$ in $[0,M]\times[0,k]$. Set $W_x=0$ at $i=0$, $W_y=0$ at $l=0$. This follows by reflecting the full grid when folding the two periods as in [Populations §2](Populations.md). The parity in the difference coordinates $(u,v')\in[i-M,i]\times[l-k,l]$ is always even. Thus interior unit differences cost $O(1/k)$ by cancellation except on the end lines.

Write $\nabla_x,\nabla_y$ for the two forward unit differences. The mean-zero array $-\nabla_x\nabla_y P$ has forward horizontal second difference centered at $m$ as its value up to $O(1/k)$ away from the walls, since the discrepancy is $\Psi_{m+1-H}-\Psi_{m+1}$. Its increments in $m$ are $-\nabla_x\nabla_y\Psi$. Let
$$
          a_x=\sqrt2-1+\log(1+\sqrt2),\qquad a_y=a_x/s.
$$
For $\nabla_x\nabla_y\Psi$ the leading terms at the four corners are
$$
\begin{array}{c|rrrr}
 (i,l)&(-1,-1)&(-1,0)&(0,-1)&(0,0)\\\hline
      &-a_x-a_y&c_1&-c_1&a_x+a_y.
\end{array}
$$
In fact at signed indices $-1,0,1$ the ordinary horizontal term is $a_x,0,-a_x$ up to $O(1/k)$ near the corner, with the corresponding vertical values $a_y,0,-a_y$. Use the integral direction at the corner and the Riemann bound from [PhaseCodes §3](PhaseCodes.md). Taking the mixed difference of the two extra wall terms gives the table.

After subtracting these entries the sum on any arc of the $m$ circle is $O(\log k/k)$. Here are the bounds for the discrepancy argument. Off the two wall strips in either direction the mixed difference leaves at most four kernel entries divided by $n$. On each row of fixed parity the supremum plus variation is $O(k^{-2})$, since a unit direction has bounded variation on a straight line. In the horizontal wall strips take the horizontal difference first on each actual row. Only two end columns of at most $k+1$ terms each divided by $n$ remain. This gives $O(1/k)$ for the supremum plus variation on each of the boundedly many strip rows, separating parities. The other strips use the transposed argument. The four residual corner entries are $O(1/k)$. The same-parity steps in an arc count advance by $2Z/N$ or $2/(Mk)-2Z/N$, within $O(k^{-2})$ of $\pm2z$. Each subsegment has discrepancy $O(\log k)$ by denominator blocks as in PhaseCodes. Summation by parts gives the claimed bound since the total residual sum is zero.

The four corner indices are $-1,-H,H-1,0$ modulo $Mk$. Averaging to fix the constant, the resulting horizontal second difference divided by $c_1$ is
$$
          2z-\#\{j\in\mathbb Z:|t_m-j|<z\}+O(\log k/k)
                    =g(t_m)-g(t_m-z)+O(\log k/k).
$$
Indeed the first and last entries cancel within one step and the two others give opposite steps at $-H,H$ to bounded index error. A physical interior position has index distance $\gtrsim k$ from each of those breaks, since $H$ is a multiple of $k$. Changing $Z/N$ to $z$ also costs no break crossings along $O(\sqrt k)$ unit steps from such a position.

The positions with $p_m=O(1)$ tend to physical minima away from the walls by [EvenReturns §2](EvenReturns.md). Summing the second differences gives (6) with a possible extra linear term $J w_m$ in place of $O(|J|\epsilon_k)$. Take $J$ of either sign with magnitude a denominator of $z$ comparable to and at most $1/\epsilon_k$. The $g$ sum is bounded by comparison with the rational grid, and $p_{m+JH}\ge0$ gives $w_m=O(\epsilon_k)$. This proves (6).

At the medians in this note $p_{m_i}=O(1)$. Indeed from a minimizer of $P$ use bounded $H$ shifts into any fixed strictly increasing interior targets in (1), with small fixed tolerances, and use a half-period as necessary for the lifts. By (6) and EvenReturns §§2–3 the resulting whole-atom packing at $t^0$ has bounded total price. The score comparison (5) of that note for the given bounded loss then bounds the nonnegative prices of all medians. The extension to arbitrary fixed bounds there is justified in PhaseCodes §3.

On the interval $t=(2i+1)z-e x\bmod1$, $0<x<1$, the first return under the step $+z$ induces
$$
             \tau x=\{x-d\},\qquad
             q+2h\text{ steps for }x<d,\quad q+3h\text{ for }x>d.
$$
In fact the determinant argument of EvenReturns §4 now permits $u'=1$, giving just those shifts by $c-qz=(1+s)e$. Larger $u'$ give longer times. The induced sum of $g$ is
$$
   f_1(x)+H_i(\tau x)-H_i(x),\quad
       f_1(x)=d-2x+\mathbf1_{x>d},\qquad H_i(x)=he x^2-(2+4i)e x. \tag{7}
$$
To check it, two successive returns always take an even number of steps and give exactly the first return for $+2z$. The two-step summand is $g(t)+g(t+z)$ of EvenReturns §3. Also $f_1(x)+f_1(\tau x)$ is $F(x)$ of (9) there. The bounded piecewise affine difference between the true and proposed single-return sums therefore changes sign under $\tau$, so it is constant almost everywhere by irrationality of $\tau^2$, and zero. This gives the formulas on each open piece and by one-sided limits. In finite comparisons use (6) at the original $t_m$. The formal return coordinate uses the step $z$ rather than $Z/N$ in this calculation. The grid endpoint differs from the formal target by $O(|J|/N)$ in phase. All finite $x_i$ avoid $\mathbb Z+\mathbb Zs$ by PhaseCodes, and all its affine breakpoints have unambiguous sides.

## 3. An exact induction with fixed coefficients

Put $H_*(x)=\alpha x^2+\beta x$ and use the summand $f_1(x)+H_*(\tau x)-H_*(x)$ for now. The map
$$
                 S(y)=d(1+y)=R+d(y-R)
$$
has image $(d,2d)$ on the open interval. The first return of $S(y)$ to this image takes three rotations for $y<d$, four for $y>d$, and ends at $S(\tau y)$. The total cost is **exactly** the cost of one rotation at $y$. Indeed the successive positions before the first possible return are $S(y),dy,1-d+dy$, followed by $1-2d+dy$. Substitution on each of the two intervals gives the identity, using $d^2=4d-1$. Also for $x>d$ a single forward step costs
$$
                          \alpha(1-2(x-R)/d).
$$
Thus at a point $x=S(y)+a d$ with $a\in\{-1,0,1,2\}$, using $|a|$ steps from $S(y)$ in the appropriate direction costs
$$
       \alpha\big((a+y-R)^2-(y-R)^2\big)
                      =\alpha\big(\lambda^2(x-R)^2-(y-R)^2\big). \tag{8}
$$
All intermediate steps of this last move stay in $(0,1)$ without a wrap.

Apply this identity successively to the digits, lifting the moves at depth $l$ by $S^l$. The cost from $x'=S^m(y_m)$ to $x$ is
$$
 \begin{split}
      \alpha\sum_{l=0}^{m-1}(\lambda^2 u_l^2-u_{l+1}^2)
       &=\alpha Q(a^{<m})+
             2\alpha u_m\sum_{l<m}a_l d^{m-1-l},\\
           &\hspace{12mm}u_l=y_l-R,\quad a^{<m}=(a_0,\ldots,a_{m-1}).
 \end{split}                                                      \tag{9}
$$
This follows by expanding $u_l=d(a_l+u_{l+1})$. The total number of rotations needed is $O(\lambda^m)$, including either sign. Indeed the maximum time between visits to an interval of length $d^l$ is $O(\lambda^l)$ by bounded type, using a translated denominator block of length between $4\lambda^l$ and a constant times $\lambda^l$. Sum the geometric series over the lifted steps. The net cost is that of the signed rotation between the two points. For the actual summand (7) one simply adds
$$
                      (H_i-H_*)(x)-(H_i-H_*)(x').
$$

The terminating coordinates are exactly $\mathcal X$. One inclusion follows by $d^2=4d-1$ and $S(R)=R$. Conversely if $u_l=j d+b'$ for integers $j,b'$ then $u_{l+1}$ has this form with new $d$ coefficient $-b'$, since $\lambda=4-d$. Its absolute value is at most $|j|d+1-R<|j|$ for $|j|\ge1$. With zero coefficient we have $u_l=0$. No $x$ in this orbit hits a break in $\mathbb Z+\mathbb Zs$. In this case (9) at termination gives (2) as the signed cost from $R$ to $x$. At $x=1-R=R+d$ only the first digit $1$ is nonzero, giving $V_i(1-R)=b_i$.

For use below, the following bounds hold on all finite digit strings:
$$
           Q(a)\ge\frac1s\sum_l a_l^2,\qquad
                       \left|\sum_l d^{l+1}a_l\right|\le d\sqrt{Q(a)} .
                                                                    \tag{10}
$$
For the first integrate the square modulus of $\sum_l a_l\exp(ilt)$ against the Poisson kernel $(1-d^2)/|1-d\exp(it)|^2$, whose minimum is $(1-d)/(1+d)=1/s$. For the second take the inner product with the first coordinate vector in this positive quadratic form. Its norm is one.

## 4. Minimization and the price gap

The costs satisfy
$$
            V_i(x)=V_{r-1-i}(1-x)+b_i .                          \tag{11}
$$
Indeed reflection reverses the steps, $f_1(1-\tau x)=-f_1(x)$, and the difference $H_i(x)-H_{r-1-i}(1-x)$ is constant. Sum the identity from $R$ to $x$. We first consider $2i\le r-1$. Here
$$
 0<L_i\le\alpha/d+d(he-\alpha),\qquad 0\le he-\alpha<.052.
$$
If at least two digits are nonzero, $Q\ge2(1-d)$ by inspection when $\sum a_l^2=2$ and by (10) for $\sum a_l^2\ge3$. For a single digit of magnitude two the latter argument also applies. By (10),
$$
  V_i(x)\ge\alpha(Q-\sqrt Q)-.052 d^2/4>1/15,
$$
using $2(1-d)>1.464$ and $\alpha>.288$. If there is just one unit digit giving $u<0$, the cost is at least $\alpha$. A positive unit digit beyond the first gives $u\le d^2$ and also costs more than $1/15$ by the bound on $L_i$. This leaves $R,1-R$. Use (11) for the other indices. These bounds also apply to the expression (2) evaluated directly on truncated strings in the first case $2i\le r-1$.

For each position let $p_{k,i}^{\min}$ be the minimum of $p_m$ over indices in (1) with $0<x<1$. Each is bounded, by the placement from a global minimum of $P$ used in §2. Bounded-price indices in any positions may be sorted, preserving their coordinates to $O(1/N)$ by transport through multiples of $Z$, **without increasing total price up to $o(1)$**. Indeed (6) gives the affine transport costs of EvenReturns §5. The endpoints $0,1$ have margins $\gtrsim1/k$ for these indices by physical wall avoidance as in PhaseCodes. Bounded diagonal adjustments put the sorted list in strict order at the required grid resolution and cost $o(1)$. Use EvenReturns §2 to realize it. In particular
$$
  \mathcal L_k(Y)\ \ge\ \sum_{i<r}(p_{m_i}-p_{k,i}^{\min})-o(1),    \tag{12}
$$
with equality up to $o(1)$ for admissible whole-atom placements of bounded price. To justify the common reference in this assertion, the independent minima, sorted and adjusted, attain the upper score bound from the sum of these minima up to $o(1)$ in loss units. Conversely (5) of EvenReturns at an optimizer proves the matching bound. The price multiplier in the comparison tends to one since $k nB/(4\ell)\to D/64$ and $A\to A_*$. Terms involving $\min P$ cancel before taking this limit.

We can use [TwoLimits Theorem 1](TwoLimits.md) to select a reference index at each position from an optimizer at $t^0$. It has price $p_{k,i}^{\min}+o(1)$ by (12), and tends in return coordinate to the lower-cost choice in (4), with either at a tie. For a sequence of indices of bounded price and limiting coordinate $x\in\mathcal X$, apply a **fixed** signed number of returns from $x$ to that lower-cost choice. There is no break ambiguity. The resulting price cannot be below the minimum. Thus the liminf of the price surplus is at least $E_i(x)$. Conversely use the inverse move from the reference index. It gives precisely that surplus in the limit. These arguments work on every subsequence with fixed reference choices. Since PhaseCodes gives the orbit membership for all our median limits, (12) proves (3). For a prescribed ordered list use the inverse moves simultaneously and sort any positions tending to the same coordinate. Transport then changes the total by $o(1)$ in either direction, by equality of the limiting coordinates within each tie group. This proves the attainment assertion.

To see countability even after taking the closure at bounded cost, (10) bounds the total number of nonzero digits. On a sequence of such words take their number and values constant, and extract limits of all digit positions and pairwise distances in $\mathbb N\cup\{\infty\}$. These data determine the limiting value of (2), with $d^\infty=0$. Only countably many collections of data occur. Finite sums preserve the assertion.

## 5. What the finite mesh resolves

All comparisons here start at one of the medians, or at its reflected position. Fix a small $\delta>0$ and choose $m$ maximal with $\lambda^m\le \delta/\epsilon_k$. Reversing (9) uses $O_h(\lambda^m)$ horizontal steps in (6), since each return takes at most $q+3h$ steps. It replaces the current $x$ by $x'=R+d^m u_m$ up to $O_h(\lambda^m/N)$, strictly interior for large grids. In units of $p_m$ (with the index of the primitive unrelated to the digit depth) the saving is the right side of (9) plus the $H_i-H_*$ difference, up to $O_h(\delta+\delta^2)$. This estimate holds also for any smaller depth tending to infinity. The constants may depend on the fixed loss bound.

The last term of (9) is bounded since $|a_l|\le2$. As the saving cannot exceed the price surplus, (10) and (12) bound the number of nonzero digits by a constant independent of $k$. Changing the depth to $\lfloor\log_\lambda(1/\epsilon_k)\rfloor$ adds only a bounded number of digits. A fixed prefix determines an interval of length at most $d^m$, giving the finite covering in Theorem 2.

Now suppose the loss limsup is less than $1/15$, and take $2i\le r-1$. In the last bounded number of digits up to depth $m$ choose an end depth $m'$ preceded by $J_0$ consecutive zeros. This is possible for any fixed $J_0$ by the bound just proved, allowing the length of that final search region to depend on $J_0$. The correction term in (9) is then $O(d^{J_0})$. The $H_i-H_*$ difference uses $x$ and $x'$ within $O(d^{m'})$ of the truncated coordinate and $R$ respectively. Thus a lower bound on the surplus in (12) is the expression $V_i$ evaluated on the truncated digits, minus
$$
               O_h(\delta+\delta^2)+O(d^{J_0})+o(1).
$$
Choose $\delta$ sufficiently small and $J_0$ sufficiently large. The strict margin and §4 force the truncated digits to be all zero or just a leading one. The second option is excluded if the loss is strictly below $b_i$ in the limit. Since $d^{m'}=O(\epsilon_k)$ this proves (5) on this half. For the other half reflect $m_i\mapsto-1-m_i$, which has the exact same price and coordinate $1-x_i$ in the reflected position by (1). In particular the interval minima agree. This proves Theorem 2. $\square$

## 6. Two consequences and a limitation

* For $0<a<1/1500$ in the notation of [ExtraRows](ExtraRows.md), the optimal loss up to and including $t(1)$ is bounded at each fixed seed. At $t(1)$ at least $.70r$ entries lie to the same extreme side of the list as in ExtraRows §2. For example if $x_i^\infty\le.28$ then $u<0$, so $E_i(x_i^\infty)\ge\alpha$. The reflected statement holds at $.72$. Thus at least $.70r\alpha$ of the loss in the units here is forced by the limiting coordinates alone.
* If a coordinate tends to zero through the code set, its price tends to infinity at least as fast as a positive constant times $\log(1/x)$. Indeed $y_l=\lambda^l x$ as long as no digit other than $-1$ has occurred, so at least $\log_\lambda(1/x)-1$ initial digits are $-1$. Apply (10). Reflection gives the other end.
* The exact price gap does not bound the excess $p_{m_i}-p_{k,i}^{\min}-E_i(x_i^\infty)$ from above. Diagonal displacements by order $\sqrt k$ can change the score by order one in these loss units without changing a single limiting phase in (1). In particular (4) does not turn the loss of ExtraRows into a global jump on its own.

The finite algebra can be checked with
~~~
python3 -B scripts/peak_paths/digit_prices.py
~~~
The program verifies the two-step identity and the three- and four-step induction by exact affine tests with endpoint control. It also compares 2,001 signed orbit costs with the digit formula and checks 236 first returns by direct summation at sample orders. The latter two checks are regressions. Equations (7)–(10) give the proof for arbitrary length and order.
