# Sharp variance for several coupled circles

When the sides of the reflected grid have common divisor $g$, a diagonal walk visits just one of $g$ cycles. The next diagonal direction links the cycles. We solve the resulting variance problem for **every** $g$ and every mass. An even number of cycles changes the first part of the answer. The connection with optimization in the square is proved in [CycleGrids](CycleGrids.md).

## 1. The coupled problem

Fix an irrational $0<z<1$ and an integer $g\ge1$. On
$$
 \mathcal G=(\mathbb Z/g\mathbb Z)\times\mathbb T,\qquad
             T=(1,z/g)
$$
use Haar probability, denoting integration by brackets. Consider real functions $f$ of bounded variation on each circle, with
$$
 f(-x)=-f(x),\qquad \partial_t f(a,t)\ge-r,\qquad
             V(x)=1+f(x+T)-f(x)\ge0 .                           \tag{1}
$$
Here $r\ge0$, the derivative bound is distributional and conditions on function values hold almost everywhere. Thus $\rho_a=\partial_t f(a,\cdot)+r\,dt$ is nonnegative with mass $r$ on each circle. The circle means of $f$ are variables. Write
$$
   H_g(r)=\max\langle(V-1)^2\rangle .
$$
When $g=1$, $H_1=\mathcal H_z$ is the function in [WindowOrder (5)](WindowOrder.md). The same upper bound there holds without oddness.

**Theorem 1.** For odd $g$ and all $r$, and for even $g$ and $r\ge g/z$,
$$
                  H_g(r)=g-1+g\,\mathcal H_z(r/g).                \tag{2}
$$
For even $g=2l$ and $0\le r\le g/z$, put
$$
            u=z/2,\qquad v=u+1/2,\qquad R=r/l .
$$
The answer is
$$
 \begin{aligned}
 H_g(r)&=l-1+l\,\mathcal D_u(R),\\
 \mathcal D_u(0)&=0,\\
 \mathcal D_u(R)&=R^2\left[u(1-u)+\max(0,\gamma^2-2u\gamma)\right],
 &\gamma&=\min(1/2,1/R-u),\quad 0<R\le1/u .                       \tag{3}
 \end{aligned}
$$
For example $H_g(0)$ is $g-1$ for odd $g$ and $g/2-1$ for even $g$. For $u>1/4$ the bracket in (3) is always $u(1-u)$. For $u<1/4$ the successive expressions for $\mathcal D_u$ are
$$
 \begin{array}{c|c}
  [0,1/v]&v(1-v)R^2\\
  [1/v,1/(3u)]&1-4uR+(u+2u^2)R^2\\
  [1/(3u),1/u]&u(1-u)R^2 .
 \end{array}                                                      \tag{4}
$$

## 2. Full turns and half turns

For any $g$,
$$
 U(x)=\frac1g\sum_{j=0}^{g-1} V(x+jT)
     =1+\frac{\rho_a((t,t+z])-rz}{g},\qquad x=(a,t).
$$
Use the right-continuous representatives for differences at the ends of arcs, which gives the same almost everywhere identities. Nonnegative cross products and the one-circle theorem give
$$
       \langle V^2\rangle\le g\langle U^2\rangle
                   \le g[1+\mathcal H_z(r/g)] .                   \tag{5}
$$
For $g=2l+1$ choose any one-circle odd optimizer $P$ at mass $r/g$ and set
$$
 f(a,t)=gP(t-az/g)-a,\qquad -l\le a\le l .
$$
Only the step from $l$ to $-l$ has nonzero $V$. Its value is $g$ times a translate of the one-circle window. This proves (2) for odd $g$.

For $g=2l$ take $P_0=f(0,\cdot)/l$, $P_1=f(l,\cdot)/l$. They are odd, with derivative at least $-R$. Set
$$
                 W(t)=1+P_1(t+u)-P_0(t).
$$
Summing $V$ along the $l$ steps from layer 0 gives $lW$. The other half is its reflection since $V(-x-T)=V(x)$. Thus $W\ge0$ and
$$
                      \langle V^2\rangle\le l\int W^2 .
$$
Any such pair attains this last bound for some $f$. Keep the prescribed $f$ at $0,l$, set $f(a,t)=lP_0(t-az/g)-a$ for $0<a<l$, and fill the negative layers by oddness. Only the last step of the first half and its reflection can contribute. This reduces the even case to two circles.

### Attaining (5) after the first interval

At any positive endpoint of [WindowOrder (1)](WindowOrder.md) let $h$ be the denominator, $p=\lfloor hz\rfloor$, $\delta=hz-p$ and $K=1/\delta$. Use $r=ghK$ and hence $R=2hK$. Put $b=-\delta/2$ and give mass $2K$ per site, with multiplicities, at the following positions for $P_i'+R\,dt$:
$$
\begin{array}{c|l}
 i=0 & 0,\quad b+jz\quad(1\le j<h)\\
 i=1 & b+u+jz\quad(0\le j<h).
\end{array}
$$
Both lists are invariant under negation by $2b+hz=p$. Take odd primitives. The derivative of $W$ is $2K(\delta_b-\delta_0)$ where the symbols on the right denote point masses. Since $\int W=1$,
$$
                    W=2K\,\mathbf1_{(b,0)} .
$$
This attains (5). For two successive positive endpoints mix the two pairs of primitives with proportions $1-\tau,\tau$ from WindowOrder. The two intervals ending at zero are nested, so for inverse lengths $A,K$ the square integral is $2[A+(K-A)\tau^2]$. Thus (5) is attained throughout $r\ge g/z$. This argument does not require a choice of symmetric translates after the mixture.

## 3. The first interval on two circles

The following area bound is useful when the two primitives change at different positions.

**Lemma 2.** Let $F,G$ be nondecreasing odd lifts of degree one, so $F(t+1)=F(t)+1$ and likewise for $G$. Oddness at jumps can be interpreted almost everywhere. For $0<u<1/2$ set
$$
              w(t)=G(t+u)-F(t),\qquad \int_0^1 w=u .
$$
If $\operatorname{ess\,inf}w=-b\le0$, then $0\le b\le1/2$ and
$$
               \int_0^1(w+b)^2\le u+2b^2 .                       \tag{6}
$$
If $w\ge0$ then $\int w^2\le u$.

**Proof.** First suppose the lifts are smooth and strictly increasing with positive derivatives. Their average difference from the identity is zero by oddness. Each maps $[j/2,(j+1)/2]$ into itself, which gives $-1/2\le w\le1$. This proves the nonnegative case. Suppose the minimum is $-b<0$, attained at $x_0$. The positive variation of $w$ on the circle is at most $\int_0^1 G'(t+u)\,dt=1$, so $0\le U=w+b\le1$.

In the plane modulo simultaneous translation $(x,y)\mapsto(x+1,y+1)$ consider the region
$$
   |y-F(x)|\le b,\qquad G(x-u)\le y\le G(x+u).
$$
Its area $A_0$ per period is obtained by integrating the length of each vertical section. If $[v]_b=\max(-b,\min(v,b))$, this gives
$$
      A_0=\int_0^1([w(x)]_b+[w(-x)]_b)\,dx
                    =2\int_0^1 [w(x)]_b\,dx .                    \tag{7}
$$
The second difference in the section length uses $F(x)-G(x-u)=w(-x)$.

We claim $A_0\ge4ub$. Substitute $y=G(x+a)$, $-u\le a\le u$. For fixed $a$ the periodic function $D_a(x)=G(x+a)-F(x)$ satisfies
$$
             D_a(x_0)\le-b,\qquad D_a(-x_0)\ge b ,
$$
the latter by oddness and $a\ge-u$. On a positively oriented interval from $x_0$ to $-x_0$ of length at most one, $[D_a]_b$ increases by $2b$ in total. Its derivative is at most $\mathbf1_{\{|D_a|\le b\}}G'(x+a)$ almost everywhere. Integrating over the full period and then in $a$ proves the area claim.

It follows from (7) that
$$
  \int (U-2b)_+=\int(w-b)_+=u-A_0/2\le u(1-2b).
$$
Use $U^2\le2bU+(U-2b)_+$ for $0\le U\le1$ and $\int U=u+b$ to get (6).

For arbitrary lifts, convolve with the same smooth even approximate identity, and mix each result with a vanishing positive fraction of the identity map. This preserves oddness and degree one. The new differences are convex mixtures of the convolution of $w$ and the constant $u$. They converge almost everywhere and in $L^2$ to $w$, and their minima tend to the essential infimum, by the lower bound and convergence at Lebesgue points. The inequalities pass to the limit. $\square$

To prove (3) for $R>0$ apply the lemma with
$$
     F(t)=t+P_0(t)/R,\qquad G(t)=t+P_1(t)/R,\qquad
                     W=1+R(w-u).
$$
The bound $W\ge0$ requires $w\ge u-1/R$. If the essential infimum of $w$ is negative, the lemma gives $0<b\le\gamma$ and
$$
                \int(w-u)^2\le u(1-u)+b^2-2ub .
$$
The maximum of the quadratic on $[0,\gamma]$ is at an endpoint. For nonnegative $w$ the first endpoint already works. At $R=0$ both odd primitives vanish.

For sharpness choose the lifts with unit derivative mass concentrated at zero on both circles. Then $w=\mathbf1_{(-u,0)}$ periodically, achieving the first alternative and feasible up to $R=1/u$. For the second alternative keep the first mass at zero and put the second at $1/2$. This gives $w=\mathbf1_{(-v,0)}-1/2$. It is admissible for $R\le1/v$, when $\gamma=1/2$. For $1/v<R\le1/u$ mix these two pairs with proportion $2\gamma$ on the latter. Then $w+\gamma$ equals one on $(-u,0)$, equals $2\gamma$ on $(-v,-u)$ and vanishes elsewhere. Its square integral is $u+2\gamma^2$ and $W=R(w+\gamma)\ge0$. This proves Theorem 1. $\square$

## 4. Equality between successive positive endpoints

We need a feasible direction for every maximizer, including those whose active layers change with phase.

**Proposition 3.** Use a step $[HA,hK]$ of WindowOrder with $H>0$. Put
$$
          r=g[(1-\tau)HA+\tau hK],\qquad 0<\tau<1 .
$$
Every optimizer $f$ in (1) has a decomposition $f=(1-\tau)f_0+\tau f_1$ into optimizers for $gHA,ghK$, respectively, with
$$
          V_0=gA\,\mathbf1_{S_0},\qquad
          V_1=gK\,\mathbf1_{S_1},\qquad S_1\subset S_0
$$
up to null sets. This holds also for the first step when $g$ is odd.

**Proof.** Both inequalities in (5) are equalities. Almost everywhere among $g$ consecutive values of $V$ at most one is positive. On each layer $U$ is optimal. By WindowOrder Theorem 1 its two positive levels are $(1-\tau)A$ and $(1-\tau)A+\tau K$. Its canonical endpoint functions are $U_0=A\mathbf1_{\{U>0\}}$ and $U_1=K\mathbf1_{\{U=(1-\tau)A+\tau K\}}$. On each circle these are the windows of nonnegative endpoint measures $\eta_{a,i}$ of masses $R_0=HA,R_1=hK$. The measures are unique since the difference of two choices has zero mass and is invariant under the irrational rotation by $z$ by differentiation.

Define $V_i$ by taking $S_0=\{V>0\}$ and $S_1=\{V=g((1-\tau)A+\tau K)\}$. They satisfy
$$
   \frac1g\sum_{j=0}^{g-1} V_i(x+jT)=U_i(x),\qquad V_i(-x-T)=V_i(x)
$$
by the disjointness. To obtain endpoint primitives, on each layer take any periodic primitive $P_i$ with derivative $g(\eta_{a,i}-R_i\,dt)$. Then
$$
     Z_i(x)=P_i(x+T)-P_i(x)-(V_i(x)-1)
$$
has zero sum over every $g$ successive translates, almost everywhere. Subtraction at successive starts gives invariance under $gT$, so $Z_i$ is constant on each layer by irrationality. The constants sum to zero. Adjust the additive constants of $P_i$ cyclically to make $Z_i=0$, and choose global mean zero. This solution is unique since $T$ is ergodic. The reflection rule implies $-P_i(-x)$ solves the same equation with mean zero, so $P_i$ is odd. Take $f_i=P_i$ and use uniqueness once more for the mixture. The indicated binary levels give both endpoint optima, as required. $\square$

In particular any such $V$ has
$$
        \langle(V-1)(V_0-1)\rangle=gA-1 .
$$
This identity helps exclude actual finite jumps throughout the open regular parts of the limiting profile, as proved in [CycleGrids](CycleGrids.md).
