# Fractional row supply and a bound for the cheapest pressure

For the four equal blocks of [SecondSeparation](SecondSeparation.md) we prove
$$
                            D_*<0.446                             \tag{1}
$$
at every sufficiently large ordinary primitive order divisible by four. The previous upper bound in [OrderedPressure (10)](OrderedPressure.md) is $\sqrt3/2+o_h(1)$. We use two different ways of charging a fractional row to the column pairs, then keep the common order of nodes of a path and its reflection. The latter restriction applies even to paths going more than once around the slots.

The upper bound is uniform as the order grows. Its application to the actual square takes the grid limit at **fixed** order first. In particular, for losses tending to zero (even outside the logarithmic range), the limsup of the actual pressure is at most $0.446$ on each of the indicated orbits. No assertion about continuity of the score in the intervening interval is made.

## 1. Two budgets for a row

Write a row as $0=u_0,u_1,\ldots,u_m,u_{m+1}=1$ with all entries in $[0,1]$. Put
$$
 f=\tfrac12\left(\sum_{i=0}^m(u_{i+1}-u_i)^2-1\right),\qquad
 n(t)=\#\{i:u_{i+1}<t<u_i\}.
$$
For $0\le x\le1$ let $s_0(x)=\sqrt x$ and
$$
       \psi(x)=\begin{cases}2x&0\le x\le1/4,\\
                 1-2(1-\sqrt x)^2&1/4\le x\le1,\end{cases}
       \qquad c(x)=\tfrac9{10}\sqrt x+\tfrac1{10}\psi(x).
$$
For any of these functions use the bar for extension to $x\ge0$ by $\bar c(x)=\lfloor x\rfloor+c(\{x\})$, and similarly for the other two. They are increasing, concave on each unit interval and equal to the identity at integers.

**Lemma 1.** With $f_+=\max(f,0)$,
$$
        \bar s_0(f_+)\le \int_0^1 n(t)\,dt,
        \qquad
        \bar\psi(f_+)\le\int_0^1 4\min(t,1-t)n(t)\,dt .           \tag{2}
$$

**Proof.** If the descending lengths sum to $d$, the ascending lengths sum to $1+d$. Numbers in $[0,1]$ of sum $d$ have sum of squares at most $\lfloor d\rfloor+\{d\}^2$, by concentrating two fractional entries at a time. Apply this also at $1+d$ and invert to get the first bound.

For the second set
$$
     b=\int_0^1 2\min(t,1-t)n(t)\,dt,\qquad
     A(x)=\begin{cases}x^2&x\le1/2,\\ 1-(1-x)^2&x>1/2.\end{cases}
$$
Call a step mixed if it changes between the two sides in this definition. There are $p$ mixed descents and $p+1$ mixed ascents. The decreasing variation of $A$ is $b+p/2$, since it has a jump of $1/2$. Thus
$$
 f=b+p/2-\tfrac12\sum_{\rm steps}
                     (|\Delta A|-|\Delta u|^2).
$$
All summands are nonnegative. On the same side this is immediate. For a mixed step with unordered endpoints $x,1-y$ where $0\le x,y\le1/2$, put $d=x^2+y^2$. Its half summand is
$$
        x+y-x^2-y^2-xy\ \ge\
        H(d)=\sqrt{\min(d,1/4)}-\min(d,1/4).
$$
If $x+y\le1/2$, use $x+y-xy\ge\sqrt{x^2+y^2}$ by squaring. Otherwise the concave expression on the left is at least $1/4$ by the three vertices of the remaining triangle.

The integral of the density $2\min(t,1-t)$ on a mixed step is $1/2-d$. Its total on descents is $b$ and on ascents $b+1/2$. Hence in **each** orientation the mixed steps have sum of $d$ at least $p/2-b$. Write $b=n_0/2+r$, $n_0$ integral and $0\le r<1/2$. If $p\le n_0$ then $f\le n_0+r$. Otherwise, by concavity and monotonicity of $H$ on $[0,1/2]$, in each orientation
$$
                   \sum H(d)\ge(p-n_0-1)/4+H(1/2-r).
$$
This again follows by concentrating two entries at a time. Consequently in all cases
$$
 f\le n_0+\begin{cases}
                r & 0\le r\le1/4,\\
                (1-\sqrt{1/2-r})^2 &1/4\le r<1/2 .
               \end{cases}
$$
Indeed the second bound is at least $r$ there. Inverting gives $\bar\psi(f_+)\le 2b$. This proves the lemma. $\square$

For any collection of selected rows with disjoint descending open intervals at each column pair, summing (2) gives
$$
                      \sum_{\rm rows}\bar c(f_+)\le h-m_* ,       \tag{3}
$$
where $h$ counts columns and $m_*$ counts chains, with both reflections. Both densities in (2) have integral one. The second bound by itself already charges a row of weight $.58$ more than $.885$ units. The first is stronger on sufficiently small weights.

## 2. Paths with two integer flows

Take $h=4m$ and $S=S^*$, with jumps $S_i-S_{i-1}$ at $i=\nu m$. The jumps have sizes $R=(\sqrt3-1)/2$ for even $\nu$ and $1/2-R$ for odd $\nu$. Use $q_0=q-2$, $S_i^0=S_{i-1}$ and the shortened tests of OrderedPressure §5. The available times in slot $i$ are
$$
                     -S_i^0<\tau<l-S^0_{i-q_0}.
$$
We may discard endpoints, and keep only the positive parts of weights. The signed pressure is at most the path optimum of [OrderedPressure Proposition 3](OrderedPressure.md) with these shortened data, since the shortened tests are a subclass and the coefficients of the rows are nonnegative. The proof of that proposition uses only the index and time orders and clipped bounds. No identity relating the shortened $q_0$ to $z$ is required. In particular every retained row is in open low in the original list. Thus (3) holds by the disjointness in OrderedPressure §5. We need no comparison at a limiting site. Work first with finitely many rows, retaining reflections.

A path uses consecutive slots $i,\dots,j$ with nondecreasing times, one row per slot. Its reward is the positive part of
$$
               \min(J-\tau_j,S^0_{j-q_0+1}-a)
                          -\max(-\tau_i,S^0_{i-1}).               \tag{4}
$$
We may restrict starts $i$ and the indices $j-q_0+1$ to the jump locations $1+\nu m$ of $S^0$. Indeed for positive reward, remove the prefix before the first jump in $[i,j-q_0+1]$ and the suffix after the last jump plus $q_0-1$ slots. The static terms in (4) stay unchanged, and the times only improve. The number $r$ of jumps in this interval then gives path length and reward bound
$$
       L=q_0+(r-1)m,\qquad
       b(\nu,r)=\min\left(l,\sum_{d=0}^{r-1}(S_{(\nu+d)m}
                                                   -S_{(\nu+d)m-1})\right).
                                                                    \tag{5}
$$
Here we have dropped $a$ from the upper bound. There are at most 13 jumps. In fact the difference of the last upper time endpoint and first lower endpoint is $l$ minus the sum of the interior jumps, and 12 consecutive jumps sum to $3>l$.

The list is symmetric under
$$
                 (i,\tau)\longmapsto(q-1-i,l-\tau).
$$
This is the phase reflection $y\mapsto-y$ on the rows, by $qz=c_{\rm arith}-le$ with the integer $c_{\rm arith}$ of EvenReturns. It preserves (4) after reversing a path, since $S^0_{2-i}=-S^0_{i-1}$ by the original reflection. Equivalently substitute $S^0_d=S_{d-1}$ and $S_{-1-d}=-S_d$ directly in the two endpoints. It takes the jump indices $\nu,\ldots,\nu+r-1$ to $1-r-\nu,\ldots,-\nu$.

We detail the finite network argument. Keep a separate node for each row even at coincidences. Join nodes in successive slots when time does not decrease in the successive lifts. The quantity $i/h+\tau$ is independent of the choice of lift, and increases strictly on these arcs. Thus the network is acyclic and no path visits a node twice. Split each node into an input and output joined by a usage arc. Permit starts and ends as above, using an external vertex with arcs into starting nodes and out of ending nodes back to that vertex. Charge the negative upper bound in (4) at the start and the lower bound at the end, using chosen representatives. More explicitly the two charges are $-\max(-\tau_i,S^0_{i-1})$ and $\min(J-\tau_j,S^0_{j-q_0+1}-a)$. On passing to the lift of the next representative by adding $kh$ in slot, add the integer $k$ to the arc reward. This accounts for the change $-k$ in time and $+k$ in the site coordinate. The total linear reward is the sum of (4) before positive parts. Nonpositive paths can be omitted.

Let a capacity-feasible packing of paths have reward $d$. Average it with its reflection, preserving reward. Its node usages $F_v$ are symmetric and satisfy
$$
                          \sum_v\bar c(F_v)\le h                  \tag{6}
$$
by monotonicity and (3). Now relax the capacities, retaining flows with usage in $[\lfloor F_v\rfloor,\lceil F_v\rceil]$ at each node. These intervals are symmetric. The circulation polytope is bounded since every path uses a bounded node and there are no internal cycles. Its vertices are integral by integrality of network flows with integer lower and upper bounds. This also follows by perturbing around an undirected cycle of nonintegral arcs, which must exist by conservation if any such arc remains.

Intersect the polytope with the halfspace of reward at least $d$. For usage vector $f$ write $f^\#_v=(f_v+f_{\bar v})/2$, with $\bar v$ the reflected node. The cost $\sum_v\bar c(f^\#_v)$ is concave on the polytope since every averaged coordinate stays within its one integer interval. We may select a vertex of the intersection with this cost at most $h$, using (6). Such a vertex is either an original vertex or on an original edge, since only one inequality has been added. Thus there are two **integral** flows, possibly identical, with usage vectors $f^0,f^1$ and a parameter $t\in[0,1]$ such that
$$
 f=(1-t)f^0+t f^1,\qquad
                 \sum_v\bar c(f_v)\le\sum_v\bar c(f^\#_v)\le h.    \tag{7}
$$
The first inequality is Jensen's on the common unit intervals. The mixed flow has reward at least $d$. Neither integral endpoint is asserted to satisfy the original capacities.

Arrange $L_i=\sum_v f^i_v$ in order $L_0\le L_1$. Since $\bar c(x)\ge x$, we have $L_0\le h$. As the two integer usages at each node differ by at most one,
$$
                     L_0+(L_1-L_0)c(t)\le h .                    \tag{8}
$$
Indeed the exact unaveraged cost in (7) adds to the left side the number of nodes decreasing by one times $c(t)+c(1-t)-1\ge0$. Decompose each integral circulation into unit paths. In reward upper bounds use only the positive ones. The lengths $L_i$ still count **all** paths in (8).

## 3. Exploiting reflection

For a positive path of (5) put
$$
      d_\nu=m\,\min\big((2\nu+r-1)\bmod4,(1-2\nu-r)\bmod4\big).
$$
The remainders are in $\{0,1,2,3\}$. This is the circular distance in slots between its start and its reflected start. The two paths have at most $L-d_\nu$ common nodes. Indeed every common node occurs in the same order in the two paths by the strict increase of $i/h+\tau$. At the **first** common node the counts of preceding steps differ in absolute value by at least $d_\nu$, since their difference is prescribed modulo $h$. Thus at least $d_\nu$ nodes of one path have already gone by and cannot be common. This proof does not require $L\le h$.

Accordingly the sorted usage of the average of one path and its reflection is majorized by
$$
           I(\nu,r)=
             (\underbrace{1,\ldots,1}_{L-d_\nu},
               \underbrace{1/2,\ldots,1/2}_{2d_\nu},0,\ldots).     \tag{9}
$$
Use zero for an empty positive list. Indeed, beyond the common nodes the actual entries come in pairs of halves, and replacing two halves by one unit and a zero only increases the partial sums in decreasing order. Pad all vectors by zeros when needed.

Suppose each endpoint of (7) has at most one positive path. Delete all other paths **after** finding the mixture. By monotonicity its symmetrized cost can only decrease. This new vector has entries in $[0,1]$. It is majorized by $(1-t)I_0+t I_1$, by the partial sum inequality applied separately to the two endpoint vectors. Concavity on $[0,1]$ gives
$$
                  \sum_j c((1-t)I_{0,j}+t I_{1,j})\le h .         \tag{10}
$$
For completeness the concavity implication follows first for the functions $x\mapsto\min(x,v)$ by subtracting the maximum of the partial sums minus the corresponding multiples of $v$ from the total sum. Use positive combinations and linear interpolation to approximate $c$. The reward satisfies $d\le (1-t)b_0+t b_1$ by (5), with $b_i=0$ for the empty positive list.

## 4. Passing to the large orders

Suppose there are arbitrarily large orders with pressure at least $.446-o(1)$. It suffices to consider finite tables. For the supremum over regular data use [FiniteProfiles](FiniteProfiles.md), or truncate with arbitrarily small error at each fixed order. For limiting actual competitors use OrderedPressure Theorem 1, truncating the summable signed lists in reflected pairs before applying §2. The tails have uniformly small effect over the tests at each fixed order since $0\le U_i-U_{i-1}\le J$. The low comparison used in (3) is valid on all retained rows, including when distinct chains have coincident phases. Thus we obtain path packings with $d\ge .446-o(1)$.

Write $Q=\sqrt3-1=2R$. Now $q_0/h\to Q$. Pass to a subsequence taking $t$ convergent, and normalize all node counts by $h$. An endpoint with length at most $h$ has at most one positive path, with at most two jumps, since $2Q>1$ and $Q+1/2>1$.

### At most one positive path at each endpoint

Use (10) in the limit. All its endpoint profiles are chosen from a list of 27, by (5) and (9). Only the parity of $\nu$ matters. For a nonempty profile write $b=b(\nu,r)$ and $D_0=d_\nu/m$. Its vector of values has
$$
                r+2-D_0\ \text{ones followed by }2D_0
                              \ \text{halves, then zeros}.
$$
Here the first coordinate represents length $Q-1/2$ and every other coordinate length $1/4$. Indeed the total length of the ones is $Q+(r-1-D_0)/4$. Use 18 coordinates including trailing zeros. Let $I,I'$ be two such vectors, allowing the empty one, and $b,b'$ their reward bounds. Condition (10) in the limit is
$$
   (Q-1/2)c(x_1)+\tfrac14\sum_{i=2}^{18}c(x_i)\le1,
         \qquad x=(1-t)I+t I'.                                   \tag{11}
$$
The possible parameters with $(1-t)b+t b'\ge .446$ form an interval if nonempty. By concavity the minimum left side occurs at an end of that interval. The [rational certificate](../../scripts/peak_paths/path_supply.py) checks all 774 required ends, with the left side always greater than $1.00028$. Here are the details of the outward bounds. Take
$$
  1.732050807568=s_0<\sqrt3<s_1=1.732050807569
$$
by squaring. Use $Q=s_0-1$ in the first length $Q-1/2$, $(s_1-1)/2$ for a large jump and $1/2-(s_0-1)/2$ for a small one. Use $1+s_1$ for the cap. These changes only decrease the cost at fixed $t$ and enlarge the reward interval. Order the two profiles by the resulting upper rewards $b\le b'$. If $b'\ge .446$ test $1$ and either $0$ when $b\ge .446$, or $(.446-b)/(b'-b)$ otherwise. Round each square root down to multiples of $10^{-12}$ by integer square root, using monotonicity in the expression for $c$. This contradicts (11).

### Several positive paths at the second endpoint

The first endpoint has length $L_0\le h$ and at most one positive path. Suppose the second has at least two. Write $y=L_1/h$, $x=L_0/h$. A positive path of $r$ jumps has reward at most $R+(r-1)/4$, so the second endpoint has total reward at most
$$
                     y-2(q_0/h-R) .
$$
If $y\to\infty$, (8) and $c(t)\ge .9\sqrt t$ give $t=O(y^{-2})$. Otherwise pass to finite limits denoted by the same letters, so $y\ge 2Q$. In either case, if the first endpoint has two jumps, $x\ge Q+1/4$ in the limit and
$$
                   t\le\left(\frac{1-Q-1/4}{.9(Q-1/4)}\right)^2
                                                          <1/500.
$$
By (9), monotonicity and concavity, retaining just its contribution to the symmetrized cost in (7) gives limiting cost per $h$ at least
$$
                  Q\,c(499/500)+\tfrac12 c(499/1000)>1 .
$$
Here $d_\nu=m$ for a two-jump path. This is impossible.

For an empty first positive list or a single jump, the reward bound at that endpoint is at most $R$, ruling out $y\to\infty$. If the first list is empty then (8) gives $t\le 1/(.81y^2)$ in the limit, and the limiting upper bound on reward is
$$
                         \frac{y-Q}{.81y^2}
                            \le\frac1{4\cdot.81Q}<.446 .
$$
For one jump we have $x\ge Q$ and $t\le (1-Q)^2/(.81(y-Q)^2)$. Thus the corresponding upper bound is
$$
        R+\frac{(1-Q)^2}{.81}\frac{y-Q-R}{(y-Q)^2}
                       \le R+\frac{(1-Q)^2}{4\cdot.81R}<.446.
$$
These inequalities follow by completing a square. The same certificate checks their strict numerical margins. This covers all cases, proving (1). $\square$

## 5. Scope and verification

The argument bounds even the positive-part relaxation after shortening the tests. In the actual square, [DigitPrices Theorem 2](DigitPrices.md) forces $S^*$ at losses tending to zero for $4\mid h$. The original pressure test uses every competitor by [OrderedPressure §1](OrderedPressure.md). Thus the bound applies also to strictly feasible competitors for the right trace. The proof bounds the required supply of ordered paths. It does not show that the optimizing laws are integral, or that loss between the two pressures must be discontinuous.

Run
~~~sh
python3 -B scripts/peak_paths/path_supply.py
~~~
In addition to the certificate the program independently checks (2) on 66,429 rows with entries in eighths, including 2,418 with weight above one. This last loop is a regression only.
