# Ordered cuts for the second phase

We give a pressure test retaining the order in which rows can supply adjacent gaps. Its finite version has two exact descriptions. One integrates a cut problem with signed weights. The other uses jumps of a corrective primitive. Positive row weights alone give an upper bound by ordinary vertex flows. The bounds apply to global competitors, including those with arbitrarily many small atoms.

## 1. Inputs and theorem

Fix a primitive ordinary even orbit as in [EvenReturns (1)](EvenReturns.md). Use
$$
 s=\sqrt3,\quad q=b-h,\quad l=1+s,\quad e=(b+sh)^{-1},\quad
 z=(p+e)/h,\quad hc-qp=1,\quad c-qz=le.
$$
Use $G,\mathcal Q,\Gamma,t^0$ from [ThinPressure (1)](ThinPressure.md) and put
$$
         J=1/(Ge^2)=2s/(sh-b),\qquad a=l-J .
$$
Here $J$ denotes a length, and $a>0$. Consider **any** sequence of packings of separation at least $t^0$ with bounded loss $\mathcal L_k$ of [DigitPrices](DigitPrices.md). Work after symmetry and extraction, including convergence of the bounded quantity $\Gamma$ for the actual separations. By [PressureRecovery §§1–2](PressureRecovery.md) and [ThinPressure §3](ThinPressure.md) the following data are available.

* In the limit take sites $X_i=(i+1/2)z-eS_i$ modulo one, up to a common half-period. Use that extra shift in all gap origins below if present. We have $S_{i+h}=S_i+1$, $S_{-1-i}=-S_i$ and $s_i=S_{i+1}-S_i\ge0$. In gap $i$ after $X_i$, write $y=(i+1/2)z+e\tau$ with
$$
 A_i=-S_i<\tau<B_i=l-S_{i-q}.
$$
The low part is $A_i<\tau<B_{i+1}$. The lift $(i+h,\tau-1)$ represents the same point. At the first or last endpoint of a gap our tests vanish.
* Adjust successive medians a bounded distance to exact chains of step $T$ as in PressureRecovery. On each chain starting at $C$ with $m$ columns, take the limiting positive mass fractions $u_t(j)$ strictly before each offset $j$ in the respective columns, for $1\le t\le m$. Add $u_0=0,u_{m+1}=1$. The row at $y_j=\lim TC/N+jz\bmod1$ has signed weight
$$
                 f_j=\frac12\left(\sum_{t=0}^{m}
                      (u_{t+1}(j)-u_t(j))^2-1\right).
$$
Use all chains, including the reflected ones. The sum of the absolute weights is finite by the bounded first moments. Write a row in a gap as $(i,\tau,f)$ and take all its lifts. Rows on sites may be discarded. All sums over rows on the circle use each row just once unless lifts are specified.

For $x\in\mathbb R$ write $p(x)=\max\{i:S_i\le x\}$ and set
$$
        P=p(x)+1,\qquad R=p(x+a)+q,\qquad I_x=[P,R]\cap\mathbb Z .
$$
Use the following rule on a finite list of rows. Keep all lifts with $i\in I_x$ and $-x<\tau<J-x$. Take nondecreasing cuts
$$
              -x=t_{P-1}\le t_P\le\cdots\le t_R=J-x .
$$
Minimize the sum of the weights of the retained lifts for which
$$
                         t_{i-1}\le\tau<t_i.                       \tag{1}
$$
Call the answer $g(x)$. Omit exceptional $x$ where a row lies on the outer time boundary. An internal cut equal to a row time can be moved slightly down, moving tied cuts together. For summable lists use the limit from finite truncations. This limit is uniform off the exceptional set since a single row has a bounded number of relevant lifts. All answers are periodic of period one.

**Theorem 1.** In the above setting
$$
                    \lim\frac{\Gamma}{Ge}\le
                            \int_0^1 g(x)\,dx .                     \tag{2}
$$
The integral is the exact infimum over the full class of tests in §2. For nonnegative weights $g(x)$ is the maximum amount that can be sent through **every consecutive slot** in $I_x$, using nodes of the indicated capacities with nondecreasing $\tau$ along each path. Thus replacing $f$ by $f_+$ gives a flow upper bound. A bound by the minimum total capacity in a slot can be strictly weaker. For example, with one unit row in each of two consecutive slots, an inversion of their times blocks every path through them even when both are in the time interval.

For a fixed finite pattern the right side of (2) is piecewise affine in the gap parameters and row coordinates, keeping row weights fixed. Indeed partition by the order of all relevant times in each lift, then by the order in $[0,1]$ of the events $S_i,S_i-a,-\tau,J-\tau$ and the endpoints. Between events the minimizing sum is a fixed minimum of finitely many sums of weights. In particular the formula does not require a discretization of the time interval. At equality of two times use (1) itself. The value need not be obtained by perturbing times in every possible direction.

## 2. Cutting at all heights

Allow continuous piecewise linear functions $U_i$ with finitely many pieces per period and
$$
 \begin{gathered}
  U_{i+h}(\tau)=U_i(\tau+1),\qquad U_i\ge U_{i-1},
                      \qquad U_i'\le1,\\
  U_i=0\quad(\tau\le A_i),\qquad U_i=J\quad(\tau\ge B_{i+1}).
 \end{gathered}                                                     \tag{3}
$$
By using distant indices in the comparison, $0\le U_i\le J$. Set
$$
      C(y)=Ge(U_i(\tau)-U_{i-1}(\tau)),\qquad w(y)=G U_i'(\tau)
$$
in gap $i$. As in [NineTests §1](NineTests.md), $C\ge0$ is Lipschitz, zero at all sites, $C'=w-w(\cdot-z)$ and $\int C=Ge^2J=1$. Indeed, shifting back keeps $\tau$ in gap $i-1$ or reaches high where $w=0$. In the latter case $U_{i-1}'=0$ as well. Extend the differences by zero and integrate the telescope on the line for the mean. We have $w=0$ a.e. on high and $w\le G$. Negative slopes are allowed here. In the proof of [ThinPressure (9)](ThinPressure.md) the only estimate involving the sign is $\int wV\le G\int_{\rm low}V$ for $V\ge0$ a.e. on low. All constants for the cutoff and equidistribution arguments may depend on the individual test. Thus
$$
                \lim\Gamma/(Ge)\le
                     \sum_{\rm rows} f\,(U_i-U_{i-1})(\tau).       \tag{4}
$$
The same proof applies at bounded loss by the moment and mass bounds of PressureRecovery (3)–(4). In particular it imposes no small-loss restriction on the $S_i$.

We first prove the exact infimum in (4) on finite lists. For any (3) use the variable $W_i(\tau)=U_i(\tau)-\tau$, nonincreasing in $\tau$ and nondecreasing in $i$. Write the difference as the integral in $x$ of the difference of the two indicators $\mathbf1_{W_i(\tau)>x}$. It is supported in $-\tau\le x\le J-\tau$. For $-x<\tau<J-x$ the indicator is zero when $i<P$ and one when $i\ge R$, up to null sets of $x$. Indeed $W_i(\tau)\le S_i$ when $\tau>A_i$, and $W_i(\tau)\ge S_{i-q+1}-a$ when $\tau<B_{i+1}$. The other sides follow from the constant values in (3). Thus at the finitely many times in question these indicators give a cut as in (1), with the same convention at ties. Integrating over $x\bmod1$ with all lifts now gives a lower bound by the integral of $g$.

Conversely, choose minimizing cuts for each $x$, extended by the two endpoint values beyond the active slots. Use $t_{i+h}(x+1)=t_i(x)-1$. One can choose these piecewise affine with **nonzero** slope on each open piece. Indeed split where the slots or retained rows change. On each piece keep a fixed minimizing rank for each cut among the ordered distinct times. For interior cuts use affine interpolation strictly inside the chosen open intervals. If both ends of an interval are constant, use a short affine movement inside it. Cuts of the same rank can coincide. The two outer values have slope $-1$. Set
$$
           U_i(\tau)=\int_{-\tau}^{J-\tau}
                         \mathbf1_{\tau<t_i(x)}\,dx .              \tag{5}
$$
These functions are continuous piecewise linear by the nonzero slopes. Only bounded ranges of $x$ matter for each gap. Increasing $\tau$ by $\epsilon$ can add at most $\epsilon$ from the left end and the integrand decreases on the common domain. This proves the slope bound. For $\tau\le A_i$, $x\ge-\tau$ implies $p(x)\ge i$, so that the integral vanishes. For $\tau\ge B_{i+1}$, $x<J-\tau$ implies $p(x+a)\le i-q$, so (5) gives $J$. The order and lift rules give the remaining conditions of (3). Integrating the differences in (5) gives the claimed minimum. Passing to summable lists costs at most $J$ times the absolute tail in (4) and a bounded multiple of that tail on the cut side.

For nonnegative weights use the finite graph with arcs from a node to all nodes at least as late in the next slot, with all nodes in the first and last slots attached to the source and sink respectively. An ordered path is hit by (1) at the first index where $\tau_i<t_i$. Conversely, after deleting any vertex cut, choose in each slot the earliest surviving time at least as large as the preceding choice, starting at $-x$. If no such time exists, choose $J-x$ and keep it. The last choice must be $J-x$, and every charged node was deleted. The vertex form of the max-flow min-cut theorem proves the claim, or one may split each vertex with a single arc of its capacity. Use the supremum over finite lists for countably many nonnegative rows. This proves Theorem 1. $\square$

## 3. The finite dual in terms of the corrective primitive

Here and in §4 take finitely many rows. Make a common subdivision of the time line invariant under translation by one, using $A_i,B_i$ and the times of every lifted row. It has finitely many cells modulo one. A point $p=(i,\tau_p)$ of the subdivision **strictly inside** a gap has bound $f_p$ equal to the sum of the weights of the rows there, zero if none. All arrays are taken with $(i+h,\tau-1)$ identified with $(i,\tau)$. Sums over gaps or points use one period. Define
$$
 \begin{gathered}
  D_i(\tau)=\sum_{A_i<\tau_p<\tau} w_p,\qquad
  V_i(\tau)=H_i+D_i(\tau)-D_{i+1}(\tau)
                 \quad (A_i<\tau<B_{i+1}),\\
  w_p\le f_p,\qquad V_i\ge0\ \text{on open cells}.
 \end{gathered}                                                    \tag{6}
$$
The sum defining $D_i$ uses only gap $i$. Both $H_i$ and $w_p$ are real, with no additional sign restrictions. In particular an uncharged point may have an upward step.

**Proposition 2.** The integral in (2) equals the maximum under (6) of
$$
                 J\sum_i H_i-\sum_i\int_{A_i}^{B_{i+1}}V_i(\tau)\,d\tau.
                                                                     \tag{7}
$$
In fact $V_i$ is the increment under $y\mapsto y+z$ on low of a function of the form
$$
          \phi_i(\tau)=\sigma\tau+v_i-D_i(\tau),\qquad
        \sigma=\sum_i H_i,\quad v_{i+1}-v_i=H_i .
$$
Its values can reset at every site. The lift is consistent because $v_{i+h}=v_i+\sigma$.

**Proof.** Interpolating (3) on the common subdivision leaves all terms of (4) unchanged. Equivalently choose nonnegative amounts $\nu_{i,L}$ for cells $L$ of $(A_i,B_{i+1})$, with
$$
              \sum_L\nu_{i,L}=B_{i+1}-A_i-J
                              =a+S_i-S_{i-q+1}.
$$
In increasing time order the increment of $U_i$ on such a cell is $|L|-\nu_{i,L}$. Extend $\nu_i$ as a measure of constant density on each indicated cell, zero elsewhere. At any internal point $p$ of gap $i$ the difference $U_i-U_{i-1}$ is
$$
 c_p=r_p+\nu_i((\tau_p,\infty))-\nu_{i-1}((\tau_p,\infty)),\qquad
 r_p=(B_i-\max(A_{i-1},\tau_p))_+-(B_{i+1}-\tau_p)_+ .
$$
This follows by integrating both derivatives back from height $J$. The order is exactly $c_p\ge0$, since outside the gap both functions coincide and between points one interpolates. The test class is nonempty, for instance by the ramps $\min(J,(\tau+S_i)_+)$.

Expanding (7) gives $\sum_p r_p w_p-\sum_i(B_{i+1}-A_i-J)H_i$. Add $\sum_i\int V_i\,d\nu_i$ and the terms in $H$ cancel, leaving $\sum_p c_pw_p$. Maximizing this over $w_p\le f_p$ gives the objective of (4) if every $c_p\ge0$, and infinity otherwise. These are precisely the dual constraints, the equalities of total masses coming from the unrestricted $H_i$. The primal is feasible by enlarging $H_i$ and has a finite upper bound by the displayed ramps. Finite linear programming duality now proves the formula. $\square$

This calculation also quantifies which order data can affect the value. In any fixed order of the subdivision the feasible set (6) is independent of its cell lengths. The objective is affine in those lengths. Consequently the value is convex there, including along a simultaneous motion of all sites and row times preserving this order. For fixed weights it is piecewise affine with a finite family of affine functions on that region, since the feasible polyhedron contains no line. Indeed any line must have all $w_p$ fixed by their upper bounds and then all $H_i$ fixed by their lower bounds.

## 4. A packing of paths for nonnegative rows

For nonnegative rows there is a version with no integral over auxiliary cuts. Take paths using one row in each of a string of slots $i,\ldots,j$, at nondecreasing times $\tau_i,\ldots,\tau_j$. Count paths modulo the common lift. Assign nonnegative weights to paths, with total at any row at most its capacity, counting multiplicity. The reward per unit weight is
$$
       \left[\min(J-\tau_j,S_{j-q+1}-a)
                       -\max(-\tau_i,S_{i-1})\right]_+.            \tag{8}
$$
Only paths with positive reward are needed. They have bounded length since the gap intervals translate down by one per turn.

**Proposition 3.** The maximum sum of rewards, with the indicated weights, equals the integral in (2).

**Proof.** Use variables $W_i(\tau)=U_i(\tau)-\tau$ on the finite table, retaining the two indices $i-1,i$ at each row in slot $i$. On this table impose the order
$$
 W_b(v)\ge W_c(u)\quad\text{if } b\ge c,\ v\le u,
$$
also between lifted copies, and the bounds
$$
  [S_{b-q+1}-a]_{v}\le W_b(v)\le[S_b]_{v},
       \qquad [r]_v=\max(-v,\min(J-v,r)).
$$
These are necessary by (3). They suffice. Extend by taking at each missing point the maximum of the lower bound and every prescribed value preceding it in the order. The bounds themselves respect the order and lift rule $W_{b+h}(v-1)=W_b(v)+1$. Only finitely many lifted points can be relevant on any bounded range of indices and times, since a preceding index bounds the lift above and a preceding time bounds it below. On the common subdivision interpolate the extended values linearly. This preserves both orders, both bounds and the lift, and $W+\tau$ satisfies (3). Here the subdivision includes all breaks of the clipping bounds by the formulas for $A_i,B_i$. On the prescribed table there are only finitely many comparisons up to the common lift for the same two bounds on the relative lift.

The finite minimization of $\sum f_p(W_i-W_{i-1})(\tau_p)$ on this table has the following flow dual. A row is a paid arc from $(i-1,\tau_p)$ to $(i,\tau_p)$ of capacity $f_p$. Allow free arcs from a later point in the displayed order to an earlier one. They go back in slot and forward in time, allowing equality in either. A path earns the lower bound at its end minus the upper bound at its start, in the actual lifts used. A cycle earns its winding number in the slot direction. To see the dual directly, initially send the entire $f_p$ on each paid arc, contributing the difference of endpoint variables times this amount. Subtract nonnegative multiples of the order inequalities from the objective. Each subtraction is exactly a free arc, with contribution equal to its flow times the end variable minus the start variable, accounting for the lifts. The reverse arc of a paid arc is always free, so imposing the paid capacities as upper bounds instead of equalities gives the same optimum by cancellation. At starts and ends subtract nonnegative multiples of the upper-bound slack and lower-bound slack respectively. Cancellation of variable coefficients gives conservation with these starts and ends. The lift adds exactly the constant shift per turn. This is the ordinary finite linear programming dual, with path and cycle decomposition by following positive flows and subtracting the minimum amount until an arc, start or end is exhausted.

No cycle can earn positively since time never decreases and a positive turn lowers time by one per turn. A path with final slot no larger than its initial one earns at most zero by the order of the bounds. Otherwise remove backtracking by keeping one forward crossing of each intervening slot in order, for example the first such crossings. The new starting time is no earlier and the new ending time no later. Its reward can only increase. A positive difference of the two clipped bounds for such a path is exactly (8), since the end time is no smaller than the start time. Conversely a path in (8) uses free arcs at the same index to advance time between crossings. Thus the reduction has neither lost a positive reward nor increased the maximum. Finite duality proves the proposition. $\square$

The equivalence in this section concerns nonnegative capacities. In particular, a positive-part relaxation allowing extra flow through a row with a negative penalty need not give the exact signed pressure. The next issue is to distinguish a table optimum from a configuration on the two physical grids.

## 5. An order obstruction and a count of actual links

Suppose $q\ge3$. Set $q'=q-2$, $S_i'=S_{i-1}$. Define
$$
          K=\max_{i\le j}
       \frac{\min(J,(S_{j-q+2}-S_{i-2}-a)_+)}{j-i+1}.
$$
Use any subsequence as in §1 and denote by $m_*$ the number of its chains, counting both halves. Then
$$
               \lim\frac{\Gamma}{Ge}\le K(h-m_*).                 \tag{9}
$$
The count $h-m_*$ is exactly the number of successive advances of the medians that are $T+O(1)$ on the extracted sequence, with all other signed margins divergent.

To prove (9), apply (3) with $q',S'$ in place of $q,S$. This shortens gap $i$ to $(-S_{i-1},l-S_{i-q+1})$. The new tests satisfy the original conditions and charge neither high nor its image under addition of $z$. In this smaller class $K$ is the **least possible** uniform upper bound on $U_i-U_{i-1}$. For necessity telescope over $i,\ldots,j$, using the clipped bounds in Proposition 3. The maximum over $\tau$ of the clipped lower bound on $W_j$ minus the clipped upper bound on $W_{i-1}$ is exactly the numerator in $K$. For sufficiency take
$$
            W_i(\tau)=\min_{c\le i}
                      \{[S_{c-1}]_\tau+(i-c)K\},\qquad U_i=W_i+\tau .
$$
Only boundedly many terms matter since $K>0$ and the clipping width is $J$. The value lies between the required bounds by the definition of $K$. It is nonincreasing in time and has increments in $i$ between zero and $K$, by the running minimum formula and monotonicity of the clipped upper bounds. This verifies (3) for the shortened class. Now use the descending intervals of ThinPressure Lemma 2. At every charged row we have $u_{t+1}(j+1)\ge u_t(j)$ since the conjugate is off high. Thus the descending intervals for a given pair of columns have disjoint interiors. Their lengths bound $f_j^+$ in sum, by the crossing count in that lemma. There are $h-m_*$ pairs, giving (9).

For instance, since a positive numerator requires at least $q-2$ slots and $S_{j-q+2}-S_{i-2}\le1$ up to $h$ steps of $S$, the inequality
$$
          K\le\max_{m\ge1}\frac{\min(J,(m-a)_+)}{q-2+(m-1)h}
$$
follows by grouping the possible numbers of steps in $((m-1)h,mh]$. Along the large orders of ExtraRows (2), the maximum is at $m=1$ for all sufficiently large $h$. Indeed $(q-2)/h\to\sqrt3-1$, the first ratio times $h$ is above $1.35$, the second below $1.17$ and the others below $1.02$. Hence **at least $q-2$ distinct advances** must stay within a bounded number of steps of $T$ for every bounded-loss competitor at $t(1)$. This statement has uniform constants at each fixed seed by contradiction and extraction. It constrains actual indices, even when more gaps have zero limiting high length.

There is a stronger consequence at the lowest prices. Take $4\mid h$ and loss limsup strictly less than $\min(1/15,\min_{i<h/2}|b_i|)$ of DigitPrices (2). With $R_0=(s-1)/2$, the nonzero steps in $S$ are alternately $R_0$ and $1/2-R_0$, at distances $h/4$ apart by DigitPrices (4) and reflection. For these data
$$
            \limsup\frac{\Gamma}{Ge}\le hK\le\frac{\sqrt3}{2}+o_h(1).
                                                                    \tag{10}
$$
Indeed $t\ge1$ nonzero steps require at least $q-2+(t-1)h/4$ slots. Their sum is at most $\lfloor t/2\rfloor/2+(t\bmod2)R_0$. Drop $a$ and cap by $l$. Among $t=1,\ldots,10$ the largest limiting ratio is $(2+R_0)/(s-1+2)=s/2$ at $t=9$, by substitution. For $t\ge11$ the ratio is at most $l/(s-1+10/4)<s/2$. This estimate concerns the limit at each fixed seed followed by increasing order. Its purpose is to detect obstructions to passing through all slots in order.

## 6. Verification and scope

Run

~~~sh
python3 -B scripts/peak_paths/ordered_pressure.py
~~~

The integer regression compares vertex cuts with an independent exhaustive path packing on 1,200 small tables, including signed, periodic and coincident rows. It checks the dual test on all time cells. There are 469 positive flows, 775 strict improvements on optimizing one entire slot at a time and 1,044 strict signed improvements on the positive-part relaxation. These are artificial test data. None are counted as optimal square configurations.

For a jump proof one still needs competition at the **same finite spacing**. In particular an ordered path passing through several equal times may fail to persist after separating the corresponding rows on an actual grid. The next comparison should address the finite-grid signs at these equalities before using a pressure table for a lower bound.
