# Fixed rows on long chains and a bound for four columns

We use the finite lists and the meaning of saturation of [PairSteps §1](PairSteps.md). A block of rows ends at a low link, so it has one row or two. In [ShiftChains §2](ShiftChains.md) a single staircase was required along the whole chain. Here we allow arbitrary chains. At a strict increase of the first column, some diagonal starting in its **earlier** levels has to reach a block on a fixed finite list. We prove a simultaneous version for all these increases and for both ends of every chain.

On four columns this leaves isolated undetermined levels in two staircases. The sum of the widths of **all** their ranges is strictly less than one, even when the number of steps is large. In particular, on a chain of four columns with all relevant links low, the actual total first moment, in the price formula and to its $O(1/k)$ precision, has a cover by a fixed finite list of intervals of length strictly less than three. Translating the four centers one step changes the sum of location indices by four. Overlap between different intervals of the list or between choices from different chains is still possible.

## 1. Choosing whole rows simultaneously

Fix one of the angular vertices on the slice $S=S^*$ of [PairSteps Lemma 1](PairSteps.md), with all orders taken from its specified side. We work at an exact saturated law, so the pressure is $D_*$. As usual, take extra constant tails of fixed length as needed. In each chain of $m\ge3$ columns select a row of largest fee in each block, repeat it on the block, and then do both end replacements of [ShiftChains (2)](ShiftChains.md). Reflect all changes. Denote the resulting rows by $U(t)$, with block index $t$. In particular
$$
 \begin{gathered}
 U_i(t)\le U_i(t+1),\qquad U_i(t)\le U_{i+1}(t+1)\quad(i<m),\\
 x_t=U_1(t)=U_2(t+1),\qquad U_m(t)=U_{m-1}(t-1).
 \end{gathered}                                                     \tag{1}
$$
Call this the reduced law. For chains of one or two columns we can leave the law unchanged. Every fee $f=\tfrac12(\sum_{i=0}^m(U_{i+1}-U_i)^2-1)$, with endpoints $0,1$, has weakly increased. The reduced law is saturated and every positive-length event minimum is unchanged.

**Lemma 1.** For each reduced law one can mark blocks in all its chains of length at least three, with the following properties.

* All marked vectors $U(t)$ belong to a fixed finite list of algebraic vectors. In the original law the selected row in such a block is on a fixed finite list too. It agrees with $U(t)$ except possibly for replacement of the first entry by zero or the last entry by one.
* There exists a saturated reduced law arbitrarily close to the given one, with the same tight constraints in (1), in which every minimizing assignment on a positive-length event counts only marked blocks in these chains. Here we mark a block also for a count on its reflection. Conversely each marked block is counted by such an assignment.

All lists here are for a fixed seed and the fixed finite choices of radii, partitions and orders. We can work with the same marks for the two orientations of a chain.

**Proof.** Use the polytope of laws with the extra linear conditions of block constancy and (1). The vector of positive-length minima $g$ has only finitely many possibilities on the saturated set by [CutValues Theorem 1](CutValues.md). Classify a point $u$ of that set by its relatively open face, the sets of active assignments (minimizing at $u$) and the value of $g$. Let $K(u)$ be the space of directions parallel to this face annihilated by the differentials of **all** the active assignment costs. Further classify by the coordinates which vanish on $K(u)$, meaning that their coordinate linear forms are zero there. These are semialgebraic conditions. Each such coordinate of $u$ has just finitely many possible values on the class. Otherwise its image contains an interval. Choose a differentiable semialgebraic arc parametrized by this coordinate on a subinterval, using semialgebraic selection and piecewise smoothness. Each active cost is constant along it, so its tangent is in $K(u)$, contradicting the parametrization. The finite lists are algebraic by the fixed algebraic data and real quantifier elimination.

Choose a vector in $K(u)$ changing every coordinate that can change in this space, by avoiding finitely many proper subspaces. Use zero for a zero space. A sufficiently short straight displacement stays on the same relatively open face. All active costs are convex quadratics with zero derivative and no inactive cost becomes minimal. More precisely, no minimum decreases, so each positive-length minimum stays the same by saturation. An active cost counting any row that changes increases strictly, by the sum of squared consecutive differences with zero variation at both endpoints. Thus the surviving active assignments count only rows whose every coordinate is in the finite lists. These assignments are independent of the sufficiently small positive step length. Mark their blocks. In particular these assignments were already minimizing at $u$.

For the original law the same assignments have no larger cost, and the minimum at each event was the same. Thus each counted fee is unchanged from the original. Since the selected row was a maximum before the end replacements, its fee too was unchanged by those replacements. In the first replacement the gain is $(b-v)(b+v-p)$ for $b\ge\max(v,p)$, with the notation of ShiftChains §1. A nontrivial replacement with zero gain would require $v=0,p=b>0$. In the last replacement there is the reflected alternative. Consequently all the selected entries have the asserted finite lists. In particular this argument does not assume strict gain at a change from a zero or a one. $\square$

## 2. Earlier levels must reach a marked block

**Theorem 2.** With these simultaneous marks, suppose $x_s>x_{s-1}$. There are a marked block $t$ and a column $i$ with
$$
       s\le t\le s+m-2,\qquad t+2-s\le i\le m,\qquad
                     U_i(t)=x_{t+1-i}.                          \tag{2}
$$
In particular there is a path of consecutive equalities in the second comparison of (1) from the first column at $t+1-i$ to the indicated column at $t$. The result also holds in reversed time, reversing the columns and complementing all entries.

**Proof.** First use the nearby law of Lemma 1. The strict step persists and equalities of type (2) go back to the original reduced law, since the tight comparisons in (1) have not changed. For this part use the notation $x,U$ for the nearby law. We will add an arbitrarily early positive path as in [PairSteps §2](PairSteps.md), raising only the first column by choice and propagating the increases minimally. The resulting law need only satisfy the original comparisons.

Let $s_1\le s$ be the first positive index of $x$. Put $x'_{s_1-1}=\epsilon>0$ and use $x'_{j-1}=(x'_j)^2/(8m)$ back to an earlier fixed cutoff with zeros before that. Set $x'_j=x_j+K_j\epsilon$ for $s_1\le j<s$, with $K_{s_1-1}=1$ and increasing positive constants chosen below. Keep $x'_j=x_j$ at and after $s$. This is nondecreasing for small enough $\epsilon$ because of the strict step. Put
$$
                     U'_i(j)=\max(U_i(j),x'_{j+1-i}).             \tag{3}
$$
These entries satisfy both orders in (1) and are block constant. The old entries were already at least $x_{j+1-i}$. The first two columns become $x'_j,x'_{j-1}$.

For $j<s_1$ the old first two entries were zero. Increasing the first alone gains $(x'_j)^2$. All other increases cost at most $2(m-1)x'_{j-1}$ by the coordinate derivative bound. This leaves positive gain on every new positive block. For $s_1\le j<s$, the derivative in the first coordinate before the change is
$2x_j-x_{j-1}\ge x_j>0$. Choose $K_j x_j>2(m-1)K_{j-1}$ successively. Convexity and the same derivative bound again pay for all propagated increases. At $t\ge s$ any change for sufficiently small $\epsilon$ needs $t+1-i<s$, and also $U_i(t)=x_{t+1-i}$ by the finite list of entries. These are exactly the index and equality conditions in (2).

If (2) fails there is no minimizing assignment on any positive-length event counting a row with a possible fee loss. As in [PairSteps §3](PairSteps.md), charge the possible decreases first. The finite strict slacks for such assignments absorb them for small $\epsilon$. All other changes are nonnegative. On sufficiently early rows of the new prefix one gets a positive gain on a full path of consecutive slots on an open height interval. Indeed the rows can be taken arbitrarily early on this orbit by irrationality, with the marks at the common time inside the required interval. Choose the cutoff first, extending past entire blocks. Constant tails before the changes introduce no new minimum since any assignment of the old times extends to the extra zero times. If necessary extract the enlarged orders on the regular approach to the angular vertex. With fixed small $\epsilon$ the fee gain on the chosen path is bounded below by a positive constant, and every cut on that height interval counts at least one of its rows. Copy the changes by reflection. This contradicts the upper bound $D_*$ on the slice, including on the chosen side of the orders by [PairSteps §1](PairSteps.md).

Finally, the reflected block order is the reverse one by the link reflection $j\mapsto-j$, with row index $j\mapsto1-j$. On relabeling blocks by $t\mapsto-t$, use $U'_i(t)=1-U_{m+1-i}(-t)$ in the statement of (1). The two end equalities exchange, and the argument applies with the same marks. $\square$

For example, the first positive step $s$ gives an actual marked row with a zero in some column $i\ge2$ of the reduced law. The same assertion for a one holds from the other end. More generally the first coordinate of a marked block $t$ in (2) is at least $x_s$, and one of its later coordinates is at most $x_{s-1}$. This applies at every strict step even when several different staircases are present.

## 3. Four columns

On four columns write (1) as
$$
               U(t)=(x_t,x_{t-1},y_t,y_{t-1}),\qquad
                         x_{t-2}\le y_t .                         \tag{4}
$$
Both lists are nondecreasing. Let $B$ be a fixed finite set including $0,1$, all entries of marked rows of the reduced laws and their complements, for all choices of the finite data. Record which of the levels are in $B$ and their values, together with the marked blocks. A level outside $B$ will be called undetermined. This classification only gives necessary restrictions.

**Theorem 3.** Every undetermined $x_s$ satisfies
$$
 \begin{gathered}
      s,\ s+1\ \text{unmarked},\qquad s+2\ \text{marked},\\
        x_{s-1}=y_{s+1}<x_s<\min(x_{s+1},y_{s+2}).
 \end{gathered}                                                     \tag{5}
$$
All displayed neighbors of $x_s$ belong to $B$. Every undetermined $y_t$ satisfies
$$
 \begin{gathered}
      t,\ t+1\ \text{unmarked},\qquad t-1\ \text{marked},\\
        \max(y_{t-1},x_{t-2})<y_t<y_{t+1}=x_{t-1},
 \end{gathered}                                                     \tag{6}
$$
again with all displayed neighbors in $B$. The open intervals in (5) and (6) have pairwise disjoint interiors across **both** lists.

**Proof.** For the first occurrence $s$ of an undetermined value in $x$, the first two possible blocks of (2) are impossible since they contain this value. Thus $t=s+2$ and $i=4$ in (2). This gives the equality in (5) and puts $x_{s+1},y_{s+2}$ in $B$. By order and (4) it gives both strict upper bounds, so the occurrence is unique. Apply the same argument to $x'_s=1-y_{-s-1}$ and $y'_s=1-x_{-s-1}$ to obtain (6). Intervals from one list have disjoint interiors by monotonicity and isolation. Every interval in (5) lies between consecutive *determined* entries $y_{s+1},y_{s+2}$ of the other list, hence is disjoint from the interior of every interval in (6). $\square$

**Theorem 3, strict bounds.** For each undetermined $x_s$ put
$$
           a=x_{s-1}=y_{s+1},\qquad c=x_{s+1},\qquad d=y_{s+2}.
$$
Then
$$
       2c>x_{s+2}+d,\qquad c=\min(x_{s+2},y_{s+3}),
                  \qquad 2d>c+a .                              \tag{7}
$$
In particular $(c+a)/2<d<c$. Reversal gives
$y_{t-1}<x_{t-2}<(y_{t-1}+y_{t+1})/2$ at each undetermined $y_t$.

**Proof.** Use the nearby saturated law of Lemma 1 with its active assignments counting neither $s$ nor $s+1$. The marked entries at $s+2$ are unchanged. A sufficiently small perturbation cannot activate any previously inactive assignment if no minimum decreases. An increase of the fee at $s+2$, with no fee decrease outside $s,s+1$, would leave all three blocks uncounted at a saturated law. This is impossible by (2) since the strict step of $x$ at $s$ persists. The reasoning allows losses in $s,s+1$ since all assignments touching those blocks have strict slack on the positive-length events. Use reflection throughout.

Decrease $c$ slightly. This is admissible by (4) and $c>x_s$, and changes only blocks $s+1,s+2$. The derivative of the latter fee is $2c-x_{s+2}-d$. If nonpositive, the decrease gives strict gain by the quadratic term. Thus the derivative is positive. Increasing $c$ would then work if $c<\min(x_{s+2},y_{s+3})$. This proves the first two restrictions. Next decrease $d$ slightly, allowed since $d>x_s$ and $d>a$. In block $s+3$ the derivative in the last entry is $2d-y_{s+3}-1\le0$. The only other change is at $s+2$, with derivative $2d-c-a$. Again nonpositivity would give strict gain. The restrictions obtained at the nearby law pass back exactly since the entries at $s+2$ are fixed and the tight comparisons in (1) are the same. Reversing the columns and complementing gives the stated bounds on the other list. $\square$

It follows that the sum of widths is **strictly less than one**, uniformly over the finite data. Indeed, immediately to the right of any interval $(a,d)$ in (5) there is a gap. A later interval from $x$ starts at or above $c>d$. An interval from $y$ on the right has $t\ge s+3$ and starts at $x_{t-2}>y_{t-1}\ge d$. If there is no interval from $x$, every interval from $y$ starts strictly above zero. There are only finitely many choices of the endpoints. In particular for any fixed choices above the sum over **selected rows** of the two original middle columns varies over an interval of length strictly less than one, since these entries are $x_{t-1},y_t$. This is simultaneous control with no dependence on the profile radius in the width bound. It holds also when two-row blocks are present.

For the entire reduced law, each undetermined coordinate enters two consecutive blocks. There are at most three rows in any two consecutive blocks in this setting. Indeed the image under $+z$ of an open high interval is just after a site in low, at distance at most $e$. After one further shift, while the point is in low, its time coordinate stays fixed in the next slot. In the first of those slots, say $i$, its time is at most $-S_i+1$. The low upper endpoint in slot $i+1$ is $l-S_{i+2-q}>-S_i+1$ for $q\ge2$, and the lower endpoint is no larger. This verifies two successive low links on the regular approach. Therefore the sum of all four first moments of the reduced law varies over intervals of length strictly less than three, or strictly less than two when all the blocks in use are single rows. Here and below the sum of first moments differs from the negative sum of cumulative entries by a fixed constant on a common finite range with constant tails.

## 4. The original positions at an active price

Use the band $[\eta/\log k,c/\log k]$, $W=\sqrt{k/\log k}$, and the precision and both traces of [PairSteps §4](PairSteps.md). Work in the orientation of [LocalRows (4)](LocalRows.md), omitting chains whose first moment price terms are already $O(1/k)$. In this orientation we may work at an **original** saturated law $u$ satisfying the comparisons and those local inequalities exactly, at entrywise cost $O(1/W)$. Indeed take the nearby saturated set of PairSteps Lemma 1. Adjoin the linear conditions of the chosen cases of the minima and positive parts in LocalRows (4), using the original row laws before taking nearest points. There are finitely many choices of these conditions. At a nearest saturated point they hold to $O(1/W)$, so their intersection with the saturation requirements is nonempty for any recurring choice by compactness. [CutValues Lemma 2](CutValues.md) applies to that fixed system of lower bounds on convex quadratics and linear inequalities. Include fixed extra rows on the constant tails as needed. The resulting error in price is $O(1/k)$ since $|\Psi|\le C W/k$. This projection is only used for price.

For arbitrary $m\ge2$ let $b(j)$ be the end of the block containing $j$. With $r$ the first positive row of column one and $v$ the first full row of the last column, we have
$$
 u_1(j)=
 \begin{cases}
 0& j<r,\\
 u_2(b(j)+1)&j\ge r ,
 \end{cases}
 \qquad
             u_m(v-1)\le u_{m-1}(v-1).                            \tag{8}
$$
In fact $D_j=u_2(b(j)+1)$ dominates both $u_2(j)$ and $u_1(j)$ by the low link at the block end. Induct backwards from the full tail. If $u_1(j)>0$, its next value is positive so equals $D_{j+1}$. The single-coordinate upper limit in LocalRows (4) is now $D_j$ on either type of link. Hence
$$
             D_j-u_1(j)\le (u_2(j)-2u_1(j))_+ .
$$
A strict positive left side gives $D_j+u_1(j)\le u_2(j)$, impossible. The last assertion of (8) follows from the last-coordinate upper limit one at $v-1$.

**Corollary 4.** For an original chain of four columns with single-row blocks throughout the chosen profile and its adjacent blocks, the sum of the four first moments is in a fixed finite list of intervals of length strictly less than three, up to $O(1/W)$ error, in the active orientation. For three columns under the same link hypothesis the length bound is one. These lengths are in index steps.

**Proof.** Index blocks by the row number. For four columns record the data of §3, the two integers $r,v$ of (8), and the finite original values at the marks. Put $w_t=u_4(t)$. We have
$$
       u_2(t)=x_{t-1},\quad u_3(t)=y_t,\quad w_t\ge y_{t-1},
       \qquad w_t\in\{y_{t-1},1\}\ \text{at a mark }t .           \tag{9}
$$
For $0<\lambda<1$ write $i,j$ for the first indices of $x,y$ respectively with value at least $\lambda$, and $I,H$ for those of the original first and last columns. The four first indices are therefore
$$
                   I=\max(r,i),\qquad i+1,\qquad j,\qquad H .
$$
The integral of their sum over $\lambda$ is the sum of the means plus four, because the cumulative laws use offsets **strictly before** the row.

We use the following rule. At a marked $b$ with $y_{b-1}<\lambda$, either $w_b<\lambda$ and $H\ge b+1$, or $w_b=1$ and $H=v$ is fixed. In the latter case $v\le b$ and $w_{v-1}\le y_{v-1}\le y_{b-1}<\lambda$ by (8). Thus the possible equality exception in Lemma 1 matters. Also $H\le j+1$ by (9).

Work off the finite endpoints of the intervals in §3 and the fixed levels. The possibilities are as follows.

* If $\lambda$ is outside all the open intervals, $i,j$ are fixed. By Theorem 2 applied in reverse there is a marked $b\in[j-2,j]$ from the strict step at $j$. Use any such $b$ chosen by the marked list. The rule gives a fixed $H$ or limits it to $[j-1,j+1]$.
* In an interval of (5), $i=s$ or $s+1$, and $j=s+2$ is fixed, with this block marked. Here $H$ is fixed by the rule and $H\le j+1$. The first two entries together have range at most two.
* In an interval of (6), $i=t-1$ is fixed and $j=t$ or $t+1$. The mark $b=t-1$ has $y_{b-1}<\lambda$. Hence $H$ is fixed or lies in $[t,t+2]$, and the sum has range at most three.

Integration bounds the difference between any two possible sums by strictly less than three, since the range at most two applies on a set of length bounded away from zero. One can also integrate the listed lower and upper bounds on the finite subdivision to get covering intervals with algebraic endpoints.

On three columns write $p_t=u_2(t)$. These levels belong to a fixed finite list by [ShiftChains Theorem 1](ShiftChains.md), or by applying (2) with $x_t=p_{t+1}$, since either of the two possible marked blocks contains $x_s$. The first index of the original first column is fixed by (8). For $j$ the first index of $p$ reaching $\lambda$, the reversed test gives a marked $b\in[j-1,j]$. The same rule with $p$ in place of $y$ gives a fixed last index or puts it in $[j,j+1]$. This proves the shorter bound. $\square$

Within a chain the increments $\Psi$ differ by $O(1/k)$, so the sum used in the corollary suffices in [PricedRows (2)](PricedRows.md) up to price error $O(1/k)$, using [StepRecovery](StepRecovery.md). Reversing the orientation just reverses the signs of the offsets after the fixed reindexing. The strict bound of three for the original four columns is stated for the single-row case. Two-row blocks in §3 give that bound for the **reduced** law only. Neither this control nor the occurrence of marked blocks in general counts the simultaneous choices of the different chain translations.

## Replay

Run
~~~sh
python3 -B scripts/peak_paths/fixed_blocks.py
~~~
The exact checks test the two end replacements including their exceptional equality cases, the propagation (3), the local price rule and the passage bounds with marked blocks. The assertions about the pressure maximum, real-algebraic lists and actual optimizers are analytic.
