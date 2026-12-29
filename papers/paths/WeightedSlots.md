# A weighted row estimate that excludes a return digit at pressure one

Changing density in the cumulative mass coordinate gives a sharp estimate for a list of rows of total cost between $1$ and $1.3661$. At the pressure of [ExtraRows](ExtraRows.md) the estimate puts a fixed proportion of the return coordinates below $R-(2-\sqrt3)=.09807621\ldots$. This excludes the cheapest one-digit return on the left.

## 1. Scope and conclusions

Use a primitive ordinary even order $h=2r$ as in [EvenReturns (1)](EvenReturns.md). Write
$$
 s=\sqrt3,\quad q=b-h,\quad L=q-2,\quad e=(b+sh)^{-1},
 \quad R=(s-1)/2,\quad d_0=2-s,\quad a=1+s-2s/(sh-b).
$$
Assume $h/L<1.3661$ and $L>0$, as holds for every sufficiently large order. Fix the seed when taking the grid limit. For the ordinary integral of [OrderedPressure §1](OrderedPressure.md) write
$$
 \mathcal D=\int_0^1 g(x)\,dx,\qquad
 u=\operatorname*{ess\,sup}_x g(x),\qquad
 z_0=\frac{.3661}{1.115}.
$$
We allow its extracted summable lists, finite regular lists and their closures from a specified side. For the last interpretation require the same order, memberships and reflection on approach as in [OppositeFlows](OppositeFlows.md), now with general limiting sites $S$.

**Theorem 1.** One has $u\le1+z_0^2<1.108$. If $\mathcal D\ge1$, then $u>1$ and, after choosing one of the two reflected half lists,
$$
             x_i=2S_i,\qquad
     x_{(L-1)/2}+a\le\frac{z_0^2}{1+z_0^2}<.0974 .             \tag{1}
$$
Changing the half list replaces $x_i$ by $1-x_{r-1-i}$. More precisely, once $u>1$ one can make this choice so that
$$
    \mathcal D\le 1+(u-1)
        \left[1-(1+z_0^{-2})\min(1,x_{(L-1)/2}+a)\right] .      \tag{2}
$$
For example a level with $a\ge .0974$ cannot reach pressure one at bounded loss, regardless of the angles.

**Theorem 2.** For every sufficiently large order, with the normalized loss $\mathcal L_k$ of [DigitPrices](DigitPrices.md), every sequence of packings with $\delta(Y)\ge t(1)$ satisfies
$$
                 \liminf_{k\to\infty}\mathcal L_k(Y)\ge .311 h . \tag{3}
$$
For a bounded-loss sequence the limiting coordinates obey (1), and each of the first $(L+1)/2$ indicated positions requires at least two nonzero digits. For $0<a<1/1500$ the pressure is internal and (3) holds in particular for the closed optimum and the right trace. In the units of [ExtraRows (2)](ExtraRows.md) the lower bound becomes $.311c_1/32$ in place of $c_1/800$. This measures a total decrease. It assigns no part of it to jumps.

## 2. A finite row inequality

Put $C=223/200$ and $B=13661/10000$. Let $W$ on $[0,1]$ be the increasing piecewise affine function with knots at thirds and values
$$
                    0,\quad C/3,\quad 1-C/3,\quad 1 .
$$
Its slopes are $C,.77,C$. For a finite list of rows $0=u_0,u_1,\ldots,u_m,u_{m+1}=1$ with entries in $[0,1]$ let
$$
  f=\tfrac12\left(\sum_i(u_{i+1}-u_i)^2-1\right),\qquad
  c=\sum_i(W(u_i)-W(u_{i+1}))_+
$$
in each row. Use $b'$ for the sum of the $c$'s.

**Lemma 3.** For $b'\le B$,
$$
                \sum f_+ \le 1+((b'-1)_+/C)^2 .                 \tag{4}
$$
If $b'<1$ the sum is strictly below one. For $1\le b'\le B$ equality in (4) is possible, by using the rows with internal entries $(1,0)$ and $((b'-1)/C,0)$.

**Proof.** Discard nonpositive fees and prove the upper bound for the signed sum on every finite list. Use the variables $v_i=W(u_i)$ in the product of the rows. Specify a knot interval for every variable and a weak order for each adjacent pair in a row. On the resulting polytope the cost is affine and the signed sum is convex. At fixed total cost a maximum occurs at a vertex of the section. A level away from the knots is in a run of equal adjacent entries, allowing singleton runs. Two different such runs could be varied independently before fixing the total cost. Thus at most one run in the entire list is off the knots, and if it occurs its cost coefficient is nonzero. It is a local maximum or minimum.

Collapse equal runs and remove every interior entry on a monotone triple. This preserves cost and can only increase the signed sum by merging two steps of the same sign. A reduced row is a sequence of strictly decreasing pairs separated by strict increases, with external values zero and one. An empty row has fee zero. At most one pair in the entire list can contain a non-knot entry. Every other pair costs at least $77/300$, so there are at most five such other pairs.

It suffices to check all knot lists of cost at most $B$ and the lists with one free entry at total cost $1$ or $B$. Indeed when varying that entry in its knot interval with the adjacent orders maintained, the ends are knots or equalities with knots. Regarding the entry in the original $u$ coordinate, the coefficient of its square in the signed sum is one. The squared coefficient of the cost divided by $C^2$ is at most one. Thus the signed sum minus the right side of (4) is convex on each of the pieces cut out by total cost $1$ and $B$. For costs below one the right side is constant, and strict inequality follows by interpolation with the strict knot check at the lower end.

Here are the exact finite checks in [weighted_slots.py](../../scripts/peak_paths/weighted_slots.py).

* Starting from the empty row, append each knot descent that starts strictly above the previous low, stopping at budget $B$. Include every prefix. There are 64 rows. At each possible total cost retain the largest signed sum of up to five such rows by addition starting with cost and sum zero. There are 14 costs, with the required inequalities including strictness below one.
* At the two budget ends take a row consisting of a left and a right knot string from the 64, with a descent to be inserted between them. These strings are chosen independently, since deleting a descent need not leave a valid row. Subtract the two costs and a cost from the aggregate table. For each positive remainder prescribe either end of the inserted descent to be a knot. The other end is determined by adding or subtracting the remainder in the $W$ coordinate. Test the two neighboring comparisons and add the aggregate fee. Entries at zero or one are already covered by the knot lists.

The numbers of tested insertions and the maxima, including the pure knot comparisons, are
$$
 \begin{array}{c|r|c}
  1&332&1\\
  B&1640&137725421/124322500
 \end{array}
$$
as required. All checks are rational. For a summable list the weak bound follows by taking finite subsets. For strictness at a fixed budget below one, the preceding reductions bound the number of nonempty rows and their lengths uniformly. Allowing weak comparisons gives a compact problem of cost at most that budget, on which every finite list satisfies strict inequality. $\square$

## 3. Two budgets on the slots

Work modulo the lift of the slots. At every low row write $c$ for its cost in §2 and $c^0$ for the same cost with $W(t)=t$. Sum these over all low rows of slot $i$ to get $b_i^W,b_i^0$, respectively. Write $m_*$ for the number of chains counting reflections. At each adjacent column pair the open descending intervals of low rows have disjoint interiors, since the next cumulative value in the next column is at least the current value in this column, and the cumulative entries are nondecreasing. Applying the two probability densities $W'$ and $1$ gives
$$
    \sum_{i\bmod h} b_i^W\le h-m_* ,\qquad
    \sum_{i\bmod h} b_i^0\le h-m_*,\qquad b_i^W\ge .77 b_i^0 .    \tag{5}
$$
At a site or high endpoint one can simply omit the corresponding row if low membership is unavailable. We only need rows strictly in low, or low on the side of approach.

For a nonevent height $x$ put $j(x)=p(x)+1$ as in OrderedPressure. For **every** integer
$$
                     j(x)\le j\le j(x+a)
$$
each of the $L$ slots $j+1,\ldots,j+L$ has total positive low fee at least $g(x)_+$. These are interior slots. Indeed assign the full time interval to just that slot $i$. All eligible marks there are low since
$$
              \tau>-x>-S_i,\qquad
              \tau<J-x=1+s-a-x\le 1+s-S_{i+1-q}.
$$
The strict margins give the same assertion on a specified side. This uses the original signed test, hence allows other rows of negative fee. By [PathSupply (2)](PathSupply.md) and subadditivity of $\lfloor t\rfloor+\sqrt{\{t\}}$ each such slot has
$$
        b_i^0\ge\sqrt{g(x)_+},\qquad
        b_i^0\ge 1+\sqrt{g(x)-1}\quad(1\le g(x)\le2).
$$
In particular $g(x)<2$ as $2L>h$. From the $W$ budget at least one of these $L$ slots has $b_i^W<B$. Hence $u\le1+z_0^2$ by (4). If $u=1+t^2$ with $t\ge0$, take heights with $g(x)\to u$ and a fixed start $j$ modulo $h$ on a subsequence. On the resulting peak interval of slots the two lower bounds are
$$
                    b_i^0\ge 1+t,\qquad b_i^W\ge1+Ct .           \tag{6}
$$
For $t>0$ the second follows by (4) if $b_i^W\le B$, and otherwise by $1+Ct\le B$. At $t=0$ use the strict part of the lemma.

The reflected height $-a-x$ has the same minimum and gives the reflected start $-j$. In fact $j(-x)=-j(x)$ off the events, and negation of row phases acts by $(i,\tau)\mapsto(q-1-i,1+s-\tau)$. It reverses the order of the slots and the interval of times. Internal cuts may be taken away from the marks for finite lists. The assertion passes to summable lists by truncation in reflected pairs. This also proves (6) on the reflected peak interval.

## 4. Counting the slots away from the peak

The circular distance between the two peak starts must be **less** than $h-L$. Otherwise the two length-$L$ intervals cover every slot, contradicting (5) and (6). Thus modulo $h$ we can choose the origin of the half list so that the peak start is within $(h-L)/2$ of $h/2$. The other choice amounts to $S'_i=S_{i+r}-1/2$, with corresponding lift changes. This leaves the budgets unchanged and sends $x_i$ to $1-x_{r-1-i}$.

Consider any other height having an allowed start at circular distance $r'$ from $h/2$ with $r'\ge(h-L)/2$. Together with its reflection and just **one** peak interval it covers every slot. To see this, put the three starts in coordinates relative to $h/2$. They are $-r',p',r'$ with $|p'|<(h-L)/2$. The two inner gaps are at most $h/2+(h-L)/2<L$, since $L>2h/3$, and the remaining gap is at most $h-2r'\le L$. This includes the case of a coincident reflected pair.

With $v=g(x)_+$ at the other height, the $h-L$ slots outside the peak each cost at least $\sqrt v$ in the ordinary budget and $.77\sqrt v$ in the weighted one. If $t=0$, (5) gives $\sqrt v\le1-m_* /(h-L)<1$. For $t>0$, with $b_0=.3661$,
$$
       \sqrt v \le 1-t/b_0,\qquad
       .77\sqrt v\le 1-t/z_0,\qquad
                     v\le 1-t^2/z_0^2 .                          \tag{7}
$$
Indeed $(h-L)/L<b_0$. For the last bound use the first inequality when $t\le .1$, since $2/b_0-.1/b_0^2\ge .1/z_0^2$. For $t\ge .1$ use the second one, since $z_0-.1\le .77^2(z_0+.1)$.

Put $i_0=(L-1)/2$, an integer because $q$ is odd. At every nonevent height in $(-S_{i_0}-a,S_{i_0})$, the allowed start interval meets $[-i_0,i_0]$. Its left end is at most $i_0$ and its right end at least $-i_0$, by reflection. This works even when $S_{i_0}=0$. Such a start meets the condition for (7). The measure of these heights modulo one is $m=\min(1,x_{i_0}+a)>0$. If $u=1$ the strict deficit there gives $\mathcal D<1$. Otherwise for $u>1$ we have
$$
           \mathcal D\le(1-m)(1+t^2)+m(1-t^2/z_0^2).
$$
This proves (2) and then (1). $\square$

## 5. Prices of the excluded digits

For (3) pass to a subsequence with bounded normalized loss, as otherwise the lower bound follows at once on any subsequence tending to infinite loss. [OrderedPressure Theorem 1](OrderedPressure.md) gives $\mathcal D\ge1$ for the extracted data, using actual separation. The half-list choice preserves the sum of the least prices by [DigitPrices (11)](DigitPrices.md). Write $\alpha=s/6$, $\beta=(3+s)/6$. For $i\le i_0$ the limiting coordinate satisfies
$$
            x_i<.0974<R-d_0.
$$
In the finite expansion of DigitPrices its first digit is $-1$ and the next nonzero digit exists and is also negative. Indeed the remaining sum must be negative and a leading positive digit cannot be canceled by the negative tail, since $d_0/(1-d_0)<1$. Its quadratic form satisfies $Q\ge2$. For two nonzero digits use their equal sign. If the sum of the squares of the digits is at least four use [DigitPrices (10)](DigitPrices.md). For three unit digits at positions separated by gaps $m,n\ge1$ the smallest possible form is
$$
             3-2d_0^m-2d_0^n+2d_0^{m+n}\ge3-4d_0+2d_0^2>2.
$$
Here the alternating signs minimize by comparing the three cross terms.

Substituting in DigitPrices (2), using $2\alpha+\beta d_0=\beta$, gives
$$
 E_i(x_i)\ge \beta+e d_0\big(2+4i+(4i+2-h)_+\big)
                                  -(he-\alpha)R^2 .
$$
Indeed the combined term with coefficient $he-\alpha$ is $(he-\alpha)(x_i^2-R^2)$. As $h$ increases in the strip, $he\to\alpha$, $i_0/h\to R$. Divide the sum of this lower bound by $h$. Its limit is
$$
        \beta R+2\alpha d_0\big(R^2+(R-1/4)^2\big)>.311 .
$$
The other least prices are nonnegative. This proves (3) by DigitPrices Theorem 1. No rate uniform in the seed for the grid limit was used. Internal feasibility and the matching order of the upper estimate are given by [ExtraRows Theorem 1](ExtraRows.md). As the comparison includes arbitrary packings, strictly feasible packings tending to the trace obey the same lower bound. $\square$

### Replay

From the repository root run

~~~sh
python3 -B scripts/peak_paths/weighted_slots.py
~~~

The script uses rational arithmetic throughout, including the strict numerical margins in (1), (7) and the last price comparison.
