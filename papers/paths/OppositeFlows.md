# Simultaneous flows through two intervals of slots

At the cheapest sites there is a fixed positive lower bound on the total fractional charge even as the order tends to infinity on the thin family. In [SaturatedCuts (8)](SaturatedCuts.md) the corresponding bound decreased like $1/h$. The new ingredient compares separate flows that can use the **same** row capacity. It accounts for both orders of the overlap on the circle.

## 1. A square-root inequality for two currents

Consider a finite directed acyclic graph with edges between classes $U$ and $V$, going in both directions between classes. Give each vertex a nonnegative capacity $b_i$. Send a total $u$ from $U$ to $V$ on single edges and a total $v$ from $V$ to $U$ on single edges. At each vertex require both the total coming in and the total going out to be at most $b_i$. They may each use the full capacity.

**Lemma 1.** One has
$$
                     \sum_i\sqrt{b_i}\ \ge\ 2\sqrt u+\sqrt v ,    \tag{1}
$$
and the same bound with $u,v$ exchanged. For $u\ge v$ this is sharp on a path of two edges, with loads $u,v$ in order and capacities $u,u,v$.

**Proof.** At each vertex match incoming to outgoing flow up to the smaller total. The resulting weighted directed paths visit each vertex at most once by acyclicity. The total weight visiting $i$ is the larger of its incoming and outgoing amounts, at most $b_i$. Equivalently one can add starts and stops to balance the two totals at every vertex and use ordinary flow decomposition.

Over these paths allow any nonnegative weights with the two given totals of edge use. This is a bounded polytope since every path has at least one edge. The sum of square roots of the resulting vertex usages is concave, so a minimum occurs with at most two positive weights, by the two equality constraints.

For a path with $r$ vertices let $p,q$ count its steps of the two kinds. Thus $p+q=r-1$ and $|p-q|\le1$. We have
$$
                         2\sqrt p+\sqrt q\le r .                 \tag{2}
$$
This holds directly at $r=2,3$ and follows from $5(r-1)\le r^2$ at $r\ge4$. This handles one path by homogeneity. For two paths normalize the sum of their weights to one. Let the lengths in vertices be $r_1\le r_2$ and the weight of the second be $x^2$. The sum of square roots of usages is at least
$$
                          r_1+(r_2-r_1)x .
$$
Indeed at most $r_1$ vertices are common, and a common vertex lowers this sum compared with two separate vertices.

If $r_1<r_2$ then $p_2\ge p_1$ and $q_2\ge q_1$. Now
$$
      2\sqrt{p_1+(p_2-p_1)x^2}+\sqrt{q_1+(q_2-q_1)x^2}
$$
is convex in $x$ by the Euclidean norm. At the two ends use (2), proving the bound by the chord. If the lengths agree, the same proof applies for identical step counts. For $r_1=r_2\ge4$ one can also use $5(r_1-1)\le r_1^2$ directly on the weighted counts. The remaining case is two single edges of opposite kinds. They cannot have both vertices in common. With weights $u,v$ summing to one the cost is at least $1+\sqrt u+\sqrt v$, as required. $\square$

## 2. Two slot intervals

Use the lifts $(i,\tau)\sim(i+h,\tau-1)$ of [OrderedPressure](OrderedPressure.md). A node is one marked row in a slot with all its common lifts. Write $c_b$ for the capacity at node $b$. Distinct nodes may have the same time. A flow of amount $u$ on a lifted interval of $L$ consecutive slots is a weighted collection of nondecreasing paths, each using one node of every slot there. The path weights sum to $u$. Give a second interval of the same length a flow of amount $v$. Assume $L\le h$. Each flow separately satisfies the node capacities.

**Theorem 2.** If the circular distance between the starting slots is $d\le h/2$, then
$$
             \sum_b\sqrt{c_b}
              \ \ge\ L\sqrt{\max(u,v)}+\min(d,L)\sqrt{\min(u,v)} .
                                                                    \tag{3}
$$
The sum on the left counts nodes modulo the common lift.

**Proof.** Number the intervals $[0,L)$ and $[d,d+L)$, interchanging the roles of the two flows if needed. In a slot traversed by the larger flow the square-root cost is at least the square root of its amount, and likewise for a slot used only by the smaller one. This proves the claim if $d+L\le h$.

Otherwise put $j=d+L-h$, so $0<j\le d$. For each $0\le i<j$ consider slots $i,i+d$ as a pair, using the indicated lifts to represent their nodes. These pairs are disjoint. The first flow goes from $i$ to $i+d$ in nondecreasing time, giving edges of the first kind in Lemma 1. The second goes from $i+d$ to $i+h$. In the chosen representation its final time at slot $i$ is at least **one greater** than its time at $i+d$. Thus these second edges together with the first give an acyclic graph. In particular the two flows need not be coupled by a simultaneous choice of two paths. The lemma gives at least $2\sqrt{\max(u,v)}+\sqrt{\min(u,v)}$ in each pair. Among the other slots, $L-2j$ carry the larger flow and $h-L$ are exclusive to the smaller one. Now $j+h-L=d$, proving (3). $\square$

Equality is possible when $0<d<L$ by placing a common path over the union of the lifted intervals with every time the same, using two different nodes where the union winds around. These are abstract capacity data, without a claim about the existence of the corresponding chains in a square.

## 3. Consequences for the square

Adopt [SaturatedCuts §4](SaturatedCuts.md), with $h=4m$, the height gap $R_0=(\sqrt3-1)/2$, $0<a<R_0$, and (6) there. In addition require
$$
                             q-2\ge 29h/40 .                     \tag{4}
$$
This holds for every sufficiently large order under consideration. On the slice $S^*$ use any finite list with the chosen order, including closure from that side, with $m_*$ chains counting reflections. Let $g(x)$ be its ordinary signed minimum assignment cost. Put $L=q-2$.

**Theorem 3.** At all nonevent heights one has $g(x)<1.15$. Modulo one, the heights where $g(x)>2/3$ are confined to a **single** gap of the large kind, with both $x,x+a$ in the same lifted gap. In particular for a saturated law
$$
         \int_0^1 \operatorname{dist}(g(x),\mathbb Z)\,dx
                              \ \ge\ .0004(R_0-a).                \tag{5}
$$
At the actual grids the conclusion [SaturatedCuts (10)](SaturatedCuts.md) for all the near-minimizing paired coefficients there becomes
$$
   \liminf_{k\to\infty}\sum_b\gamma_b
               \operatorname{dist}(f_b(u),\mathbb Z)
                              \ \ge\ .0004(R_0-a).                \tag{6}
$$
In particular for the infinite family of [PellComparison §6](PellComparison.md) the lower bound in (6) exceeds $.00014$ at every sufficiently large order, taking the grid limit at each fixed order. No joint growth of $h,k$ is used.

**Proof.** Give each low node capacity $c_b=(f_b)_+$ and all other nodes capacity zero, always reading memberships from the chosen side. Use [PathSupply (2)](PathSupply.md), with $\bar s(x)=\lfloor x\rfloor+\sqrt{x-\lfloor x\rfloor}$. It gives
$$
              \sum_b\sqrt{c_b}\le\sum_b\bar s(c_b)\le h-m_* .     \tag{7}
$$
At height $x$ each consecutive subinterval of the interior slots admits a flow of amount $g(x)_+$ when its length is at most $h$. In fact restricting the allowed assignments to that interval and using positive parts only raises the minimum. All eligible rows on it are low by the proof of SaturatedCuts (9). For nonnegative fees, use the flow formula of OrderedPressure §1. Equivalently, apply it before taking the closure, keeping the chosen rows and order in the subinterval. A fixed height off the events persists, and paths nondecreasing in time stay so in the limit. This argument does not require the flow formula for an artificially separated tie at exactly equal times.

In particular at least $L$ distinct slots have capacity sum at least $g(x)_+$. The cost $\bar s$ is subadditive, since among fractional parts of fixed sum the smallest sum of their square roots is obtained by moving all but one to zero or one. Thus
$$
         L\bar s(g(x)_+)\le h-m_*,
          \qquad g(x)\le 1+(40/29-1)^2<1.15 .
$$
For (3) take equal amounts $g(x)_+$ on the two intervals used below. Write $P_x=\nu m$ and $p(x+a)+1=(\nu+c)m$ with $c\ge0$ as in SaturatedCuts. The interval of interior slots starts at $\nu m+1$ and has length $L+cm$. The reflected height $-a-x$ has the same amount and gives an interval starting at $-(\nu+c)m+1$ of the same length.

* If $c=0$ with $\nu$ odd, compare the two reflected intervals. The coefficient of $\sqrt{g(x)_+}$ in (3) is $L+2m$.
* For $c=1$ compare the reflected intervals, now of length $L+m$ and distance $m$, with the same coefficient. In fact $L<3m$ since $q/h<\sqrt3-1$.
* For $c\ge2$ use just the first $L+2m$ slots from $x$. Compare the first and last $h$ of these, whose starts are separated by $L-2m$. The coefficient is again $L+2m$.

Consequently in all three cases
$$
             g(x)_+\le\left(\frac{h-m_*}{L+2m}\right)^2
                            <(40/49)^2<2/3 .                     \tag{8}
$$
The two even residues of $\nu\bmod4$ at $c=0$ also cannot both give values above $2/3$. Indeed compare those two heights with the smaller of their two amounts, using the first of the three estimates above for opposite starts. This proves the confinement. Denote the set where $g>2/3$ by $X$. The upper bound $1.15$ gives
$$
              g(x)\le\mathbf1_X(x)+2\operatorname{dist}(g(x),\mathbb Z).
$$
Use $|X|\le R_0-a$ and [SaturatedCuts (7)](SaturatedCuts.md) to prove (5). The proof of (10) there now gives (6), with the same hypothesis on $\gamma$. $\square$

## 4. Many different rows and columns must split

We give a consequence counting rows, without weighting by their charge in an assignment. It uses rounding in both flow directions. The small numerical constants are chosen for uniformity, without optimization.

**Theorem 4.** Impose also $a<1/1500$. Work with a finite list as in Theorem 3 of ordinary pressure
$$
                           D> R_0-a+1/4000 .                      \tag{9}
$$
Then at least $h/16$ distinct low rows have **positive** fee at distance at least $1/160000^2$ from the integers. More than $h/8000000$ distinct columns have a cumulative entry in
$$
                    [1/32000000,\,1-1/32000000].                \tag{10}
$$
The count includes both halves as usual. The conclusion holds in particular at every saturated law, and hence with the tolerances halved for the actual finite laws and cluster distributions on both traces for sufficiently large grids at fixed seed. The theorem does not require a cut with positive available length.

**Proof.** Let $t=1/4000$, $\epsilon=t/40=1/160000$. Replace low capacities by integers
$$
       n_b=\lceil c_b-\epsilon^2\rceil,\qquad
                 (c_b-n_b)_+\le\epsilon\sqrt{c_b}.
$$
For $c_b\le\epsilon^2$ this follows by multiplying $\sqrt{c_b}\le\epsilon$ by $\sqrt{c_b}$, and otherwise by rounding. Call a slot bad if its sum of these positive losses is at least $t/2$. There are at most $2\epsilon h/t=h/20$ bad slots by (7). We claim
$$
                             \sum_b n_b\ge 9h/8 .                 \tag{11}
$$

If some $g(x)>1+t$, each of $L$ distinct interior slots that is good has rounded sum at least two. This gives $2(L-h/20)\ge9h/8$. If $g\le1+t$ off the events, (9) implies that the set where $g>t$ cannot be confined as in Theorem 3, since otherwise $g\le t+\mathbf1_X$ with $|X|\le R_0-a$. Therefore one of the comparisons of two intervals in that proof applies with both amounts greater than $t$. In all such cases the two intervals together use all slots modulo $h$, with $j=L-2m$ disjoint pairs as in the proof of (3), using $L=q-2$ in this formula even when the chosen intervals are longer.

Every good slot has rounded sum at least one. In a pair of good slots each of the two directed flows uses an edge both of whose endpoints have $n_b\ge1$. Indeed the amount meeting a zero rounded capacity on either end is less than $t/2+t/2$. The two edges cannot use just two nodes, by acyclicity. Thus a pair of good slots has rounded sum at least three. We lose at most one unit per bad slot from the individual counts and at most one per bad slot from the pair increments. This proves (11) since
$$
               h+L-2m-2h/20\ge 9h/8 .
$$

For a low row put $d_b=\sum_i (u_i-u_{i+1})_+$. Then $\bar s(c_b)\le d_b$ and $\sum_b d_b\le h-m_*$ by the same disjointness argument as in (7). Hence
$$
                    \sum_b(n_b-\tfrac{17}{16}d_b)>h/16 .
$$
Each summand is at most one. In each row where it is positive one has $n_b\ge1$ and
$$
       n_b-1+\epsilon^2<c_b\le d_b<n_b-1/17,\qquad
                        d_b\ge n_b-1+\epsilon .
$$
The last inequality uses $\bar s$ on this fractional part. This proves the row assertion, and on every such row $\operatorname{dist}(d_b,\mathbb Z)\ge\epsilon$.

To count columns sum $\min(w,1-w)$ over all low descending lengths $w$ of individual column pairs. On the selected rows it sums to at least the distance of $d_b$ from an integer, by the triangle inequality modulo one. The overall sum is therefore greater than $\epsilon h/16$. Write $\xi=1/32000000$. If neither column of a pair ever takes an entry in (10), all its descending intervals are within the two extreme bands of width $\xi$, except possibly one running between the two bands. The latter contributes at most $2\xi$, and the others at most $2\xi$ together by disjointness. Any pair contributes at most one, and a single column is incident to at most two pairs. Thus if $H$ columns have entries in (10),
$$
               2H+4\xi h>\epsilon h/16,\qquad H>h/8000000.
$$

Finally (7) of SaturatedCuts implies (9) with a strict margin at the stated $a$. On either graph take fixed lists and convergent data on a subsequence. The limiting law is saturated on the specified side as in §3, giving the count at large finite grids with the halved tolerances. For (10) one may use the original cumulative cluster probabilities, since the core laws differ by $o(1)$ there by [StepRecovery (10), (15)](StepRecovery.md) and its construction, or [LoadCuts (6)](LoadCuts.md) with $D_r=O(1/W)$ before using equilibrium. This last assertion means that a fixed positive fraction of the probability is on **each** side of some offset within a fixed radius at the indicated columns. It does not require individual atoms to have a uniform lower bound independent of the seed. $\square$

### Checks

Run
~~~sh
python3 -B scripts/peak_paths/opposite_flows.py
~~~
The [script](../../scripts/peak_paths/opposite_flows.py) checks the two-path comparison on 54,096 choices by enclosing square roots with integer arithmetic. It also tests 15,000 weighted acyclic graphs directly from their edge loads, 19,900 pairs of circular intervals and 570 comparisons on the sample Pell orders of SaturatedCuts. These checks do not determine any optimal square configuration.

Positive fees in §4 are counted in the actual finite laws, but a particular minimizing assignment may avoid many of them. Equation (6) gives a uniform total weighted obstruction. It does not bound the number of rows which carry large equilibrium coefficients or imply a genuine jump.
