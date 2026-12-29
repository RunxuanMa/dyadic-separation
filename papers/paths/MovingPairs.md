# Transporting sparse paired tests between moving tuples

We remove **both** return restrictions in [PacketComparison (1)](PacketComparison.md) at two resolutions. For tests of bounded support with small exterior mass we keep the $O(W/N)$ interpolation error. For arbitrary laws on the actual graph, we obtain an error smaller than any fixed multiple of $1/k$, with the grouping allowed to depend on that multiple. The second statement does not assume sparse support. In particular a correction of order $1/k$ in the ordinary table cannot on its own prevent the comparison at this second resolution.

## 1. Results

Use the seed, fixed extraction bounds, groups, chain laws, two loss traces and three tuples of [PellComparison §§1–4](PellComparison.md), with the margins of [StepRecovery](StepRecovery.md). Put
$$
 W=\sqrt{k/\log k},\qquad \rho=W/k,\qquad N=2Mk,\qquad
 \lambda=2+\sqrt3,\qquad \alpha=1/\lambda .
$$
Tuple 3 is constructed from tuples 1 and 2 by PellComparison (4). In this note $\mathscr P_j$ denotes the **unboxed** paired optimum at tuple $j$, with the **same** law at all three tuples. Use all the zero marks as well. Denote the ordinary pressures by $D_j$. In particular
$$
    D_2\le(1-\alpha)D_1+\alpha D_3+O(W/N),\qquad
    D_j\le\mathscr P_j+O(1/N)                                      \tag{1}
$$
by PellComparison §4 and [ChargedRows Lemma 2](ChargedRows.md).

Use the paired tests of [PairedCuts (4)–(6)](PairedCuts.md), in the integer time coordinate on a period of $E'=Ne'\asymp N$ steps. Keep all requirements, except that we allow error $\delta\ge0$ on the order inequalities. Write $P(\nu)$ for the objective in (6) there. Support size counts individual samples, including both ends of a nonself pair. Say that a test has exterior bound $B$ if the total amount on samples for which **either** time of the pair is farther than $Bk$ steps from all fee steps is at most $B/k$. Allow the fee steps of the zero rows, and take all distances on the time circle. Adding the slot endpoints to this reference list is harmless.

**Theorem 1.** Fix $r,B$. There is a refinement by at most $(1+\log k)^{O_{r,B}(1)}$ classes per group such that for any two tuples 1 and 2 of a class and **any** tests $\nu_1,\nu_3$ at 1 and 3 of support at most $r$ and exterior bound $B$,
$$
       \mathscr P_2\ \le\ (1-\alpha)P(\nu_1)+\alpha P(\nu_3)
                                 +C\delta+C_{r,B} W/N .           \tag{2}
$$
The constant $C$ is independent of $r,B$. In particular the refinement is made without knowing the tests at the extrapolated tuple 3. No assumption is made on how the two supports are related.

**Theorem 2.** Given $\epsilon>0$, with a refinement of the same logarithmic type depending on $\epsilon$, one has for **all** the laws
$$
              \mathscr P_2\le (1-\alpha)\mathscr P_1+
                                      \alpha\mathscr P_3+\epsilon/k .           \tag{3}
$$
Consequently both traces in the stated loss band are covered by
$\exp(O(\sqrt{\log k}))$ intervals of length $O(\rho)$ in loss and
$\exp(O(\sqrt{\log k}))$ intervals of length $o(1/k)$ in pressure, taking the union of these two families of strips. In the last assertion one can allow the fixed refinements to grow sufficiently slowly. This is a per-strip assertion. It does not give a power saving in the total length of the pressure intervals over $k^{-1+o(1)}$.

We prove Theorem 1 in §§2–5. The issue is that the exact order of heavy atoms arbitrarily close to one another matters even if their times differ by very few steps. We never round a heavy atom through a neighboring one.

## 2. Moving integer labels

We give details of the refinements by the following convention. At level $m$ include every construction below to depth at most $m$, with auxiliary fixed integer size bounds up to $m$. Take any fixed finite combination of those constructions, including comparisons across their lists. The total number of labels is bounded for fixed $m$. Record signs of integer comparisons and exact values up to absolute value $m$, otherwise bins of ratio $1+1/m$ in absolute value. For circular positions use also boxes of normalized size $1/m$ and specify the lifts. These data cost a polynomial in $1+\log k$ for fixed $m$. One can take common refinements of the constructions for every fixed choice of bounds up to $m$, using the bins at level $m$.

If (2) fails with these refinements for a fixed sufficiently large $C$, take counterexamples with $m\to\infty$, on arbitrarily large grids, with the excess over the first three terms on the right divided by $W/N$ tending to infinity. We work along that sequence and pass to further subsequences. Thus we can use any fixed finite depth and any fixed bounds along the proof. When a division or list uses an additional bound decided after extraction, take the construction with that fixed bound, retaining the preceding fixed choices. This proves the existence of a fixed refinement and error constant if we reach a contradiction.

Write $H=Z/2$, $T=Z-1$, $O_i=H+iZ$. The identities needed are
$$
 T^2=1,\quad TZ=Z\pmod N,\qquad T=1\bmod M .
$$
Use the following rule for an integer label $X$ in a bounded lift of the sample circle. Between 1 and 2 its motion, modulo $N$, is
$$
               \Delta X=T p_X+q_X,\qquad
     |p_X|+|q_X|=O(W),\qquad
         |T p_X|_N+|T q_X|_N=o(N).                               \tag{4}
$$
Here $|\cdot|_N$ is distance to $N\mathbb Z$. Use the lift of the motion of size $o(N)$. At 3 the motion from 1 is $T p_X'+q_X'$ where the prime is the integral Pell map of PellComparison (4), with the nearest winding for each shift. In particular
$$
           u'=\alpha u+O(1),\qquad
         [Tu']_N=\lambda [Tu]_N+O(W/N)                            \tag{5}
$$
for each such shift $u$, using centered residues $[\ ]_N$. The map is additive on any fixed sum of the shifts as their normalized angular motions tend to zero. This includes cancellation of windings when the sum vanishes.

The initial list includes the seam of the time period, the two neighboring vertices of each slot endpoint and each specified fee midpoint, and the exempt samples of [PairedProgram §1](PairedProgram.md) and their conjugates for comparisons. The rule holds for all these labels by the construction of tuple 3. Indeed the slot endpoints in step units are half integers, given by sites and fixed translates, and a fee step is a bounded translate of $TC_i$ in the indicated slot up to bounded multiples of $Z$ and bounded integer offsets. Subtracting $O_i$ to obtain the time or changing a lift by $E'$ only uses constants common to the three grids. The slot and lift choices for the marks agree by the separation in PellComparison §3. Equivalently one may start with all possible bounded lifts and select by comparisons. A seam at a fixed integer time is allowed. Record comparisons with it and with its translates. We use ordinary integer indices for midpoints, so the common half step never enters a difference of two such comparisons.

For any finite list obeying (4), record all the needed integer order comparisons with constants and bounded translates, in both the time coordinate and the sample coordinate. Include comparisons with ties and the two neighboring integers. A difference bounded at 1 or 2 has the **same** value at 3. A difference tending to infinity in absolute value has the same sign and asymptotically equal size at all three. To see this, for differences much larger than $W$ use the ratio bins and (5), with error $O(W)$. For differences of size $O(W)$ at 1 and 2, the angular motion of the difference is $O(W)$, so its $p$-part is exactly zero. Indeed $0<|u|=O(W)$ gives $|Tu|_N\ge cN/W$ by bad approximability and $T/N=z+O(N^{-2})$. Only the $q$-part remains. Apply the physical formula in (5) and the bins, with exact cancellation for equal values. These arguments apply after subsequence extraction in the two size regimes. They verify choices of lifts as well, by comparison with the endpoints. In every case
$$
               X_2=(1-\alpha)X_1+\alpha X_3+O(W)                \tag{6}
$$
in the agreed lifts.

For physicality use the nearest lift of $X+1\bmod M$ with the same sign and size tests. A possible wall hit at any of the three tuples requires a residue of size $O(W)$ at 1, since its change is $p_X+q_X\bmod M$. Then the same physical argument gives exact agreement on a hit. Away from this case none hits the wall. A finite exemption can be tested by equality with an initial label. Thus eligibility is preserved, even on the boundary.

## 3. Listing all hits near a boundary

Partition a time period into the singletons on an existing list of integer times and the intervening cells of consecutive remaining integer times. Include the first and last vertex of the period to handle the seam. All lists include the initial endpoints and fee neighbors, so on a cell the low slots are constant and it contains no fee step. Use lifts with bounded slot indices, as in [PacketCuts §2](PacketCuts.md). A source label $X$ is an existing boundary time plus $O_i$, where $i$ is any relevant slot index. A target cell (or singleton) in slot $j$ has $v\ge1$ vertices and first sample $Y$. Both $X,Y$ satisfy (4). Empty cells are known by the comparisons. Put
$$
       d=2^{\lfloor\log_2(N/\max(k,v))\rfloor}.
$$
Record the dyadic bin so $d$ is common at 1 and 2. At 3 use that same $d$, since the target lengths are asymptotically equal or identical. In particular $1\le d\le C_0 k$ and $v\le 2N/d$ at all three tuples.

**Listing rule.** For each fixed $A$, add a bounded number of labels of exact pairs $(I,TI)$, obeying (4) at both ends, containing **all** the pairs at 1, 2 and 3 with
$$
          |I-X|_N\le A d,\qquad TI\ \text{in the target}.         \tag{7}
$$
It suffices to include a larger list, retaining pairs whose ends are in the prescribed slots of the period according to the comparisons. There is no need to transfer the cutoff in (7) exactly. In particular no sign assumption on a distance to that cutoff is needed.

Here is the construction. A rectangle of radii $C_1d,C_1N/d$ in the two coordinates contains only $O_{C_1}(1)$ pairs. For the difference $u\ne0$ of two first coordinates in a lifted source interval, $|u|\le 2C_1d=O(k)$ gives $|Tu|_N\ge cN/d$ by the same bounded-type estimate. If a radius covers the entire second circle use this separation on the circle. Conversely for every $X,Y$ there is a pair within $C_2d,C_2N/d$ for a fixed $C_2$. Use a continued fraction denominator of $z$ comparable to $d$ and its denominator net, with error $O(d/N^2)$ from changing the rotation step, as in [ReserveCuts §3](ReserveCuts.md). Bounded $d$ can use the whole second circle.

* When $d\ge W$, take as representatives the pairs relative to a reference tuple of the current class. To transport a pair add $T p_X+p_Y$ to the first sample and $p_X+T p_Y$ to its conjugate, using the shifts from the reference. This changes their displacements from $X,Y$ by $O(W)$ steps. List all pairs in the enlarged reference rectangle of radii $C_3d,C_3N/d$. Subtraction gives coverage also at tuple 3, since $W\le d$ and $W=o(N/d)$. The added labels have (4), and the transport is additive. For implementation of the reference convention, store the integer coordinates defining (4) relative to the reference when a label is made, and subtract them on later refinements. Differences give the $p,q$ of (4). Their angular lifts are in common small boxes, so (5) commutes with this subtraction.
* When $d<W$, first choose at **each** tuple of the class one pair $I_0=X+x$, $TI_0=Y+y$ with $|x|\le C_2d$, $|y|\le C_2N/d$ in lifts, with any fixed tie rule. Record the two displacement bins for $x/d,yd/N$ of mesh $1/m$. Between 1 and 2 put $p_{I_0}=p_X$, $q_{I_0}=q_X+x_2-x_1$. The latter is $O(W)$ and its angular displacement is $o(N)$ since
$$
        T q_{I_0}=\Delta Y+y_2-y_1-p_X\bmod N .
$$
The conjugate has the same rule interchanging $p,q$. At tuple 3 **define** the representative by (5), without reapplying the tie rule. This is an exact pair. Its first displacement is $x_1+(x_2-x_1)'=O(d)$. The second displacement is
$$
               y_1+\lambda(y_2-y_1)+O(W)\pmod N ,
$$
by (5) applied to the representative and $Y$. This is $O(N/d)$ in a lift. Thus at each of the three tuples every desired pair differs from its representative by $(u,Tu)$ with $|u|_N\le C_4 d$, $|Tu|_N\le C_4 N/d$. Add this **same** bounded list of constant vectors at every tuple. The new labels obey (4).

All constants used to enlarge rectangles can be chosen fixed along the sequence. In the second case the new physical coordinate relative to a reference uses the integer $x-x_{\rm ref}$ in addition to the earlier coordinates. Thus it too has the difference convention of the first case. To make the reference construction precise when using levels $m$, one may always refine by the normalized angular boxes of both integer coordinates before using a reference. At a fixed depth their absolute bounds relative to that reference are $O(W)$ by induction, uniformly in $m$ for fixed construction parameters. The relative rule between two members of a finer class is still (4), and evaluation at 3 from 1 with (5) suffices. In particular it is unnecessary that the representatives chosen by a tie rule at 3 agree with any previously selected ones. The coverage at 3 is by the enlarged rectangles, not by uniqueness of a nearest hit.

After each addition compare the full lists, including all prescribed slot lifts and possible coincidences of the new pair labels with the old ones. When converting pair samples back to times, subtract the corresponding $O_i$ and choose the period lifts by the same comparisons. One can do this for every bounded formal choice and then retain the actual slots. To recognize a pair between any already listed times, compare the conjugate of each candidate sample to the other sample. Conjugation just interchanges $p,q$ in (4). Thus self-pairs, eligibility and all incidences on the singletons are simultaneously identified. This proves the listing rule, including its iteration to any fixed depth.

## 4. Separating the remaining positive pairs

At a stage call an edge of either test **recorded** if both time coordinates are singletons on the current list. Start by adding all pairs with both ends within $Bk$ steps of the reference times in §1. This is a special case of the first rectangle construction, of radii $O_B(k)$ in the two coordinates. Include both time ends. The total unrecorded amount of either test is at most $B/k$ from now on. At every subsequent stage apply (7) in both orientations to **every** boundary and target, adding both time ends as singletons. Retain all old labels.

Pass to subsequences so that the sizes and incidence types of the two supports are fixed at each stage under discussion. We can stop at a bounded stage with the following properties at 1 and 3.

1. Every unrecorded positive pair has both ends inside cells.
2. For such a pair, write $a$ for the distance in integer steps of one end to either boundary singleton of its cell and $v$ for the length of the opposite cell. Then, in both orientations,
$$
                         a\max(k,v)/N\ \longrightarrow\ \infty .    \tag{8}
$$

Indeed an incidence at a singleton or a bounded ratio in (8) on a subsequence puts the pair on the next list for a sufficiently large fixed $A$. If necessary choose that bound after extraction as in §2. This strictly increases the number of recorded positive pairs of the two tests together, bounded by $2r$. It therefore terminates. This use of bounded support concerns only the **two input tests**. No support bound is required for the actual minimizer at 2.

Call a cell short if its length is $O(k)$, long if its length divided by $k$ tends to infinity, passing to a subsequence for the bounded list. The classification is common to 1, 2 and 3. No unrecorded positive pair joins two short cells by (8). A short-to-long incidence in particular satisfies
$$
                         a v/N\ \longrightarrow\ \infty            \tag{9}
$$
at **both** boundaries of the short cell. This gives room for restoration even when the short cell is much smaller than $W$.

Transfer recorded amounts to their exact pairs at 2, multiplying by $1-\alpha$ from 1 and by $\alpha$ from 3, and adding. For unrecorded pairs take the same weighted amounts, initially retaining just the slots, cells, source test and paired incidence. They have total at most $B/k$, counting both ends when distinct. Keep the total of every slot on every cell. All these instructions use nonnegative amounts.

At the midpoints adjoining each singleton, test the prefix formula
$$
       U_i(t)=t-A_i-\sum_{n/E'<t}\nu_{i,n},
                       \qquad A_i\le t\le B_{i+1},                 \tag{10}
$$
with extensions $0,w$, $w=J_k$, as in [SparsePairs (6)](SparsePairs.md). The desired totals per slot have error $O(W/N)$ by (6). For the moment allow (10) to give that error at the right endpoint, using the exact constant outside. At every tested midpoint the values differ from the same convex combination of the old values by $O(W/N)$ by (6), since all included amounts match and the active pieces agree. This includes every specified fee step. Thus the order error there is at most $\delta+O(W/N)$ and the error in the objective relative to the right side interpolation is $O(W/N)$. Each individual $U_i$ is in $[-C_5\delta,w+C_5\delta]$ in the original tests by summing the neighboring orders to the constant extensions. Here $C_5$ depends only on the original bound on slots, independently of the number of recorded times. These range checks also transfer with error $O(W/N)$.

## 5. Restoration at tuple 2

For each long cell use disjoint subintervals in its middle third ordered by increasing low slot, each with length at least a fixed positive fraction of the cell length. Replace every unrecorded long-to-long pair by a self-pair at each end, with its own amount, counting an original self-pair just once. Use eligible walls in these subintervals as in [WallCuts §1](WallCuts.md), available since the lengths divided by $k$ tend to infinity. Reserve the same subintervals for the targets of short-to-long pairs. Use an eligible hit for each such pair as specified below. There is no capacity bound per sample. The order on a long cell follows from its two endpoint tests, since deductions for a lower slot precede those for the next higher slot. More precisely the difference $U_i-U_{i-1}$ between active slots has minimum at one of the two ends. For the lower bound on a single $U_i$ use its left endpoint until the first deduction, after which the elapsed time dominates $B/k$. For the upper bound use the right endpoint in reverse time. This handles the constant extensions as well.

We detail the short-cell construction. The amount bound $B/k$ applies here too. Use the left bounding values of (10) at tuple 2. Group consecutive active slots by splitting when the next value is larger than the preceding one by more than $2B/k$. Across a split the order survives every placement, since the total deduction is at most $B/k$. In a group the values differ by $O(B/k+\delta+W/N)$, by the left endpoint order. Use the right end of the cell if the first value of the group is at most $w/2$, the left end otherwise. In the first case the upper bound $w$ holds throughout up to $C_6\delta+O(W/N)$ by the group bound and length $O(k)$, since $w$ has positive limit. In the second case the lower bound follows this way. The constants multiplying $\delta$ use only the bound on the number of slots.

For this group, measure the integer distance $a$ of each unrecorded incidence in its original test from the chosen end singleton. Include both source tests. There are boundedly many such incidences. By (9) each distance tends to infinity. Sort the distances into levels by comparability up to constant factors, passing to a subsequence. Consecutive levels have ratios tending to infinity. For each level let $a_0$ be its smallest distance. In the new cell use distances from the chosen end between
$$
                              a_0/3\quad\text{and}\quad 2a_0/3 .
$$
These ranges fit since the three cell lengths are asymptotically equal. They are disjoint and in the old level order. Inside each range reserve disjoint subintervals in **increasing chronological order of slots**, each of length at least a fixed positive fraction of $a_0$. This prescription applies also when distances are measured backwards. By (9), for each requested long target of length $v$ we have $a_0 v/N\to\infty$, using comparability within a level and between the tuples.

Each source subinterval therefore has an eligible hit to its required long subinterval. Indeed a denominator net for the rotation $T/N$ gives a hit in every segment of length $\lceil C_7 N/v\rceil$ for sufficiently large fixed $C_7$, with the error $O(k/N^2)$ negligible. This is the net estimate of §3 with any translate and with the constant chosen for the target fraction. There are arbitrarily many disjoint segments available. In $O(k)$ consecutive starts only boundedly many are forbidden by the vertical wall, and the exempt lists and their conjugates have bounded size. Both slots are low, and different time cells exclude self-pairing. Use one hit per request, giving its two samples equal amounts. Coincidences with other uses of the same pair simply add the amounts.

To check order between consecutive active slots of the group, consider the prefixes before and after a complete level. In each old test one can evaluate the prefix between the corresponding levels, including when a level is absent. For the extreme prefixes use the bounding midpoints. The difference of two active slots is independent of the evaluation time between deductions by (10). It is determined by the initial difference and the deductions. Hence at every complete prefix it is the interpolated old difference up to $O(W/N)$, with lower bound $-\delta-O(W/N)$. Between consecutive complete prefixes the slot order of the placements gives the same lower bound by the minimum-at-an-end argument. Errors here are not summed over levels.

For the remaining outer bound consider a group using the right end. In either old test and in any slot of the group evaluate $U_i$ at the midpoint just **closer** to the end than distance $a_0$ of the level under consideration. More explicitly if the right singleton is $b$, use $t_{b-a_0}$, and if necessary a bounding midpoint. No incidence of that level lies strictly after it. All closer levels lie after it. Formula (10) from the right bounding midpoint $t_{b-1}$ gives
$$
   U_i(t_{b-1})+\text{amount in closer levels}
                     \ \ge\ (a_0-1)/E'-C_5\delta .              \tag{11}
$$
This uses the old lower bound and is valid in both tests even without an incidence of this particular slot in the level. At tuple 2 the left side transfers up to $O(W/N)$. During the newly placed level the distance in steps is at most $2a_0/3+1$, so (11) proves the desired lower bound, even ignoring the nonnegative amounts remaining within this level. Between levels $U_i$ increases forward, and we also have the left bounding value. For a group using the left end apply the same proof to $w-U_i$ in reverse time, using the old upper bound. This proves all outer bounds with error $C_8\delta+O(W/N)$, where $C_8$ depends only on the original slot bound. In particular the transfer did not require estimating an order error by the length of a short cell.

The resulting test has exact eligible pairing. To handle the $O(W/N)$ errors in slot totals, add one **signed** correction of this size at an arbitrary low vertex for each slot in a fundamental list and extend periodically. Such vertices exist since $B_{i+1}-A_i\ge l'$. Now (10) and its extensions are exact, the order errors increase by at most $O(W/N)$, and the objective changes by $O(W/N)$. Test [PairedCuts (8)](PairedCuts.md) against the fixed-box maximizing primal as in [SparsePairs Lemma 3](SparsePairs.md). The signed corrections in the horizontal term have absolute contribution $O(W/N)$ by boundedness of the primal. The other horizontal terms give a nonnegative total. The sum of nonnegative diagonal slacks off the centers is bounded independently of $r,B$, by telescoping, the bounded center increments and the fixed bound on the sum of absolute fees with their original weights. The negative part of any order difference costs at most $C_9\delta+O(W/N)$ times the slack sum. The box error is $O(1/N)$. We conclude (2), with an absolute multiplier on $\delta$ for the fixed geometric data. This contradicts the chosen sequence for $C$ sufficiently large, proving Theorem 1. $\square$

## 6. From arbitrary paired optima to both global traces

Fix $\epsilon>0$. Include the comparison refinements of [PacketComparison §2](PacketComparison.md) for the ordinary height events and cut widths. If $\mathscr P_2-D_2\le\epsilon/(2k)$ then (1) suffices for (3) on large grids. Otherwise apply **only §3** of PacketComparison with $c_*=\epsilon/2$. This step uses no arithmetic return conditions. We spell out the uniformity needed here.

By [SparsePairs (3)](SparsePairs.md) at tuple 2, on every event of length at least $A/k$ every assignment with a cut of available supremum width at least $m_0/k$ has excess greater than $1/m_0$ for a sufficiently large fixed $m_0$. At tuples 1 and 3 this holds with increased fixed length and width thresholds and the same excess threshold. Indeed the differences of candidate height bounds and the available widths at the event extremes are signed affine comparisons in marks, sites and constants. Use sign and ratio bins above $k$ steps, and one small class below, as in PacketComparison §3. Any gap above a sufficiently large multiple of $k$ steps at 1 or 3 is at least half as large at 2, by angular extrapolation up to $O(W)$ and the bins. For the event use every upper minus lower bound, and for an outer width use the mark against every bound giving its extremum. The common assignment lists and fees then give the excess assertion. This allows fixed constants depending only on $\epsilon$ and the original data.

The proof of SparsePairs Lemma 2 gives exterior bound $B_\epsilon$ for exact minimizing tests at both competitors. Keep the pairs in the bounded neighborhoods with both ends close to marks, a bounded number by §3. On the remainder use the compression in SparsePairs Lemma 3 with block mass $\xi/k$. It preserves each specified coefficient exactly, keeps the exterior bound (prescribe the total of the remaining amounts in each slot), and gives order error at most $2\xi/k$ and support bounded in terms of $\epsilon,\xi$. Indeed the remaining mass is at most $B_\epsilon/k$, and one needs only $O(1+B_\epsilon/\xi)$ ordered blocks plus the specified splits in each slot. A vertex of the equal-block system has at most as many positive pairs as blocks. The ordinates of the ordinary marks and the fee steps differ by bounded steps in the chosen lifts, which is absorbed by increasing $B_\epsilon$.

Choose $\xi$ small so $2C\xi<\epsilon/2$ for the **uniform** constant in (2). Use the resulting fixed support and exterior bounds there. For large $k$ the other error is smaller than $\epsilon/(2k)$ since $kW/N\to0$. This proves (3).

For the graph cover use the law from tuple 2 at the other two tuples. At each group take tuple 1 within $\rho$ of the infimum loss. Cover losses within a sufficiently large fixed multiple of $\rho$ of this infimum by one interval. For the remaining points in the group let $d_0$ be the infimum pressure. The physical score comparison in PellComparison §4 makes tuple 1 cheaper than every remaining point for any such law, and tuple 3 cheaper than point 2. By strict recovery in StepRecovery, $\mathscr P_1\le d_0+O(1/N)$ and $\mathscr P_3\le d_2+O(1/N)$. Small or negative pressures satisfy these directly since $d\to D_*>0$. Since $d_2\le\mathscr P_2+O(1/N)$ we get
$$
                   0\le d_2-d_0\le
                      (1-\alpha)^{-1}(\epsilon/k+O(1/N)).
$$
Both comparisons apply to closed optimizers and to the strict right trace. For each fixed $\epsilon=1/j$ the additional group cost is polynomial in $1+\log k$, absorbed by a factor $\exp(\sqrt{\log k})$ for sufficiently large $k$ depending on $j$. Choose increasing thresholds for these estimates and let $j$ grow by one at a time. This gives the stated cover. $\square$

The support argument does not give an error $O(W/N)$ for arbitrary tests. At the accuracy of Theorem 2 the required number of positive pairs can grow as $\epsilon$ decreases. Also a short pressure interval can still contain a continuous decline. No global jump is deduced here.

### Checks

~~~sh
python3 -B scripts/peak_paths/moving_pairs.py
~~~

On ten integer Pell grids the regression checks 232 narrow and eight broad rectangles with all three motions. It enumerates 15,493 hits independently of the enlarged lists, including 125 vertical wall hits, and tests 174 integer ties. A separate prefix test uses 19,879 original amounts to check 152,812 values in 1,200 transfers, including the reversed orientation. The two integer interpolation weights in this last test are synthetic. Only positivity and their sum are needed in that part of the argument. These regressions do not substitute for the asymptotic listing or the global comparisons.
