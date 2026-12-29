# Conjugate pairs on short time intervals

There is a finer finite program for the exceptional case in which pairing changes the pressure by order $1/k$. The test for using it involves just the sites and their conjugates, independently of the row charges or the minimizing pairs. In particular, proximity of *different* time marks on the scale $1/k$ is allowed. In this note a packet consists of a bounded number of consecutive **integer times**. It can contain several simultaneous low slots.

## 1. A separation alternative

Keep the fixed data of [SparsePairs](SparsePairs.md), including the center chains and radius. Work along grids tending to infinity. Write $H=Z/2$, $O_i=H+iZ$, $E'=Ne'$, $w=J_k$. In the sample circle of size $N$ define the bounded list
$$
                         \mathcal C=(C_i,TC_i)_{0\le i<h}.
$$
Use integer lifts, with the common half period removed as in [PairedCuts](PairedCuts.md). Write $|x|_N$ for distance to $N\mathbb Z$. Let $1\le L=o(k)$, possibly growing. Use the following two conditions on **every subsequence**, with $a,b$ from the list.

* For bounded integers $j$ there is no intermediate distance
$$
             k\prec |a-b+jZ|_N\prec N/L .                 \tag{1}
$$
Here $x\prec y$ means $x/y\to0$.
* The following implication holds.
$$
        |j|=O(L),\quad |a-b+jZ|_N=O(k)\quad\Longrightarrow\quad |j|=O(1). \tag{2}
$$

Use, for example, $L=\sqrt{k/\log k}$ when these conditions hold. The second test involves the **horizontal** step $Z$. The identity $T=Z-1$ is important for the range of this test.

**Theorem 1.** Fix $c>0$. Under (1)–(2) there is a lower envelope $P$ of a **bounded number** of nonnegative combinations of the row fees, common to all laws at the tuple, with
$$
 \begin{split}
             P&\ge\mathscr P-O(L/N) &&\text{always},\\
             P&\le\mathscr P &&\text{if }\mathscr P-D\ge c/k .
 \end{split}                                                     \tag{3}
$$
Here $\mathscr P=\mathscr P_\infty(C,u)$ and $D=D_k(u)$. The members of the list are constants plus sums of squares of affine forms in the law. One may use bounded signed fees directly, with the same tests. The bounds are along the sequence and may depend on $c$. The upper inequality holds more generally whenever a minimizing test has total cut mass $O(1/k)$ outside the paired neighborhoods in §2, with a prescribed constant.

Thus, at a fixed tuple, failure to obtain a bounded list at this resolution in the range of (3) requires a subsequence with an intermediate distance or a growing return in (1)–(2). We give the actual finite program. Its constraints on amounts use only packet orders and finitely many endpoint tests. It will be useful that the cost of moving the other cuts is controlled in **pressure** even in the presence of atoms of large mass on the packets.

We may pass to further subsequences throughout the construction. A bound as stated then follows by contradiction, choosing a sequence on which the minimum common bound on the list size and error constant tends to infinity.

## 2. A partition of the sample circle

Use the dual in [PairedCuts (4)–(6)](PairedCuts.md). We recall a useful geometry of its time coordinate. For a vertex at integer time $n$ put
$$
         B(n)=\{O_i+n:A_i<n/E'<B_i\}.
$$
Use one period of $E'$ consecutive times, with slot labels changed by $h$ across the seam. Here $A_i,B_i$ are the exact gap endpoints of PairedCuts, not the averaged ones. These blocks partition the sample circle, and each is an interval of bounded length along the step $Z$. Indeed the allowed $i$ form a consecutive set by endpoint monotonicity, and the time representation of a sample is unique modulo the lift. The low slots of this time are just those with both $i,i+1$ in the block. The blocks are nonempty: at any time take the first $i$ with $A_i<n/E'$, so $B_i=l'-S'_{i-q}>n/E'$ since $q\ge1$. This applies away from the half-integer endpoints, as is always the case at integer times. Denote a fixed bound on block lengths and on the absolute slot indices in the bounded lifts in use by $h_0$.

On a subsequence group the elements of $\mathcal C$ by difference a bounded multiple of $Z$ plus $O(k)$ in steps modulo $N$. More precisely, extract for every fixed translation so that distances divided by $k$ converge in $[0,\infty]$. This gives an equivalence relation, with unique fixed translation between two members of a class since $Z/N$ has an irrational limit. Choose one representative $r$ of each class, and write
$$
                    a=r+j_a Z+O(k) \pmod N .
$$
Take $P_0$ a fixed integer larger than $\max|j_a|+10h_0+10$ and large enough to absorb the bounded offsets of all row groups as well. Take $R$ a sufficiently large fixed real number. Start with the arcs
$$
            |I-r-jZ|_N\le Rk,\qquad |j|\le P_0,                 \tag{4}
$$
and include all blocks meeting these arcs. Call the union near. All other blocks are far. The integer $P_0$ may be increased first, then $R$. We use a time seam away by order $N$ from all relevant arc centers in the time coordinate. This is possible by taking limits of the base positions divided by $N$ and avoiding the countable set of all fixed translates and lifts. The seam can be chosen in a bounded interval, so the bound $h_0$ can be taken in advance.

The following facts record details about this partition.

1. The near times form boundedly many disjoint intervals of integer times of length $2Rk+O(1)$. Their centers are $r-H+jZ$ in the sample circle, with bounded $j$. Between them the far intervals have lengths at least $c_1N/L$, for some $c_1>0$. Indeed the candidate arcs for the time are obtained by subtracting $O_i$ in (4). Distinct centers in these lifts are separated as claimed by (1) and the equivalence relation, using also $E'=hZ\bmod N$. If membership of a candidate interval depends on a changing slot at an endpoint $A_i$ or $B_i$, then that endpoint lies within $Rk+O(1)$ steps of its center. A sample there at index $i$ is within bounded distance of a site. Consequently the translation giving that sample is $j_a$ for this site. All slots in the adjacent blocks are then within the allowed translation range of (4), with the **same** distance from their respective arc centers. Thus the whole candidate interval is included. Without a changing slot it is either all included or all excluded. This argument uses integer vertices throughout.
2. Every time next to a change of slot or a specified fee step is well inside a near interval. More precisely use the two adjacent vertices for each such midpoint in any slot. Their physical indices in that slot are within bounded steps of a site, or of $TC_i+jT$ for bounded $j$. For all other slots of these times only a bounded multiple of $Z$ is added. The same assertion about proximity to (4) holds for their conjugates, since
$$
                T^2=1,\qquad TZ=Z,\qquad T=Z-1\bmod N.
$$
Choose the constants in (4) with room for these operations. Hence **every** sample at such a time and its conjugate are near, even if the sample is ineligible. Both time neighbors of any one midpoint may use either adjacent block for this assertion.
3. Mark all samples which are near and whose conjugates are near, ignoring eligibility. We call these samples fixed. There are boundedly many. Indeed the near samples are contained in (4) with $P_0$ replaced by $P_0+2h_0$. Apply the two-arc count of [SparsePairs Lemma 2](SparsePairs.md). It uses only $T/N=z+O(N^{-2})$ and bad approximability of $z$. We can and do arrange that every fixed sample has distance at least $c_2 k$ from the radial boundary $Rk$ of its translated arc, with $c_2>0$, and likewise its conjugate. To see this, first count with $R$ replaced by twice a sufficiently large lower bound. Pass to limits of the bounded list of distances divided by $k$, and choose $R$ in the intervening open interval avoiding them.
4. At fees in the second line of (3), every minimizing test has total mass at most $B/k$ off the fixed samples for a fixed $B$. In fact take $m$ fixed and large enough in [SparsePairs (3)](SparsePairs.md) that $E_m>1/m$ is necessary. All of $\mathcal H_m$ there consists of fixed samples by enlarging $P_0,R$ in advance. The mark indices within each of the boundedly many slots are at bounded translates of $TC_i+jT$ up to bounded steps. Apply (5) of that note.

The geometry in (4) is independent of eligibility. Fixed samples which are not eligible always receive amount zero.

## 3. The order inside a packet

Group the times of fixed samples in each near interval at bounded distance, extracting so each difference is bounded or tends to infinity. Take the entire integer interval from the first to the last time of a group as its packet. There are boundedly many packets and each has bounded length. Moreover the gaps **within a near interval** left over after removing its packets have length divided by $L$ tending to infinity, including up to the two ends.

For this last assertion the ends have the margin in §2. For two fixed samples with time difference $d=O(L)$ and slots $i,i'$, their conjugates differ by
$$
                         (i'-i+d)Z-d .
$$
Each conjugate lies within $O(k)$ of a bounded translate of a base point. Condition (2) therefore makes $d$ bounded. This proves the gap claim.

Here is why a pair condition at one time need not be imposed on all the intermediate free variables as well.

**Lemma 2.** In a packet based at $n_0$, for all times $n_0+d$ in the packet, there is a single interval of integers $[a,b]$ such that the vertex in slot $i$ is fixed precisely when
$$
                              a\le i+d\le b .                   \tag{5}
$$
Use only slots present at that time. Eligibility need not be assumed.

**Proof.** On the conjugate circle the vertices to be tested are
$$
                   Y+(i+d)Z-d,\qquad Y=T(H+n_0).
$$
Since the packet has a fixed sample, $Y$ is within $Rk-c_2k+O(1)$ of $r+j_0Z$ for a bounded $j_0$ and some representative $r$. For bounded $\ell$, membership of $Y+\ell Z$ in the original arcs (4) is exactly $|j_0+\ell|\le P_0$, with the same test after a shift by $-d$. No other representative or translation is possible on this bounded list. In the enlarged set it suffices that the block containing this point meets that interval along $Z$. Along $Y+\ell Z$ the blocks are consecutive disjoint intervals, so the enlarged index set is still one interval. This reasoning may be applied on any fixed larger range covering the core and all its neighboring blocks, since the order of $Z$ tends to infinity.

A bounded shift by $-d$ cannot alter this enlarged membership. Otherwise a block edge within $2h_0$ horizontal steps would have to change under the shift. Such changes occur only within bounded steps of site endpoints, by the low-slot description in §2. That edge is therefore at translation $j_a$ of a site $a$ relative to its representative. By the choice of $P_0$ the point being tested is then itself in (4) before and after the change. This proves (5). $\square$

In particular, between two fixed samples in chronological order with nondecreasing slots, every intervening sample at an intermediate slot is fixed if present. It matters here that (4) was completed by **whole blocks**. Taking a separate neighborhood in each low slot without this completion could leave an intermediate conjugate outside the list.

Start with any exact minimizing cut amounts in the case of (3) where we have the bound $B/k$. Keep the fixed amounts. We first move the nonfixed amounts in each packet to the immediately preceding or following free time, according as $i+d<a$ or $i+d>b$. This is a temporary assignment without the pair conditions. All moved samples stay low in their slots. Indeed if a slot change or specified midpoint were crossed, both its adjacent times would be entirely fixed, by §2. For the same slot formula (5) precludes passing such a time towards the indicated side. For a change where the slot ceases to be low, use the adjacent vertex on the low side, which belongs to the slot. The move therefore preserves all prefixes at specified midpoints.

We detail the order check. The moves preserve weak order for any two original cuts in successive slots with nondecreasing times, because $i+d$ is increasing in both arguments. A sample moving left cannot cross a fixed one in a preceding slot, nor can one moving right cross a fixed one in a following slot. The same check applies across packets since the open gaps remain. Use the height description of [PairedCuts §3](PairedCuts.md) including the original choice at every height. The two outer bounds in (9) there can fail by only a bounded number of steps. At a midpoint within an active interval use
$$
 U_i(t)= t-A_i-\!\!\sum_{n/E'<t}\nu_{i,n},\qquad
          A_i\le t\le B_{i+1},                                   \tag{6}
$$
with the constant extensions $0,w$ and the same slot totals as in [SparsePairs (6)](SparsePairs.md). Compared with the integral in PairedCuts (10) for the moved cuts, errors can occur only within $O(1/E')$ of either endpoint of its height window. Indeed for the interior heights $b_i<x<S'_i$ use the integral of the entire tail as in the proof there. Outside that range the two constant choices remain unchanged. Inside the height window but outside the slot's time interval the same estimate follows from the approximate outer bounds. Hence
$$
          -O(1/N)\le U_i\le w+O(1/N),\qquad
                          U_i-U_{i-1}\ge-O(1/N).                \tag{7}
$$
Equivalently the cut order inside the active slots is exact in the height description and only encounters with the outside choices can contribute an error. At specified steps the original differences are unchanged.

## 4. The finite minimization

Keep the fixed eligible pair amounts, one variable for each pair, with a single occurrence on a self-pair. At all other packet vertices put zero. Divide the remaining times into intervals of two kinds:

* short intervals are the gaps of §3 in the near intervals,
* long intervals are the far intervals of §2.

One can cut the long interval containing the seam there, with both pieces still of length at least $c_3N/L$ by the choice of seam. All intervals considered here exclude the packets. The low slots are constant on each interval and there are no specified steps in its interior. Introduce just one nonnegative **total** per low slot per interval. Impose
$$
 \begin{split}
  &\text{sum of all these totals}\le B/k,\\
  &\text{sum on short intervals}\le\text{sum on long intervals}.
 \end{split}                                                      \tag{8}
$$
The second inequality holds after §3 since each nonfixed near amount had an equal partner in the far set. Impose the exact slot totals
$\sum_n\nu_{i,n}=B_{i+1}-A_i-w$ with the ordinary lift. Evaluate (6) on all the midpoints in and bounding the packets and at the two bounding midpoints of each remaining interval. Thus an interval of consecutive vertices $p,\ldots,q$ is bounded by $t_{p-1},t_q$, where $t_n=(n+1/2)/E'$. Impose (7) with a fixed sufficiently large error constant and **exact** nonnegative differences at all specified steps. These are finite linear constraints. In particular the order is checked on the common time line with constant extensions as necessary.

Minimize the paired objective of [PairedCuts (6)](PairedCuts.md) on this compact polytope. Allow also a separate common wall test with bounded charge vector fixed independently of the law. This optional test ensures a nonempty list even if the polytope is empty. It gives an upper bound on $\mathscr P$ by exact duality. The number of variables and inequalities is bounded, so the number of vertex objectives is bounded. Every coefficient of a fee is nonnegative by the exact order at the specified steps. The construction from an exact minimizer proves the second line of (3).

## 5. Restoring all pairs

We turn any feasible amounts of §4 into amounts supported on actual eligible pairs with exactly the same charge vector. We allow order error $O(L/N)$ between the specified steps. The interval lengths below are in grid steps unless divided by $E'$.

On each long interval choose disjoint consecutive subintervals in its middle third in order of increasing low slot, one per slot, of lengths at least $c_4N/L$. All new amounts for a slot there will be inside its own subinterval. On a short interval order the slots into consecutive groups as follows. Start with the left bounding values of $U_i$; split whenever the next value exceeds the preceding one by more than $3B/k+C/N$ with $C$ sufficiently large in (7). Inside each group the values differ by $O(1/k)$. If the first value is at most $w/2$, use the **right** end for the group. Otherwise use the **left** end. At each end reserve disjoint subintervals, in order of increasing slot, each of length at least $C_4 L$ and within $C_5 L$ of that end. This fits by §3. We will take $C_4$ sufficiently large first.

For each short slot subinterval and **every** long slot subinterval there is an eligible pair joining them. To verify it use $I=O_i+n$ at the source. Its conjugate $TI$ visits the target interval in the other slot, in the correct lift, by the bounded-type rotation argument of [ReserveCuts §3](ReserveCuts.md). In detail, for the irrational limit $z$ of $T/N$ take a continued fraction denominator comparable to $L$, with a sufficiently large fixed lower factor. A segment of that length gives a translate of a mesh with mesh error at most the reciprocal denominator, plus $O(L/N^2)$ for the step change. It therefore hits the target of normalized length at least $c_4/L$. Use a fixed number of disjoint such segments. A vertical crossing excludes at most one start per $M$ consecutive sources, and the bounded exempt lists and their conjugates exclude only boundedly many starts. As $L=o(k)$, sufficiently many segments leave a hit. Both starts are low, and no self-pair connects different time intervals. Each long slot subinterval also contains an eligible self-pair by the wall construction of [WallCuts §1](WallCuts.md), since $N/L\gg k$ with ratio tending to infinity.

By (8), distribute all the short totals to the long totals without exceeding any of them. Use a joining pair with equal amounts for each part so distributed, and self-pairs for the unused long amounts. This restores exact pairing, support and all interval totals. There is no change to the order tests already made or to any specified fee coefficient.

For completeness check the order at every intervening step.

* Within an interval each active $U_i$ has slope one between deductions of nonnegative amounts. If the deductions for $i-1$ all precede those for $i$, the minimum of $U_i-U_{i-1}$ occurs at a bounding midpoint. This handles consecutive slots on a long interval and within each short group. At a split the initial gap exceeds the sum of the deductions, so either order of placement works.
* On a long interval all deductions are separated from both ends by more than $B E'/k+2$ steps. Until the first deduction the lower bound follows from the left value, and afterwards the slope already supplies the whole possible deduction. From the right one gets the upper bound in the same way. On a short interval the length in normalized time is $O(1/k)$. A group using the right end stays below $w$ by the choice of group, and can fall below zero by at most $O(L/E')$ by comparison with the left endpoint before the deductions and with the right endpoint throughout their final $C_5 L$ steps. For a group using the left end the two checks reverse. The constant extensions therefore cause at most $O(L/N)$ order error. These bounds include the tolerance in (7).

Finally [SparsePairs Lemma 3, inequality (8)](SparsePairs.md) applies with $\delta=C_6 L/N$. Its proof uses just the maximum order error and exact increments, pairing and totals. In particular it applies regardless of how large an amount is carried by a fixed pair. It bounds the objective below by $\mathscr P-O(L/N)$. This gives the first line of (3) and completes the proof. $\square$

In the loss band of [StepRecovery](StepRecovery.md) this estimate applies to the extracted pressure comparisons on both traces. At $L=\sqrt{k/\log k}$ it gives the error $O((k^3\log k)^{-1/2})$ at the specified tuples. This is a pressure estimate, and does not assert a gap in the score. In particular it neither excludes (1)–(2) failing nor counts the possible center tuples.

### Replay

~~~sh
python3 -B scripts/peak_paths/packet_cuts.py
~~~

The integer checks cover 6,270 packet tables and 5,511,792 ordered pairs of entries. On six Pell grids the script verifies 11,160 conjugate identities, 2,160 joins between prescribed synthetic intervals with at least four physical hits each, and 432 self-pairs. An independent prefix test checks 9,238 sets of interval totals, including both choices of end and splits between consecutive slots. These finite tests exercise the order and pairing arguments. The hypotheses (1)–(2) on the optimizing centers are not assumed to have been verified by these examples.
