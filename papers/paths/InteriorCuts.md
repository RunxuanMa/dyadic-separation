# Removing interior cuts and a square-root estimate on the whole fee box

The exact conjugate equalities can be preserved when removing most of the cut choices at interior times. The main point is to distinguish two uses of a sample. It may have to be retained as part of a path, or it may be used alone to supply a specified partner. In the second case the whole path used to supply it need not be retained. This changes the exponential factor in [CorrectionProfiles (1)](CorrectionProfiles.md) to a linear one.

## 1. Statement

Use [CorrectionProfiles §§1–2](CorrectionProfiles.md), with its fixed extraction bounds and any fixed bounded box of signed fees. In particular $g_I$ denotes the minimum cost on the ordinary event $I$, and
$$
       R_k(f)=k\left(\mathscr P(f)/c_k-D(f)\right),\qquad
       D(f)=\sum_I |I|g_I(f),\qquad c_k=1+O(1/N).
$$
Keep all marks, including zero marks. The pressure $\mathscr P$ uses the actual eligible pairs. All constants below are independent of the center tuple and of the fees in the box. They may depend on the seed and the fixed lists.

**Theorem 1.** For $1\le m\le k$ integral, take the polytope of partial tests in CorrectionProfiles (4) with the bound on $k$ times the retained measure replaced by $C_1m$. Then
$$
  0\le\min_{z,r}\left(z\cdot f-\sum_I r_Ig_I(f)\right)-R_k(f)
      \le C_2/m, \qquad |z|_1+|r|_1\le C_3m .                   \tag{1}
$$
There is equality to zero on the left when $R_k(f)>C_4/m$ or $m=k$. In particular
$$
                  |R_k(f)-R_k(f')|\le C_5\|f-f'\|_\infty^{1/2}.  \tag{2}
$$
At $R_k(f),R_k(f')\ge c>0$ one can use $C_6\|f-f'\|_\infty/c$ instead. Also $((R_k)_+)^2$ is uniformly Lipschitz on the whole box.

For any fixed ordinary assignment lists there is a **common** list of at most $\exp(C_7m^{C_8})$ functions giving uniform error $C_9/m$ for all these tuples and $k\ge m$. Each function is the minimum of at most $C_7m^{C_8}$ expressions of the form in (1) with coefficients independent of the grid. The list does not use the event lengths.

The proof gives more information about a large retained measure. We say an ordinary assignment **skips an end** if the first mark in its open time window is sent past the first slot, or its last mark is sent before the last slot. Use the common list of distinct times, allowing zero fees at slots. The window contains at least one time by $J>1$ and the periodic list. Define
$$
  e_I(f)=\min_{\mathcal A\text{ skipping an end}}
                         (Q_{\mathcal A}(f)-g_I(f))
$$
with the minimum of the empty set $+\infty$. Write $B(f)$ for the least retained height measure in an **exact** partial representation of the correction, without a prescribed cap.

**Theorem 2.** For $0<\sigma\le1$ one has
$$
 B(f)\ \le\ C\left(\frac1k+
        \sum_I \min\left\{|I|,\frac{1}{k e_I(f)}\right\}\right),   \tag{3}
$$
where a zero denominator gives $+\infty$. In particular the following bound uses only the events with small end cost:
$$
       B(f)\le C\left(\frac{1}{k\sigma}+
                           \sum_{e_I(f)\le\sigma}|I|\right).
$$
In (3) the summands for events on which the exact test never uses the outer intervals away from the marks can be dropped, as detailed below. The bound imposes no lower limit on the separation of different interior mark clusters beyond the common wall construction.

## 2. Isolating one prescribed sample

A path means a full choice of the ordered internal cuts at a height, as in [PairedCuts (9)–(10)](PairedCuts.md). A path uses eligible samples, and the integrated amounts in a test must agree on each pair. Each path uses at most a fixed $H$ samples, counted with multiplicity. At a nonexceptional height the charge vector of each path is an average of ordinary charge vectors on that event, by [ChargedRows Lemma 2](ChargedRows.md). Recall also the interval property in [SparsePairs, proof of Lemma 2](SparsePairs.md). For each assignment in the average, a cut in slot $i$ lies between its two bounding times up to a fixed number of integer steps. The same comparison holds with an outer bound as one or both of the times.

Use a large fixed integer $D_0$ covering the comparison errors, step offsets about each mark and exact end corrections, with slack. At a nonexceptional height let $\tau_1,\tau_2$ be the first and last ordinary mark times of the window. Call the path **interior** when all its internal vertex times $n$ in the common lift satisfy
$$
                      E'\tau_1-D_0\le n\le E'\tau_2+D_0 .        \tag{4}
$$
If it is not interior, every ordinary assignment in the charge average skips an end. Indeed a cut strictly to the left of (4) has no preceding assigned time at a slot at most its own. The right assertion is symmetric. This is why a mixture from a split step group does not lose the end cost.

Fix common wall vertices in the whole time line, with the lift, as in [ReserveCuts §2](ReserveCuts.md). Use the nearest common wall strictly before each mark and the nearest strictly after it. The two walls are within $2k+O(1)$ steps, have the fixed group buffers and are eligible self-pairs for every required low slot. Between any two distinct marks there is such a separating wall. In particular the closed intervals between the two walls about each mark have disjoint interiors. Call their union the near set. All other vertex times are far. Membership is read modulo $E'$. One can use the walls satisfying all the bounded slot exclusions in the common lifts at once, as in [PairedCuts §3](PairedCuts.md). The near set is a union of a bounded number of intervals of length $O(k)$ in steps.

At nonexceptional heights all marks in the window have both walls inside the two exact outer bounds. The $4k$ buffers of CorrectionProfiles suffice. For an interior path the following operations are available.

* Retain all its near cuts and replace every far cut by a self-pair. This preserves all charges. In fact each string of far cuts lies between the wall following one mark and the wall preceding the next. Put all the cuts of the string on the former wall. All near cuts remain in order. There is no far cut to be placed outside the extreme marks and their walls, by (4) and the group buffers.
* Given **one** of the far occurrences, at any other nonexceptional height in the same event one may supply that very occurrence, with every other cut on a self-pair, at cost at most that of the original path. To see this, choose an ordinary assignment of least cost among those giving the charge average of the original path. The prescribed cut is in its allowed interval, since it is well away from the step groups. More precisely it is between two consecutive marks, and in the whole average every mark earlier than the cut is assigned at or before its slot and every later one strictly after it. The two bounding marks remain in the exact window with their walls at the new height. Use the two walls in this gap for the other cuts of the same rank, in order on the two sides of the prescribed cut. Use the ordinary wall realization elsewhere. The low and outer conditions follow from the active slots and (9) of PairedCuts. This proves the assertion, including for signed fees.

Neither operation has a pairing requirement by itself. Below all uses are balanced jointly. In particular applying the second operation many times to a path of a given cost will require checking the total amount paid at that cost.

## 3. Cancel with the near incidences only

**Lemma 3.** Start with any exact minimizing test. Write $M_0$ for the total measure of exceptional choices and noninterior choices at the remaining heights, including the mixture weights. There is an exact partial representation of its optimal value on measure at most
$$
                               C(M_0+1/k).                         \tag{5}
$$

**Proof.** Work with the finite subdivision in CorrectionProfiles §2. A path of positive amount can be split as often as needed. Pair up equal measures of the opposite occurrences at each nonself pair in the given test, retaining the two path labels on each matched part. This just uses the equality of the integrated amounts. One can think of a path of amount $t$ as using a separate interval of length $t$ for every occurrence and matching intervals piecewise by translations. Choosing a fraction of an occurrence later can be done by thinning with real factors.

Group the interior paths at nonexceptional heights into classes by event $I$ and charge vector $a$. The number of classes is bounded by a fixed $L$. Indeed there are boundedly many step groups, steps in each and lifts, and the denominators of the coefficients are bounded. Within a class the cost is the same, $a\cdot f\ge g_I(f)$.

First choose some whole classes to keep, in addition to the choices counted in $M_0$. Let $T_0=M_0+1/k$. For a large fixed factor $F$ take a number
$$
             T\in\{T_0, F T_0,\ldots,F^L T_0\}
$$
such that no class has measure in $(T,FT]$. This is possible by the class count. Keep the classes of size at most $T$ in full. Call all choices kept so far mandatory, of total measure at most $(1+L)T$. The remaining classes are large, each of measure greater than $FT$.

In any large class use the first operation of §2 as the basic change of a path. Thus only its near occurrences will have to be matched. In the original matching from mandatory paths to large classes, a matched **near** occurrence on the large side forces us to retain the corresponding path there with the basic change. Take the union of the requested parts of each path. The total additionally forced measure is at most $H(1+L)T$. A matched **far** occurrence on the large side only gives a request for a separate use of the second operation of §2. Do not force the path itself in that case.

Now impose the equalities on just the nonself pairs with both ends near. There are boundedly many of these pairs. Indeed in sample indices the near set lies in a fixed number of arcs of length $O(k)$, so the two-arc count in [SparsePairs Lemma 2](SparsePairs.md) applies at fixed radius. At these pairs the mandatory and additionally forced paths produce an imbalance of norm $O(T)$. The remaining paths with the basic change cancel it exactly if all taken, since the change preserves every near occurrence. The columns of signed incidences on the indicated pairs are integral of norm at most $H$. Use [CorrectionProfiles (5)](CorrectionProfiles.md) to retain subamounts of these remaining paths of total size at most $C_{10}T$ giving exactly the same cancellation. All constants up to this point are independent of $F$. Call the selected large-class paths, including those forced earlier, the retained paths. For the following count choose actual subparts for them, always including the forced parts.

It remains to match the nonself pairs with a far end. These matches can be made with the following rules.

1. Keep matches between mandatory paths. All matches from a mandatory path to a near occurrence in a large class have their other end on a retained path by the forcing rule.
2. For every original match from a mandatory path to a far occurrence in a large class, request exactly that far occurrence in its class. Do the same for each near occurrence on a retained path originally matched to a far occurrence in a large class, with the retained amount only.
3. Supply each request in rule 2 on a separate portion of the heights of its class, by the second operation of §2. Any self-pairs can be used directly. All other far occurrences in the large classes are dropped.

These rules cover every required occurrence once. In particular a retained path never needs to keep its own original far occurrences. Matches with both ends near need only satisfy the equalities already imposed, not the original coupling of the parts. The number of new requests counted with measure is at most $H$ times the measure of the mandatory and retained paths, hence $O(T)$ with a constant independent of $F$.

Choose $F$ larger than the sum of the constants for the retained paths and the separate requests. In each large class the total amount used by those paths and requests is then less than the original measure of the class. Place the requests on unused portions originally assigned to that class. This is possible by splitting mixtures, since the second operation works at **every** nonexceptional height of the event. It incurs excess above $g_I(f)$ at most $a\cdot f-g_I(f)$ per unit of measure. The retained paths pay exactly this excess. The mandatory paths stay unchanged. Filling all unused portions with ordinary minimizing wall choices cannot increase the cost. The resulting test meets the exact pair constraints, so it is optimal. Before the final fill its measure is $O(T)$ and it includes every exceptional height. This proves (5) since $T\le F^L T_0$. $\square$

For (3), the integrated cost over the ordinary minimum on the nonexceptional heights is at most $C/k$, by the uniform wall bound and the bounded costs on exceptional heights. All its integrands are nonnegative. On a noninterior choice at such a height in $I$ the excess is at least $e_I(f)$ by (4). This bounds $M_0$ by $C/k$ plus the sum in (3) with a fixed factor, proving Theorem 2.

## 4. Using a reserve only at an end

For the accuracy in (1), use $E_m$ of [SparsePairs §2](SparsePairs.md). If $E_m>1/m$, every event of length at least $\max(A,1)m/k$ satisfies $e_I(f)>1/m$. Indeed if the first slot is skipped, the first internal cut may use the interval from $-x$ to the first mark. Its width has supremum at least $|I|$ because that mark is fixed on the event. If the last slot is skipped use the final cut in reverse order. Thus each such assignment enters the test for $E_m$. The other events have total length at most $Cm/k$. Theorem 2 now gives $B(f)\le C'm/k$. This argument uses the reserve for controlling **only the end choices**. In particular there is no count of the pairs in growing interior intervals of radius $mk$.

If $E_m\le1/m$ use the partial test of [CorrectionProfiles §4](CorrectionProfiles.md). Its measure is at most $C/k$ and its cost in the original unscaled difference is at most $C/(km)$ over $D(f)$, in units divided by $c_k$. Since $R_k(f)\ge-C/k$ and $m\le k$, this proves (1) in that case too. The criterion $R_k>C_4/m$ follows by increasing $C_4$, and for $m=k$ the whole minimizer fits. The size bound follows from the bounded number of step groups and occurrences on each path.

For $\epsilon=\|f-f'\|_\infty>0$, the polytope in (1) is the same at both inputs. Its objective has Lipschitz constant at most $C m$ uniformly on the polytope, since the ordinary minima have fixed Lipschitz constants. For $0<\epsilon<1$ choose $m=\min(k,\lceil 1/\sqrt\epsilon\rceil)$. The error term vanishes if $m=k$, and otherwise $1/m\le\sqrt\epsilon$. This proves (2), using boundedness for the other values of $\epsilon$. At two inputs with $R_k\ge c>0$ take $m=\min(k,1+\lceil C_4/c\rceil)$ to get the Lipschitz assertion. If the two positive parts differ by at least half the larger one, (2) bounds the difference of the squares by $C\epsilon$. Otherwise the local result with $c$ equal to half the larger one proves the same bound. Finally round the entries in (1) down to multiples of $1/m$. There are boundedly many coordinates of size $O(m)$, hence only polynomially many vectors in $m$, and the rounding changes any objective value by $O(1/m)$. Taking all nonempty subsets of the vector list proves the last assertion of Theorem 1. $\square$

## 5. A rate on long events at both traces

Use the graph and omissions of [AllPairs (3)](AllPairs.md). Thus $L$ is either optimal loss in $[\eta/\log k,c/\log k]$, $d$ its required pressure and $u$ the corresponding finite law. Put $K_k=\exp(C\sqrt{\log k})$ with sufficiently large $C$. Use $w_j$ for the event lengths, write $D(u)=D(f(u))$ and likewise for the $g_j$ and $R_k$. All assertions here apply after a **single** omission of losses of total length $o(1/\log k)$. In particular they do not discard additional parts for different length thresholds.

**Theorem 4.** There is a law $v$ from a fixed finite list of algebraic laws such that with $b=g(v)$ and for $1/k\le t\le1$,
$$
          \sum_{w_j\ge t} w_j|g_j(u)-b_j|
             \ \le\ C\left(\frac{K_k}{N}+\frac{1}{k^2t}\right).   \tag{6}
$$
When $ktR_k(u)\ge C'$ the second term can be dropped. For each threshold there is also a law $v_t$ with $g_j(v_t)=b_j$ on the indicated events and
$$
              |u-v_t|\le C\left(\frac{K_k}{Nt}
                                     +\frac{1}{k^2t^2}\right).    \tag{7}
$$
Here too the second term can be dropped under the same condition. The law $v_t$ need not maximize the whole table.

**Proof.** The actual comparison [SecondPrice (3)](SecondPrice.md), from strict recovery and AllPairs, gives
$$
           \mathscr P(f(w))-\mathscr P(f(u))\le C K_k/N
                        \qquad\text{for every law }w
$$
on the same polytope. Write $D=\sum_i t_i D_i$ as in [CorrectionProfiles (10)](CorrectionProfiles.md), with normalized nonnegative weight generators $a_i$, $\sum t_i=1$ and common maximizers. Put $\delta_i=V_i-D_i(u)$, where $V_i=\max D_i$. The uniform correction bound gives $\sum_i t_i\delta_i\le C/k$. We can fix common constants on all the finite lists, writing $s$ for an upper bound on the number of generators.

For any $0<t\le1$ take a large fixed $H$ and find a multiplicative gap $[\theta/H,\theta)$ containing no $t_i$, with
$$
              t/(2sH^s)\le\theta\le t/(2s).
$$
Indeed the $s+1$ candidate upper ends are $t/(2sH^j)$, $0\le j\le s$. Every event of length at least $t$ belongs to the support of some $a_i$ with $t_i\ge\theta$. Let $w$ be nearest to $u$ in the common maximizing set of these larger generators. By the linear error estimate of [CutValues Lemma 2](CutValues.md),
$$
      x=|w-u|\le C\max_{t_i\ge\theta}\delta_i,\qquad
      D(w)-D(u)\ge \tfrac12\sum_{t_i\ge\theta} t_i\delta_i
                              \ge c_0\theta x .                  \tag{8}
$$
Indeed the smaller terms cost at most $C_0s\theta x/H$ by Lipschitz continuity. Choose $H$ once sufficiently large. By the pressure comparison and (2),
$$
       c_0\theta x\le D(w)-D(u)\le C K_k/N+C\sqrt{x}/k.
$$
Absorb half the lower bound by the square inequality to get (7) for $w$ and bound the sum of the large-generator deficits in (8) by the right side of (6). If $R_k(u)>0$ one always has
$$
              R_k(u)-R_k(w)\le Cx/R_k(u).
$$
This follows from the Lipschitz bound for the squared positive part when $R_k(w)\ge0$. Otherwise (2) gives $R_k(u)\le C\sqrt x$ and the same conclusion follows. Thus for $ktR_k(u)$ large enough one can absorb the entire correction difference with only a change of constant in (8), giving the improvements claimed.

For example take $t=A/k$ for a fixed sufficiently large $A$. The preceding argument fixes a law $w_0$ maximizing all generators above the resulting cutoff $\theta_0$. Its distance to $u$ is at most $C/A$ also directly from $\sum t_i\delta_i\le C/k$. For each $t\ge A H^s/k$ the generators selected at $t$ form a subset of those selected at $A/k$. Their joint maximum values on the positive support have only finitely many possibilities by CutValues Theorem 1. Consequently all the $w$ at these thresholds give the same $g_j$ as $w_0$ on their respective selected supports, by the $C/A$ distance bound, Lipschitz continuity and the positive gap in the fixed finite lists. At each large generator $i$ take a nearest individual maximizer to $u$, at distance $O(\delta_i)$. This gives the same values also, by the very same finite-list argument, since $\delta_i\le C/(k\theta)$. Hence $|g_j(u)-g_j(w_0)|\le C\delta_i$ on its support. For an event of length at least $t$ at least half its length comes from the large generators. This proves the sum bound with $g(w_0)$ there.

Choose the stated $v$ by taking one fixed point in each nonempty set of maximizers for the selected generators at $A/k$ with the prescribed joint values on their support. All these choices involve fixed semialgebraic conditions over the real algebraic numbers, so algebraic points suffice. This uses only the selected generators. The remaining generators need not be maximized at $v$. At $t\ge A H^s/k$ take $v_t=w$ as above. For $1/k\le t<A H^s/k$ the extra events each have length $O(1/k)$, absorbed by $C/(k^2t)$. Use $v_t=v$ and the bounded diameter of the law polytope for (7). Choose $C'$ large enough to exclude this last range in the improved assertion. $\square$

In particular every individual ordinary value on an event with $kw_j\to\infty$ has error $O((kw_j)^{-2}+K_k/(Nw_j))$ from the fixed list. The weighted estimate on events of length at least $k^{-1+\epsilon}$ for fixed $0<\epsilon<1$ is $O(k^{-1-\epsilon})$. These estimates do not control the law within a common level set. They also leave open how much score can be covered during the passage between tuples. No true jump is inferred from the pressure approximation.

## 6. Checks

Run `python3 -B scripts/peak_paths/interior_cuts.py`. The first test enumerates a model of three groups with three step labels per group and one to four cuts. It avoids exact equality to a step, includes splitting within a group, and checks the replacements against the individual step labels. There are 82,250 interior tests, 110,472 single-occurrence replacements (66,824 with a split group) and 53,500 outer tests. The second part checks near cancellation and separate requests on 200 integer examples with 115,200 original path units. Here the near incidence columns are directed arcs, so cancellation reduces to removing cycles. These are checks of the operations in §§2–3. The proof for general columns, ties and arbitrary grid sizes is analytic.
