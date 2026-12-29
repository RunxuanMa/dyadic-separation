# Small packets at the two moving ends

We prove that the exact conjugate test can be reduced to height measure $O(1/k)$, including both end intervals of the time window. This removes the small positive correction restriction in the Lipschitz and long-event results. The constants need not be effective.

The ingredients are the ability to use a *discarded* expensive assignment as a supply of pairs, and an arithmetic bound on connected components. The latter bound is independent of the radius at which we separate occurrences that may be moved to new heights from ones that must be kept together.

## 1. Statement

Use [InteriorCuts §1](InteriorCuts.md) with the same fixed data and bounded signed fee box. Use the partial tests and exceptional heights of [CorrectionProfiles §2](CorrectionProfiles.md), so that on unused height measure one completes the test by ordinary minima on self-conjugate walls. In particular $B(f)$ denotes the smallest total measure of a partial test giving the exact minimum after completion. In this note the full height period has measure one.

**Theorem 1.** Uniformly on this box and over the center tuples,
$$
                      B(f)\le C/k .                               \tag{1}
$$
Consequently, with the actual pairs, we have the exact formula
$$
 R_k(f)= k\left(\mathscr P(f)/c_k-D(f)\right)
       =\min_{z,r}\left(z\cdot f-\sum_I r_I g_I(f)\right),
       \qquad |z|_1+|r|_1\le C' ,                                 \tag{2}
$$
on the compact polytope of [CorrectionProfiles (4)](CorrectionProfiles.md) with retained measure at most $C/k$. In particular
$$
                  |R_k(f)-R_k(\tilde f)|\le C''|f-\tilde f|_\infty .
                                                                    \tag{3}
$$
There is no sign or lower bound assumption on $R_k$. The small measure is an existence assertion. Other exact minimizers can use large amounts.

**Corollary 2.** In [InteriorCuts Theorem 4](InteriorCuts.md) one can drop the second terms on the right in both (6) and (7) for $t\ge C_0/k$ with $C_0$ sufficiently large, without any hypothesis on the correction. In particular both optimal traces outside the stated loss omissions admit a single algebraic vector $b$ from a fixed finite list with
$$
            \sum_{w_j\ge C_0/k} w_j|g_j(u)-b_j|\le C_1 K_k/N ,
                    \qquad K_k=\exp(C_2\sqrt{\log k}).             \tag{4}
$$
The result for $1/k\le t<C_0/k$ remains as in InteriorCuts.

The polytope description follows from (1) by completion. All ordinary minima are uniformly Lipschitz, giving (3). In [InteriorCuts (8)](InteriorCuts.md), take the fixed factor $H$ as there. The error due to the correction change is now at most $Cx/k$, absorbed in $c_0\theta x/2$ for $t\ge C_0/k$, since $\theta\ge t/(2sH^s)$. The rest of that proof applies with $C_0\ge A H^s$, proving Corollary 2.

## 2. An arithmetic component bound

Use sample indices modulo $N$, with $N\asymp k^2$, $T=Z-1$, $T^2=1$, $TZ=Z$ modulo $N$. The step $Z/N$ differs by $O(1/N)$ from the fixed badly approximable rotation of [GridPressure](GridPressure.md). In particular for each fixed $D<\infty$,
$$
  d=o(k),\quad d\in\mathbb Z,\quad |d Z|_N\le Dk
                         \quad\Longrightarrow\quad d=0           \tag{5}
$$
eventually, with $|\cdot|_N$ distance to $N\mathbb Z$. Indeed otherwise $|d|\|dZ/N\|$ tends to zero, and the discrepancy to the irrational step in this product is $O(d^2/N)=o(1)$.

Fix an integer $b$ and at most $b$ (possibly moving) origins modulo $N$. Keep any subset of samples $s$ for which both $s$ and $Ts$ are within $D k$ of these origins. Take $d_0=o(k)$ positive. Put edges between such samples for either of the following relations:
$$
          s'=Ts,\qquad s'=s+jZ+d,\quad |j|\le b,\quad |d|\le d_0
                   \quad(j,d\in\mathbb Z).                      \tag{6}
$$
The second relation accounts for changing slots and keeping the times very close. We may also join all samples in a specified union of at most $b$ further arcs of length at most $d_0$ into a single clique.

**Lemma 3.** Component sizes are bounded by a constant depending only on $b$, for every fixed $D$ and all sufficiently large grids. The threshold may depend on $D$ and the sequence $d_0$.

**Proof.** First omit the clique. Label each sample by one origin for itself and one for its conjugate. Along a simple path also record the parity of the number of conjugation steps from its start. Among $2b^2+1$ consecutive vertices there must be a repeated label and parity. For the two samples $s,s'$ so obtained,
$$
              s'-s=jZ+d+Te,\qquad |j|=O_b(1),\quad d,e=o(k)
$$
modulo $N$, by (6) and the identities above. Both the difference and its conjugate have norm at most $2Dk$. They are respectively
$$
                  (j+e)Z+d-e,\qquad (j+d)Z+e-d .
$$
Thus (5) gives $j+e=j+d=0$, and $s=s'$, a contradiction. All path lengths are therefore bounded. Degrees are bounded as well. For each $j$ and each origin for $Ts'$ there is at most one $d$ in (6), by applying (5) to the difference of two candidates, using $T=Z-1$. This proves the first assertion. Each extra arc likewise contains at most $b$ samples by the same argument on the conjugate origins. Hence the clique joins only boundedly many of the original components. $\square$

## 3. A reserve of diverging size

Suppose (1) fails and extract grids with $k B(f)\to\infty$. On each take an exact minimizing full test. We use the finite subdivision by permissible paths and charges as in [InteriorCuts §3](InteriorCuts.md), with all endpoint conventions understood up to sets of height measure zero. We count measures in this proof in units of $1/k$, i.e. **size** means $k$ times height measure with the mixture weights included. A path has at most $H$ internal cut occurrences, counting repetitions. The charge vector of a full path is denoted by $a$, in the units of $\mathscr P/c_k$. On an ordinary event $I$ at nonexceptional height it is an average of ordinary assignments, by [ChargedRows Lemma 2](ChargedRows.md). Hence its excess $a\cdot f-g_I(f)$ is nonnegative there.

Keep as mandatory all exceptional choices. They have bounded size. Divide the rest into classes by ordinary event, charge vector and the interior or noninterior flag of [InteriorCuts (4)](InteriorCuts.md). After extraction every class has bounded size or size tending to infinity, since the number of classes is bounded. Keep as mandatory all bounded classes too. Let $B_0$ be a fixed bound on the total mandatory size on this sequence. Call the other classes large.

There must be a noninterior large class, by [InteriorCuts Lemma 3](InteriorCuts.md). Choose one, with event $I_*$ and charge $a_*$. Then $k|I_*|\to\infty$. There is an ordinary assignment of cost at most $a_*\cdot f$ skipping an end, since every assignment in the average of a noninterior path skips an end. Use its first or last internal cut at such an end. The supremum of its available width on $I_*$ is at least $|I_*|$. By [ReserveCuts §2](ReserveCuts.md) there is a time interval of length $w$ with $kw\to\infty$ in that slot, usable on a set of nonexceptional heights of size tending to infinity. There **any eligible sample** in the interval can be supplied alone, with all other cuts on self-paired walls and this same ordinary cost. Call this the reserve.

Take an integer $L\to\infty$ with $L=o(k)$ and $Lw\to\infty$. In the rest of the proof we may insert a bounded string of missing cuts in any allowed gap of at least $L-O(1)$ integer steps free of intervening marks. We can leave fixed buffers about the ends, placing the cuts in order so that every conjugate is in the reserve. Here and below for a gap delimited by ordinary marks or outer endpoints we use their real positions in steps, allowing fixed rounding and group errors.

Indeed take disjoint blocks of length at least $c_H L$ inside the gap, one for each required cut. Read samples in slot $i$ as $s=O_i+n$, with $O_i=(i+1/2)Z$, $n$ the integer time. The rotation estimate of [ReserveCuts §3](ReserveCuts.md) gives any fixed number of hits of $T s$ in the specified reserve slot and time interval, uniformly over the starting sample. One can use repeated blocks of length $O(1/w)$, which is $o(L)$. The same bounded exclusions apply there: the blocks can be taken of length at most $k$, the modified starts and conjugate exclusions are bounded in number and only boundedly many physical crossings and self-pairs occur. The cut is low in the available slot by [PairedCuts (9)](PairedCuts.md), and its partner is low by the reserve. Each inserted cut now costs one request on a separate portion of the reserve. In particular we can do this with any bounded total size of insertions. These requests are in addition to the paths on which we make the insertions.

This use of a reserve does not require a small fee. Every large class will spend only bounded size on its new paths, each of excess at most the original excess of the class. We may therefore charge any bounded size of these extra requests to the chosen noninterior class. We give the simultaneous accounting in §6.

## 4. Pieces of paths

Use **only large classes** in the division below. Fix $D\ge1$, to be chosen large but constant. For an occurrence in a path, its position in this paragraph is its integer time $n$ in the actual common lift, before adding $O_i$. At a nonexceptional height the ordinary marks in the window are fixed on its event $I$, including all zero marks. Use their real positions $E'\tau$ in steps, *one per distinct time*. Group the cuts and these positions by successive spacings at most $L$. A group has diameter $O(L)$ since the number of cuts and marks is bounded. Different marks are separated by more than $2k$ steps, and at the nonexceptional heights are more than $4k$ steps from the ordinary outer times. All step offsets in a mark are bounded.

Use the following pieces of the path, omitting empty ones.

* Make one piece of all the cuts in groups containing a mark, combining all such groups of the path. This is a fixed piece.
* Make one piece of the cuts in each remaining group. Call this piece fixed if any of its times is within $Dk$ steps of either
$$
                       -E'\sup I,\qquad E'(J-\inf I).             \tag{7}
$$
Otherwise call it movable.

The terms fixed and movable specify the operations below. They do not change the class partition. In particular the two times in (7) are the extreme outer times over the entire event, not the two ends at the height of the path.

**Lemma 4.** The following two operations are available, using at most $H$ insertions per path as in §3.

1. Keep any nonempty subset of the fixed pieces of a path, at its original height and with all their occurrences intact. Complete to a path of cost at most $a\cdot f$, with each other cut supplied by insertion.
2. Keep one specified occurrence in a movable piece, with no other original occurrence required. Complete as above at any of a set of nonexceptional heights in the same event of size at least $cD-C$, for all sufficiently large grids. Here $c>0,C$ are independent of $D$ and of the occurrence.

In both statements the matching for retained occurrences is to be imposed separately. Only the inserted ones use the reserve.

**Proof.** In the first operation, if the combined piece about the marks is kept, place all missing cuts in the same gaps of the marks as in the original path. Every interval for a nonempty missing string, bounded by retained cuts, marks or the exact outer ends, has length at least $L$ up to bounded errors. Here a missing string is taken maximal in such an interval. Indeed a cut adjacent to another cut or mark at distance at most $L$ belongs to the same group. If an outer bound intervenes, there is more than $4k$ room to the extreme mark, and a missing cut next to a retained cut is separated from it by more than $L$. Insertions therefore preserve the order and all individual step comparisons at each mark, even for a split group.

If the combined piece is dropped or absent, take a cheapest ordinary assignment among those giving the original charge average. All retained occurrences are farther than $L$ from every mark. Their ranks are compatible with **each** assignment in this average: for a cut in slot $i$, every earlier mark goes to a slot at most $i$ and every later mark to a slot greater than $i$, by [ChargedRows (7)–(8)](ChargedRows.md). Thus we may place the other cuts according to the chosen assignment. Between retained groups with no intervening mark we have more than $L$ steps. For the gaps against marks the same separation holds. Where no mark intervenes at an end and we need cuts between the outer bound and a retained group, the original missing cuts were already on that side with a gap of more than $L$ to the retained group. All gaps bounded just by marks or a mark and an outer bound have the required length. This proves the first operation, since all mark groups that were dropped are now assigned in full.

For the second operation use the same cheapest-assignment argument. The one time is farther than $L$ from all marks. Between two marks it is available with room on both sides throughout the nonexceptional part of $I$. If it precedes the first mark, its separation from $-E'\sup I$ is greater than $Dk$, on the inside by its original feasibility. Thus it is available with at least $L+O(1)$ steps of room to the left on a subinterval of length at least
$$
                  \min\{|I|,(Dk-2L)/E'\}.
$$
The other outer end is beyond the first mark. The argument after the last mark uses the other time in (7). In all cases $k|I|\to\infty$, $E'\asymp k^2$ and the exceptional heights have bounded size. This proves the lower bound. The window always contains a mark since the list repeats with period one and $J>1$. $\square$

## 5. Thinning on disjoint sets of pair equalities

Use an original matching of equal amounts on every nonself pair as in [InteriorCuts Lemma 3](InteriorCuts.md). Give each occurrence a label according as it is self-paired or has its match in a mandatory path, a fixed piece or a movable piece. To do this one may split paths. In detail one may give each path of the finite subdivision an interval of its amount, use that interval for each occurrence, and match the intervals separately for each pair by piecewise translations. Labels require only finitely many subdivisions for a fixed grid. All these pieces of the measures can be interpreted as mixtures on the original height intervals.

For now keep every fixed piece containing a match to a mandatory occurrence, on the requested portions. Their total size is at most $H B_0$. For the next step consider **only matches between fixed pieces**. Use a row per sample pair used in these matches, with one sign at each end. In the column of a fixed piece count only occurrences labeled as matched to a fixed piece, with their signs. Each column is integral of norm at most $H$. The full amounts give zero in all rows.

**Lemma 5.** We can retain amounts of fixed pieces including all those just required, at their original heights, so these rows still give zero and the total retained size is at most $B_1$ independent of $D$.

**Proof.** Every sample in a row and also its conjugate are within $(D+C)k$ steps of one of a bounded list of origins. These origins are the times (7) and the mark positions, translated by the available $O_i$, over the bounded lists of events, slots and lifts. Within an individual group of §4 all sample differences are $j Z+d$ with bounded $j$ and $|d|=O(L)=o(k)$. In the combined piece the samples lie in a bounded list of arcs of length $O(L)$ about the translated marks. Apply Lemma 3 with $b$ sufficiently large and $d_0=C' L$ for a fixed $C'$. It puts both ends of each row, and all rows touched by one column, inside a single component of bounded size **independent of $D$**. The number of components need not be bounded independently of $D$.

The required pieces create a row imbalance of total $\ell^1$ norm at most $H^2 B_0$. In each component, the remaining amounts cancel the imbalance there if all used. Apply the integer column reduction of [CorrectionProfiles (5)](CorrectionProfiles.md) to these remaining columns on that component. Keep just subamounts, of total size at most a fixed constant times the $\ell^1$ imbalance on the component, giving the same cancellation. A column with no row need only be kept on its required portions. Summing gives the assertion. $\square$

The selection in Lemma 5 is of **pieces**, even when different pieces belong to one full path. Take subportions of the original path interval for each selected piece, including the required portions. There is no obstruction from overlaps. On their union take precisely the subset of pieces selected there and apply operation 1 of Lemma 4. Its cost bound holds for every such subset and the size used is at most the sum of the selected sizes. The equalities in Lemma 5 are on integrated amounts, so the original matching between two fixed pieces need no longer be used.

## 6. Assigning the other requests

Keep all mandatory paths intact. The original matches between mandatory paths, and from mandatory paths to fixed pieces, are covered. Lemma 5 balances the fixed to fixed labels. For every occurrence in a mandatory path or a retained fixed piece with a match on a movable piece make a request for that one movable occurrence, in its original class and with the matched amount. Self-pairs require no action. The total size of the requests is at most
$$
                           B_2=H(B_0+B_1).
$$
No occurrence of a movable piece has to be retained for any other reason. In particular we discard matches between movable pieces.

Choose the constant $D$ so large that $cD-C>B_0+B_1+B_2+1$ in Lemma 4. This choice is possible by Lemma 5, whose bound is valid eventually for every fixed $D$. The requests can now be filled one by one on disjoint unused portions by operation 2. For each there is enough available size even after removing all portions already used. One may split the height mixtures arbitrarily, or equivalently use an extra unit interval at each height for the mixtures. There are only finitely many request types on each grid. The set of heights for the requests need not be the original portions occupied by their class. Only the event has to agree.

The insertions in the two operations generate size at most $H(B_1+B_2)$ of reserve requests. The reserve heights have size tending to infinity, so we can place those requests on unused portions as well, each with all its other cuts on self-pairs. This ends the construction. All pair amounts agree, including when some new pairs use samples also occurring in the original requests, since the balances add. None of the insertions or reserve paths rely on supply from the final ordinary fill.

The total size retained is bounded. At mandatory heights or portions the original costs have been kept. On each of the other retained portions we have charged an excess bounded by the nonnegative excess for a specified large class in the same event, including the reserve class for the auxiliary supplies. The total size debited to **each** large class is at most the entire bounded size used in the construction, so it is less than the size of that class on large grids. Integrating relative to the same ordinary baseline on each event thus pays for all the changes, even if excesses tend to zero at unrelated rates. Fill the unused portions by ordinary minimizing walls. This cannot give smaller cost than the original full minimum, hence gives equality. The retained portions include every exceptional height. We have constructed an exact partial minimizer of bounded size, contrary to $k B(f)\to\infty$. This proves Theorem 1. $\square$

The use of a constant $D$ *after* the size bound is important. Simply enclosing the two ends in arcs of size $Dk$ and reducing all row equalities at once would allow a constant increasing too rapidly with $D$ to fit the remaining requests into the allowed heights.

## 7. Checks and scope

Run `python3 -B scripts/peak_paths/end_packets.py`. The arithmetic check enumerates the pairs in boxes around synthetic origins, using $s=km-Mn$, $Ts=km+Mn$ modulo $N$, with integer $m,n$. It tests the labels on the graph before joining the extra arcs and tests the component bound under that join. On six Pell grids with four radii there are 173,904 samples and 1,124,192 time edges counted with direction and possible loops. The second check enumerates paths in an integer model with two staggered step groups. It checks the available gaps and step assignments for 402,536 selections of pieces, including 138,207 with a split group, and 99,141 individual replacements. It excludes exact step ties. The general conclusions, including the treatment of ties and the eventual bound independent of $D$, use the proof above.

This controls changes in the pairing correction at the **same** tuple. It does not bound the number of different tuples swept out while the optimal score moves in the loss band, or settle the number of genuine jumps.
