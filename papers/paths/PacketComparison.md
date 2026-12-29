# A Pell comparison for the paired pressure

[PacketCuts](PacketCuts.md) approximates the pressure at a given tuple. We compare **different** tuples. In the large correction case an essential point is that the two competitors used for interpolation can have very different correction sizes. They need not be optimal at their own prices.

## 1. The graph estimate

Use the full small-loss graph and the fixed data of [PellComparison §1](PellComparison.md) and [StepRecovery](StepRecovery.md), with
$$
       W=\sqrt{k/\log k},\qquad \rho=W/k,\qquad
       \eta/\log k\le L\le c/\log k.
$$
Let $U$ satisfy $W\le U=o(k)$. Use $U$ in place of the accuracy parameter called $L$ in [PacketCuts (1)–(2)](PacketCuts.md). Thus for every sequence of center tuples in the family under consideration, including subsequences, and any $a,b\in\{C_i,TC_i\}$, require
$$
 \begin{gathered}
       \text{no bounded }j\text{ has } k\prec|a-b+jZ|_N\prec N/U,\\
       |j|=O(U),\quad |a-b+jZ|_N=O(k)\quad\Longrightarrow\quad |j|=O(1).
 \end{gathered}                                                    \tag{1}
$$
Here $\prec$ denotes little-oh and $N=2Mk$.

**Theorem 1.** Fix $c_*>0$. On any part of the two traces with (1) and
$$
                 \mathscr P_\infty(C,u)-D_k(u)\ge c_*/k          \tag{2}
$$
for the extracted comparisons, the following cover suffices, with $\exp(O(\sqrt{\log k}))$ strips in each family:
$$
 \begin{array}{ll}
         \text{loss intervals of length }O(\rho),&
                       \text{pressure unrestricted},\\
         \text{pressure intervals of length }O(U/N),&
                       \text{loss unrestricted}.
 \end{array}                                                       \tag{3}
$$
The second length can thus be $O(W/N)$ even when the error of using ordinary pressures is at least $c_*/k$. In (2) one may instead require $d-D_k(u)\ge 2c_*/k$, by StepRecovery. Constants need not be uniform over seeds or over choices of the family satisfying (1).

The proof gives a comparison for a **single** law at three tuples. We use $D_j,\mathscr P_j$ for the ordinary and paired pressures at tuple $j$, always using the law from tuple 2. Put $\lambda=2+\sqrt3$, $\alpha=\lambda^{-1}$. With the grouping below and the third tuple of PellComparison (4), we prove
$$
               \mathscr P_2\le (1-\alpha)\mathscr P_1+
                                 \alpha\mathscr P_3+O(U/N).      \tag{4}
$$
In particular the better error relative to the convex interpolation does not require a separate upper estimate by the ordinary pressure at tuple 2.

## 2. Simultaneous refinements

Use the groups of [PellComparison §3](PellComparison.md), retaining the larger fixed break margins needed in StepRecovery. The first and second tuples are arbitrary in one group. For each independent chain let $p$ denote the integral shift of its first center relative to a reference in the group, copied along the chain and reflected with sign change as usual. Each shift is $O(W)$. Choose the reference **after the first refinement below** and before making the lists in (6). Use superscripts or tuple subscripts on shifts as needed. Write $l$ for the integral winding in the lift of the angular difference between tuples 1 and 2. The new displacement $w'$ from tuple 1 at a chain is given by
$$
 w'= (2-a_0)w-Dl,\qquad w=p_2-p_1,                               \tag{5}
$$
with $D$ the Pell parameter and $a_0$ as in PellComparison §2. Thus at tuple 3
$$
     p_3=(1-\alpha)p_1+\alpha p_2+O(1).
$$
For the angular shifts $T p\bmod N$ in the common lifts, tuple 2 is instead $(1-\alpha)$ times tuple 1 plus $\alpha$ times tuple 3 up to $O(1)$ steps.

Here and below we may make the following finite refinements at any fixed integer level $m$, with a cost polynomial in $\log k$ at fixed $m$.

* Record each conjugate position in a box of size $1/m$ on the normalized circle, using compatible lifts. Compare differences of any bounded translates of the base list, including $a-b+jZ$, on the sample circle, keeping sign and ratio bins of factor $1.01$ above $k$ steps and one small class below. Include the signed affine comparisons for ordering **all** ordinary height events and computing lengths of available cut intervals at their endpoints, using this same size threshold in steps. Here the lists are those of [ReserveCuts §1](ReserveCuts.md), including the ordinary times with zero costs. These expressions are affine in lifted angles, sites and constants, after specifying the labels and lifts. It suffices to record the comparisons for every bounded formal choice of the labels and lifts. We use both possible signs and allow a zero. Orders needed for the chain law are already fixed by PellComparison.
* Use integer base expressions $A$ of type $C_i+jZ$ or $TC_i+jZ$, and the same for $B$. Write $\bar A,\bar B$ for the values at the group reference. An expression of the first type moves by $p_i$, and one of the second type moves by $Tp_i$ modulo $N$. Write $s_A=0$ in the first case and $s_A=p_i$ in the second. For each pair of such expressions list the sample indices $X$ with
$$
                 |X-\bar A|_N,\ |TX-\bar B|_N\le m k .           \tag{6}
$$
There are boundedly many by the two-arc argument of PacketCuts. A label $(A,B,X)$ at another tuple means the two samples
$$
          I=X+T s_A+s_B,\qquad TI=TX+s_A+T s_B\pmod N.          \tag{7}
$$
This is an exact pair. Conversely any pair within a fixed multiple of $k$ of $A,B$ is represented for large enough fixed $m$, by subtracting the shifts in (7). The residuals $I-A$ and $TI-B$ in these lifts are constants plus integral linear forms in $p$ with bounded coefficients.
* For the labels record signs of the relevant **integer** comparisons, and their exact values when bounded. These include comparisons between residuals, with constant integer offsets, relative to the same translated origin, endpoint or fee. Include also physicality $I+1\ne0\bmod M$, and the exemptions of PairedProgram. More explicitly one may record all signs and all values of size at most $m$ for sums of at most $m$ of the following constants with either sign, plus an integral linear form in $p$ with coefficients bounded by $m$: lifted $\bar A,\bar B,X,TX$, $Z,H=Z/2,E',N$, and integers of absolute value at most $m$. For the vertical wall comparisons use the residue of $X+1$ modulo $M$ with either nearest lift and add $s_A+s_B$, since $T=1\bmod M$. Record both orientations. In the finite lists take all auxiliary bounded indices, translation sizes and lift bounds up to $m$. These sign and value tables cost only a fixed factor at this level.

We clarify the use of increasing levels. If no fixed refinement and error constant suffice in (4) for all large grids, take counterexamples at level $m$ with the error divided by $U/N$ exceeding $m$, on grids tending to infinity with $m$. Every fixed finite list is then available eventually. We can pass to subsequences and all bounds and lists used below are fixed along the resulting sequence. This argument proves the assertion with some fixed level and uniform constant. The earlier physical band grouping stays fixed in this reasoning.

Two consequences on this counterexample sequence will be used repeatedly.

1. Any of the recorded real differences in steps at tuples 1,2,3 that is $O(k)$ at one is $O(k)$ at all three. Otherwise after extraction the large differences have the same sign and are comparable, within a factor two. Indeed the angular part at tuple 3 is the extrapolation with factor $\lambda$ and the site variation costs only $O(W)$ steps. If a base difference $a-b+jZ$ is $O(k)$, the two moving angular parts have **equal shift changes** from tuple 1 to 2, interpreting a site as having zero angular part. The change of the difference is $T\Delta+O(W)$ for an integer $|\Delta|=O(W)$. A nonzero $\Delta$ gives $|T\Delta|_N\ge cN/W$ by bad approximability, which is impossible. The same equality holds at tuple 3 by (5) and the common angular lifts. Comparing also to the reference gives $s_A=s_B$ at each tuple for close base expressions. Thus in their mutual comparison the angular terms disappear even relative to the chosen reference.
2. Every fixed integer sign comparison in the third refinement remains valid at tuple 3, with **the same exact value** when bounded. To see this, any bounded comparison at tuple 2 has the same value at tuple 1, so the relevant linear combination of displacement differences is zero. The same combination of windings is zero because the angular differences tend to zero in their lifts and the combination of windings is integral. Apply (5). If the comparison tends to infinity in absolute value at tuple 2, it does so with the same sign at tuple 1. Physical interpolation up to $O(1)$ then keeps the sign. This argument includes ties at excluded wall starts, which cannot be decided just by relative angular accuracy.

## 3. Getting small exterior mass at both competitors

The law from tuple 2 is admissible at 1 and 3 by PellComparison. In particular all ordinary assignments with the same slot and time labels have exactly the same charges. By (2) and [SparsePairs (3)](SparsePairs.md) fix $m_0$ sufficiently large that at tuple 2 every assignment on a height event of length at least $A/k$, with some available cut width of supremum at least $m_0/k$, has excess greater than $1/m_0$. Here $A$ is the constant in SparsePairs.

There are fixed $A',m'$ so the analogous statement with length at least $A'/k$, width at least $m'/k$ and excess greater than $1/m_0$ holds at both 1 and 3. To check it, describe the event by the list of heights bounding it from below and from above, according to the active slots and the times retained in the window. Use all translates in the bounded ranges. Every upper minus lower difference is at least the event length. Thus the same strict choices of slots and retained times are available at tuple 2 for a height interval of length at least $A/k$, by the first refinement with $A'$ sufficiently large. This does not require reproducing the order of events *outside* that interval. If an extra fixed seam is used it may be included among the bounds. The order of the retained marks themselves is unchanged. For a cut between two marks the width comparison is direct. With a moving outer end it is affine with slope one or minus one and is evaluated at the corresponding extreme of the event. For example the largest distance from the left outer end to the first assigned mark is that mark plus the **minimum** upper height bound. Apply the recorded comparisons to each such sum. For the right end use the maximum lower height bound in the same way. A width with both outer bounds is the full constant. Taking $m'$ sufficiently large gives the claimed transfer, since the ordinary minimum and the assignment's cost coincide across these events. All large-constant comparisons here can alternatively be checked by the factor $1.01$ bins and the $O(W)$ extrapolation error in steps. In particular differences in the small bin stay below $3k$ steps at all three tuples.

Apply the proof of [SparsePairs Lemma 2](SparsePairs.md) to the **actual** paired minimizers at 1 and 3. Discard events shorter than $A'/k$ and the changes of conventions as there. A cut farther than $2m'/k$ from all time marks forces excess at least $1/m_0$ on the other heights. Its integrated amount is $O(1/k)$ by the ordinary wall bound. Pairing shows that the same bound holds outside the pairs with both ends near the marks. This proves the required exterior mass estimate for all three tuples. In this step a large correction was required only at 2.

## 4. Identifying the finite programs

Use the construction of [PacketCuts §§2–4](PacketCuts.md) at tuple 2, with the constant $B$ and the neighborhoods large enough for §3 here. Use the same class representatives, translations, $P_0,R$, time seam and packet labels at 1 and 3, moving the representative positions. We explain why these identifications are valid. We are still on the extracted sequence of §2.

* Class membership with any fixed translation is the same at all three tuples. Within a class the changes of offsets relative to the representative cost only $O(W)$ steps, by consequence 1 in §2. For translated arc centers farther apart the large signed comparisons preserve the gap order and size up to a fixed factor. The time seam is separated by order $N$ from all these centers, and the normalized movements tend to zero. Thus the near and far intervals, including the block completion, have the same description. In checking this last assertion, an endpoint of a slot close to a candidate interval comes from a site, hence is well inside the translated range as in PacketCuts §2. Else the slot is unchanged there.
* Use (6) for all pairs of translated representative arcs, allowing the additional bounded translations for the completed blocks. Formula (7) gives the **same** near-near labels, including the ones that are not eligible. Indeed on subtracting either translated origin the coordinate changes by $O(W)$, and the choice of $R$ avoids radial boundaries by order $k$. Use this choice also for all candidate pairs up to the doubled radius as in PacketCuts §2. This checks both inclusion and exclusion. In particular any new candidate at tuple 1 or 3 would pull back to a candidate at tuple 2 with the same radial decisions. For the block completion, slot memberships are determined by comparisons with the site endpoints in the bounded lifts. Far from the endpoints these have stable signs. At close endpoints they reduce to integer comparisons of §2 after removing the common angular change. An endpoint at a half integer can equally be tested using its two adjacent integer vertices. If a sample is itself at an edge of a block, record the slot containing the vertex, not the previous step. This also verifies the low memberships. Uniqueness of the translated arc for each sample gives a simultaneous identification of the pair involutions, including self-pairs.
* Physical exclusions use precisely $X+1+s_A+s_B\bmod M$ in (7). For the finite exemptions, a possible equality with $C+iT+j$ implies proximity to a bounded translate of a site since $T=Z-1$. Thus an equality test is covered by the same small integer comparisons. The same holds for the conjugate. All eligibility decisions are therefore preserved, in particular those where a wall or exemption is **hit exactly** at tuple 2.
* Within a near interval each fixed time relative to the interval center has changed by $O(W)$ steps. Different packets at 2 are separated by gaps of length divided by $U$ tending to infinity. Their order is preserved. Bounded differences within packets are preserved **exactly** by the second consequence of §2. Include the two neighboring vertices of all fee and endpoint midpoints, which are entirely fixed. This gives the identical list of specified steps, active slots, and assignments of variables to prefixes on the lifted time line. For these comparisons, $O_i$, changes of lift and $jT$ require only bounded multiples of $Z,H,E',N$ and bounded integer offsets besides the base expressions in §2.

In particular the minimizers at 1 and 3 can be put through the temporary moves in PacketCuts §3 with the same packet rules. One can also see this without applying (1) to the competitors: the interval rule (5) there transfers with the exact packet labels. The number and lengths of packets are bounded, the free total is at most $B/k$, and after the moves the finite tests of PacketCuts §4 have errors at most $C_0/N$ with a single constant at all three tuples. Increase $B,C_0$ in advance if necessary. Omit the optional wall test. All three amount systems are nonempty, including the one at 2.

## 5. Interpolating the right sides

For the identified systems use both signs for equalities and denote the three programs by
$$
         P_j=\min_{A x\le b_j} \bigl(\gamma\cdot x+g_j\bigr).
$$
The matrix $A$ is fixed after extraction. The vector $\gamma$ depends on the common law and is bounded. The only varying right sides and objective constants are affine in the lifted evaluation times and site coordinates with bounded coefficients, by the prefix formula [PacketCuts (6)](PacketCuts.md). In step units each time on the list is a fixed translate, a base expression, or a label in (7), up to constants common to all three tuples. For a near endpoint of radius $Rk$ even the integer rounding is common, since the center is integral. For the seam use the same integer. Consequently
$$
   |b_2-(1-\alpha)b_1-\alpha b_3|+
   |g_2-(1-\alpha)g_1-\alpha g_3|\le C_1 W/N.                     \tag{8}
$$
Indeed angular parts have bounded step error under this interpolation and the other variable terms cost at most $O(W)$ steps. This includes changes of exact slot totals. No relaxation of pairing or of those totals is made in (8).

By ordinary linear programming duality the minimum as a function of $b$ is a maximum of linear forms with a common bounded list of coefficient norms. For clarity, use dual variables $y\ge0$ with $A^{\mathsf T}y=-\gamma$, and maximize $-y\cdot b$. One may choose an optimal vertex since the primal is feasible and bounded and the dual is pointed. Its positive columns are independent, so its norm is bounded by the fixed minors and the bound on $\gamma$. Evaluating the maximizing form at tuple 2 also at 1 and 3 gives
$$
               P_2\le (1-\alpha)P_1+\alpha P_3+O(W/N).
$$
PacketCuts §5 gives $\mathscr P_2\le P_2+O(U/N)$, and the minimizers transferred in §4 give $P_1\le\mathscr P_1,\ P_3\le\mathscr P_3$. This proves (4), contradicting the choice of the sequence. In particular the error and refinement can be fixed before making the cover.

To obtain (3), use the law at tuple 2 as above. At each group take tuple 1 within $\rho$ of its infimum of loss. Remove losses within $C_2\rho$ of that infimum. By the physical comparison of [PellComparison §4](PellComparison.md), tuple 1 beats the score of each remaining point and the corresponding tuple 3 beats that point as well, allowing the full bounded mean offsets in [StepRecovery](StepRecovery.md). Use strict recovery there at pressure $\mathscr P_j-O(1/N)$ whenever $\mathscr P_j$ is bounded away from zero, and otherwise the comparison below is automatic since $d\to D_*>0$. With $d_0$ the infimum of remaining pressures in the group, this gives
$$
             \mathscr P_1\le d_0+O(1/N),\qquad
             \mathscr P_3\le d_2+O(1/N).
$$
Use $d_2\le\mathscr P_2+O(1/N)$ and (4). Hence $d_2-d_0=O(U/N)$ and the group count proves (3). Both uses of optimality work on the closed graph and on the strict right trace. $\square$

This result concerns the part of the graph with (1)–(2). The alternatives in (1) still have to be controlled if those restrictions are to be removed. Nor is horizontal coverage of a small pressure interval alone an estimate for the loss passed through it by a continuous branch.

### Replay

~~~sh
python3 -B scripts/peak_paths/packet_comparison.py
~~~

The regression checks 3,840 synthetic triples of pair labels on 16 Pell grids. It verifies 11,520 pair incidences, 1,920 exact wall equalities, 7,680 lifted right-side comparisons, 1,920 integer ties and 15,360 size-bin checks, using integers and $\mathbb Q(\sqrt3)$. These tests concern (5)–(8), including reflected and stationary labels. They do not classify the families of actual optimum tuples.
