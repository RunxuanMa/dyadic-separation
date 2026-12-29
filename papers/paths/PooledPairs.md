# Canceling pairs before restoring the far cuts

The large correction hypothesis in [PacketCuts](PacketCuts.md) and [PacketComparison](PacketComparison.md) can be dropped. The point is to cancel **after pooling**, before requiring the actual conjugate equalities on the unrecorded pairs. The number of new balance rows is one. An exact cancellation on all the original pairs would require a growing number of rows.

## 1. A relaxation for every center tuple

Use [PairedCuts §§1–3](PairedCuts.md), the full mark lists of [ReserveCuts](ReserveCuts.md) and arbitrary bounded signed fees $f$. Use $D(f),g_I(f),c_k$ in [CorrectionProfiles §1](CorrectionProfiles.md). In particular $c_k=1+O(1/N)$, and $\mathscr P$ is the unboxed optimum with the original normalization.

Take a set of near times modulo $E'$ of size $O(k)$ contained in boundedly many intervals of length $O(k)$ in steps. Include at least the $5k$ steps on each side of every mark, including its lifts and the zero marks. Any other times are far. Use complete time blocks, so each sample is near or far according to its time. Call a sample **fixed** if it and its conjugate are both near. There are boundedly many fixed samples by the two-arc estimate of [SparsePairs Lemma 2](SparsePairs.md), including the boundedly many slot labels. This setup works without either arithmetic test of PacketCuts.

Use the exact heights and cut representation in PairedCuts (9)–(10). On fixed samples impose all eligibility conditions and all original pair equalities on integrated amounts. On other samples allow any low cut with the original order and end bounds, imposing only the single inequality
$$
   \text{total nonfixed near amount}\ \le\
                              \text{total far amount}.             \tag{1}
$$
Call the minimum with these requirements $\widehat P(f)$ in the same units as $\mathscr P(f)$. Exact paired cuts satisfy (1), since every nonfixed near sample used in them has a far partner, with the same amount, and the partners are distinct. All these minima are attained by the finite subdivision in CorrectionProfiles §2.

**Lemma 1.** At every such tuple, for a fixed $B$ independent of $f$, there is a minimizing test for $\widehat P(f)$ with total nonfixed amount at most $B/k$. Also
$$
 \begin{gathered}
       D(f)-C/N\le\widehat P(f)/c_k\le\mathscr P(f)/c_k,\\
  \widehat R(f)=k(\widehat P(f)/c_k-D(f)),\qquad
     |\widehat R(f)|\le C,\qquad
     |\widehat R(f)-\widehat R(f')|\le C\|f-f'\|_\infty .         \tag{2}
 \end{gathered}
$$

**Proof.** Take the exceptional heights of [CorrectionProfiles §2](CorrectionProfiles.md), of total measure $O(1/k)$. Outside them every cut choice has cost at least $g_I(f)$ in units divided by $c_k$. This uses only the order and end bounds in [ChargedRows Lemma 2](ChargedRows.md). In particular the lower bound with error $O(1/N)$ holds after discarding just the convention changes of that lemma.

At every nonexceptional height there is an ordinary minimizing wall choice using **only fixed self-pairs**. In fact the time window of length $J>1$ contains a mark since the nonempty list repeats every unit. For a cut between two marks use the first common wall after the earlier one. For the first or last interval use the common wall next to the adjacent mark on the required side. Repeat walls as needed. They are within $2k$ steps of a mark, are eligible, and have the same charge vector as the ordinary assignment by [WallCuts §1](WallCuts.md) and the buffers of [ReserveCuts §2](ReserveCuts.md). The self-conjugacy makes them fixed. This fact about the **location** of the filling cuts is essential to (1).

Start from a pooled minimizer. Regard a full choice at one height as an integer column, including the following rows.

* For each nonself fixed pair use the difference of the numbers of occurrences at its two ends.
* Use one further entry equal to the number of nonfixed near cuts minus the number of far cuts.

The number of rows and the norms of these columns are bounded, independently of the number of possible choices. Add one dummy column with final entry one and other entries zero, with amount the slack of (1). All columns now balance. Keep the exceptional choices. Their imbalance vector has norm $O(1/k)$. Apply [CorrectionProfiles (5)](CorrectionProfiles.md) to the other choices, grouped by column, and the dummy. Keep subamounts with the same total imbalance as before and sum $O(1/k)$. In fact one can subtract positive dependences until the remaining column cone has no positive dependence, then use Cramer's rule on its independent solutions. Scale down each group proportionally. After dropping the dummy, the fixed equalities and (1) hold on the retained parts. Refill all unused height with the fixed wall choices above. The cost cannot increase and the amount outside the fixed samples is $O(1/k)$ as claimed.

For the Lipschitz assertion take all partial tests with the pooled conditions, full exceptional heights and total retained height measure at most $B'/k$ for a sufficiently large fixed $B'$. As in CorrectionProfiles (4), write $z_b$ for $k$ times the integrated charge on row $b$ and $r_I$ for $k$ times the retained amount of height in event $I$. The projections form a single compact polytope with bounded nonnegative entries, independent of the fees. By filling in and by the cancellation just proved one has the **exact** formula
$$
                 \widehat R(f)=\min_{z,r}
                       \left(z\cdot f-\sum_I r_I g_I(f)\right).
$$
The ordinary minima have bounded Lipschitz constants. This proves (2). $\square$

## 2. Consequences for actual pressures

Take $1\le U=o(k)$ satisfying the two arithmetic conditions in [PacketCuts (1)–(2)](PacketCuts.md), with $U$ in place of its $L$. Take the near intervals constructed there with radii large enough for §1 above. Write $R(f)=k(\mathscr P(f)/c_k-D(f))$.

**Theorem 2.** There is a single list of boundedly many nonnegative combinations of the fees with minimum $P(f)$ such that, simultaneously for all bounded fees,
$$
        \mathscr P(f)-C U/N\le P(f)\le
                         \widehat P(f)\le\mathscr P(f).           \tag{3}
$$
In particular
$$
        |R(f)-R(f')|\le C\bigl(\|f-f'\|_\infty+U/k\bigr).        \tag{4}
$$
For the small-loss graph and $W\le U=o(k)$ of [PacketComparison §1](PacketComparison.md), the interpolation (4) there holds for **every** common law, and the cover (3) there holds on both traces under just the two arithmetic conditions. No lower bound on the excess over the ordinary pressure is required.

**Proof.** Use a minimizer from Lemma 1. It is an ordered choice at heights with all the original end bounds. It keeps the fixed pairs exactly, and (1) gives the second inequality in PacketCuts (8) directly. The small-mass upper bound in that formula now follows from Lemma 1. The temporary moves of PacketCuts §3 involve only the nonfixed cuts and preserve their near or far status. That proof does not use the partners of these cuts. In particular its rule $a\le i+d\le b$ concerns all fixed samples, independently of their eligibility. Hence the bounded finite program of PacketCuts §4 is feasible with the same specified charge vector and cost. Omit the optional wall test. Restoring pairs by PacketCuts §5 gives the first inequality of (3), since the prescribed sums are the same. Apply (2) to obtain (4).

For the three tuples use the grouping and proof by contradiction of PacketComparison §2. Omit its §3 entirely. Use the same translated near intervals and fixed samples as in §4 there. Take the initial radii with room for $5k$ steps at each mark, at all three tuples. Indeed a mark is at a bounded translate of a conjugate site up to bounded steps in the relevant slots, and the offsets within a class of sites or conjugates change by only $O(W)$ steps. Lemma 1 thus applies separately at all three tuples. Its constants depend only on the bounds on the numbers of slots, marked times and fixed pairs and the exceptional measure constant. Use their common bound for the finite programs. The relabeling, integer exclusions and order comparisons in PacketComparison §4 use no information about the fees. The programs have exactly the same matrices and the right-side interpolation of §5 there. The three inequalities needed for the pressure comparison now follow from (3), using pair restoration only at tuple 2. This proves the interpolation, hence the graph cover by the same strictly feasible competitors. $\square$

## 3. A law projection without a lower bound on the correction

Use the graph regime of Theorem 2 and its arithmetic family. Take
$$
              W\le U\le k/W .
$$
Keep $L$ for normalized loss as in PacketComparison. Outside intervals of losses of total length $o(1/\log k)$ there is a law $v$ at the **same centers** as each selected law $u$ with
$$
 \begin{aligned}
     |v-u|&\le C U/k,\qquad &|B_k(C,v)-L|&\le C/k,\\
     |\mathscr P(f(v))-d|+|D(f(v))-D(f(u))|&\le C U/N,
          &|R(f(v))-R(f(u))|&\le C U/k .
 \end{aligned}                                                     \tag{5}
$$
All the ordinary minima at $v$ for events longer than $A_*/k$ belong jointly to a fixed finite list, for a sufficiently large constant $A_*$. This extends the conclusion about the long events in [CorrectionProfiles Theorem 2](CorrectionProfiles.md) to the whole arithmetic family. When the correction is large that earlier projection can be more accurate.

Indeed use the comparison of CorrectionProfiles (9) with $K=\exp(C_1\sqrt{\log k})$ and all laws at the tuple. Also $d\le\mathscr P(f(u))+O(1/N)$ by StepRecovery. Choose $v$ by the same weight decomposition and threshold gap as in CorrectionProfiles (10), with a sufficiently large fixed ratio $H_0$. The ordinary pressure gain is at least $c_1'\theta |v-u|$ with $\theta\ge H_0/k$ and $c_1'>0$ independent of this ratio. The construction is independent of the paired comparison. In particular the ordinary minima on events longer than $A_*/k$ have the asserted finite choices. Use (4) and increase $H_0$ to absorb $C|v-u|/k$. Thus
$$
 \begin{split}
      c_2'\theta|v-u|-C U/N
        &\le\mathscr P(f(v))-\mathscr P(f(u))\\
        &\le (K/k)(\rho|v-u|+1/k)+C/N.
 \end{split}
$$
Here $K\rho=o(1)$ and $K=o(U)$. This gives the first estimate and the correction estimate in (5). The comparison at $w=u$ in CorrectionProfiles (9) also gives $\mathscr P(f(u))\le d+K/k^2$. These bounds give both pressure estimates by the definition of $R$. Finally $\rho U/k\le1/k$ and the price is $O(\rho)$-Lipschitz at the fixed centers, proving (5).

The real tests in Lemma 1 apply without an arithmetic condition, but a relaxed optimum need not itself be a test on the square. The restoration error in (3) still uses the short and long interval lengths in PacketCuts. The actual optimum's selection among the laws of constant long-event costs also remains relevant to the score.

### Replay

~~~sh
python3 -B scripts/peak_paths/pooled_pairs.py
~~~

The rational regression cancels 524 nonnegative dependences on 120 synthetic balance systems, checking the exceptional right side, the dummy variable (positive in 23 final tests), domination and signed refill costs. It includes cases where the dummy and a real choice have the same column. A separate integer test places 11,000 wall cuts for 15,000 ordered marks. See also the restoration and interpolation replays in PacketCuts and PacketComparison.
