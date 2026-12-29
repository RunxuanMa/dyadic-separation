# Moving all pairs in shrinking arcs

The number of pairs that have to be kept in a pressure comparison can grow almost linearly in $k$. Their order, including their exact ties, can nevertheless be compared by bounded lists of integer differences. We give the lists and use them to isolate a simultaneous return and gap obstruction. Neither a growing return alone nor an intermediate gap alone is the obstruction in this argument.

## 1. Result

Use the fixed seed, graph, pressure notation, laws, three tuples and initial groups of [MovingPairs §1](MovingPairs.md). In particular $W=\sqrt{k/\log k}$, $\rho=W/k$, $N=2Mk$, $T=Z-1$, $\alpha=2-\sqrt3$, and $\mathscr P_j$ uses a common law on the three tuples. Take a scale $W\le U=o(k)$ and put
$$
                 R=N/U,\qquad {\cal C}=\{C_i,TC_i:0\le i<h\}
$$
in the sample circle, removing the common half period. The scale is common on a grid. Write $x\prec y$ for $x/y\to0$ and $|x|_N$ for distance to $N\mathbb Z$. All comparisons below are on sequences with $k\to\infty$.

Consider the following obstruction on a subsequence, with $a,b,c,d$ from $\mathcal C$ and $j,l$ integers:
$$
 \begin{split}
           1\prec |j|\prec U,\qquad & |a-b+jZ|_N=O(R),\\
            |l|=O(1),\qquad v=|c-d+lZ|_N,\qquad
                &R\prec v,\qquad |j|v=O(N).
 \end{split}                                                        \tag{1}
$$
In particular $v=o(N)$. No distinctness of the four names is required.

**Theorem 1.** Restrict tuple 2 to any family on which (1) does not occur on any subsequence. There is a refinement of the initial groups, of size polynomial in $1+\log k$ per group, such that
$$
                \mathscr P_2\le(1-\alpha)\mathscr P_1+
                                   \alpha\mathscr P_3+O(U/N) .     \tag{2}
$$
Here 1 and 2 are in the same refined group and 3 is the integer extrapolation of [PellComparison (4)](PellComparison.md). This holds for all the common laws, without a support bound on the dual optima. On this part of **both** traces in PellComparison (1), it gives a cover by $\exp(O(\sqrt{\log k}))$ loss strips of length $O(\rho)$ and as many pressure strips of length $O(U/N)$, taking the union. Constants may depend on the family.

For example the result applies if all distances for bounded translates in the second line are either $O(N/U)$ or bounded below by a fixed multiple of $N$, in the subsequential sense. This allows intermediate distances between $k$ and $N/U$ and unbounded returns to within $O(k)$. It also applies regardless of these distances if there is no return in the first line. The precision $W/N$ is available with $U=W$. As in [PacketComparison](PacketComparison.md) this is a horizontal estimate on the graph. It does not estimate the change of score inside a pressure strip.

We prove a dense order assertion independent of (1), then use (1) only when refilling gaps. We use the increasing refinement convention of [MovingPairs §2](MovingPairs.md). If no fixed refinement level and error constant suffice, take failures of (2) with error divided by $U/N$ tending to infinity and levels tending to infinity. All subsequent extractions are along this sequence. Every auxiliary list below is used with fixed size parameters after extraction. In forming the refinements one includes all fixed integer bounds and rational choices up to the level, including the choices at preceding steps.

## 2. The dense order assertion

Use integer labels $X$ moving by $T p_X+q_X$ with $p_X,q_X=O(W)$ relative to a reference in the group, as in MovingPairs (4). Use the centered motions of the angular terms, of size $o(N)$. The reference is chosen after the first comparison refinement, before the difference lists below. The first refinement includes boxes on the normalized circle, comparisons of translates by bounded multiples of $Z$, and the ordinary event and available width comparisons of [PacketComparison §2](PacketComparison.md). Use sign, exact bounded value and ratio bins tending to one as in MovingPairs. One may use the small bin up to $k$ for the real event and width comparisons. Include all integer comparisons of the initial labels as well. The $p$ shifts relative to the reference are zero for $C_i$ and are the physical shifts of $C_i$ for $TC_i$. A bounded translate has the same motion as its origin.

For any fixed list of translates of $\mathcal C$, if two differ by $O(R)$ at one tuple, they differ by $O(R)$ at the others and the reference, and their $p$ shifts agree exactly within each tuple. Indeed difference changes are $o(R)$ by the bins and the extrapolation with error $O(W)$, also if the reference varies with the refinement level. A nonzero difference $u$ of the $p$ shifts would give $|Tu|_N\ge cN/W$ by bad approximability and $T/N=z+O(N^{-2})$. Here $W=o(R)$ and $W\le U$. Apply the bins first to the reference and tuples 1 and 2, using the extrapolation for 3. Differences much larger than $R$ preserve sign and relative size, using compatible lifts. The same argument applies to time comparisons after subtracting $O_i=(i+1/2)Z$ from the two origins and adding fixed periods $E'=hZ-p_0N$.

Take arcs of radius $O(R)$ around bounded translates $A,B$ of base labels. With bars denoting reference values, list the pairs
$$
             |X-\bar A|_N\le C R,\qquad |TX-\bar B|_N\le C R.
$$
Take a sufficiently large fixed enlargement here to cover all radii used. The moving labels are
$$
             I=X+T p_A+p_B,\qquad TI=TX+p_A+T p_B.             \tag{3}
$$
They are exact by $T^2=1\bmod N$ and the residual changes relative to the moving origins are $O(W)$. Subtracting the shifts gives the converse for any pair in the required arcs. By [SparsePairs Lemma 2](SparsePairs.md) the list can have size $O((k/U)^2)$. **We do not sort this list separately for each tuple as a refinement.**

**Lemma 2.** For these lists, one can transfer all orders in the integer time lifts, including bounded differences exactly, and all physical and finite exclusions, using only boundedly many small differences at each fixed level. One can also compare with the initial labels and with arc boundaries at prescribed fixed integer offsets from the moving origins. For the latter allow bounded lists of offsets depending on the grid, common to the tuples, of size $O(R)$. The assertion concerns comparisons within the arcs, using any bounded lift and slot lists. It applies to the full lists at once.

**Proof.** In comparing times of samples $I,I'$ in slots $i,i'$, absorb changes of period into the slot indices using $E'=hZ\bmod N$. If the time origins are farther apart than order $R$, there is no order issue. Otherwise the angular motions of the two sources agree, so the time difference changes from its reference value $d_0$ by $p_{B'}-p_B$. Only $|d_0|\le C_1 W$ needs a test to decide the order or a bounded difference. At the reference the conjugate difference is
$$
                  (i'-i+d_0)Z-d_0\bmod N .
$$
It must be within $O(R)$ of $\bar B'-\bar B$. On any range $|d_0|\le C_1 W$ the residues at distinct $d_0$ have spacing at least $c_1N/W$, by the same bad approximation estimate. Thus **boundedly many possible differences** suffice even if many pairs have each difference. Record sign and exact bounded values of $d_0+p_{B'}-p_B$ and the ratio bins for other values. Any needed sign or bounded equality transfers to tuple 3 by the physical rule in PacketComparison §2. This includes equality of the two members of a pair when tested as samples in the same coordinates. For an endpoint, fee neighbor, exemption or prescribed boundary near the arc, the comparison is with a single moving label with the same angular shift. In an interval of length $C_1 W$ about its reference value there are only boundedly many $X$ with $TX$ in the required target arc, by the same argument. Record the corresponding residuals. Half-integer boundaries are tested at the two adjacent integers.

For a physical exclusion the test is $I+1=0\bmod M$. The displacement in this residue is $p_A+p_B$, since $T=1\bmod M$. A candidate reference residue $u=X+1\bmod M$ with $|u|=O(W)$ satisfies
$$
                   uZ=X+TX+Z\bmod N ,
$$
as $MZ=0\bmod N$. The right hand side lies in an arc of length $O(R)$, so again only boundedly many $u$ occur. Here one uses $|dZ|_N\ge cN/W$ for $0<|d|\le C_2 W$, by subtracting $|d|$ from the bound for $T$. The same exact tests apply to $u+p_A+p_B$ and to the conjugate exclusions. This proves the lemma. $\square$

There is a useful extra conclusion. For differences of times within $C_3 U$ steps the number of distinct values is bounded, and the three lists can be identified with corresponding divergent differences asymptotically equal. Indeed the proof with $C_3 U+O(W)$ in place of $C_1 W$ uses spacing $\ge c_3N/U$. The tests cost at most a polynomial in $1+\log k$ for every fixed set of parameters. All larger differences have the same asymptotic comparison directly. At every identified time the lift relation (6) of MovingPairs holds with error $O(W)$, uniformly in the number of labels, by (3).

## 3. The arcs and masses

If $\mathscr P_2-D_2\le C_4 U/N$ with bounded $C_4$, (2) follows from MovingPairs (1). Thus along the failure sequence this difference divided by $U/N$ tends to infinity. Use [SparsePairs (3)](SparsePairs.md) with $m=\lfloor k/U\rfloor$. It gives $E_m>1/m$. At tuples 1 and 3 the conclusions of [PacketComparison §3](PacketComparison.md) apply with the following changes. Every assignment on an event of length $\ge A'/k$ with some available width of supremum at least $C_5/U$ has excess $>1/m$. Indeed its bounds and the expressions for the maximum width transfer to tuple 2 above $A/k$ and $m/k$ by the real comparisons, taking $A',C_5$ large. This uses only the event and interval bounds there, and the costs of the retained assignments coincide. The integrated excess off the discarded heights is $O(1/k)$ by the wall bound as in SparsePairs Lemma 2. Hence **every** minimizing test at 1 and 3 has amount $O(m/k)=O(1/U)$ outside pairs whose two times are within $C_6 R$ steps of marks. The constants can be taken fixed since $E'\asymp N$. This use of a growing $m$ does not require any uniform cancellation in a growing system of balances.

Use the arc and whole block construction of [PacketCuts §2](PacketCuts.md), with the scale $R$ replacing $k$ in its equivalence relation and radii. For clarity, extract the distances divided by $R$ for all fixed translates, allowing infinite limits. Take one representative $r$ per class modulo bounded translations by $Z$ and $O(R)$ error. The translation between class members is unique by irrationality. Take $P_0$ as there, and begin with
$$
             |I-r-lZ|_N\le D_0,\qquad |l|\le P_0,\qquad
                D_0=\lfloor C_7 R\rfloor+O(U),                  \tag{4}
$$
with $C_7$ sufficiently large to include the pairs just found and all the fixed neighborhoods of the marks and endpoints. Complete by whole blocks at a time. The near intervals have length $O(R)$ and the intervening far intervals have lengths divided by $R$ tending to infinity. As in PacketCuts, a candidate time interval is either included or excluded in full. If a slot changes there, that slot at the change is a bounded translate of a site up to bounded error. The translation range in (4) includes all its neighbors with room to spare. Else the slots are constant. Take a common seam at distance of order $N$ from the relevant time origins, avoiding all fixed translates in the limit. Split the far interval there. These choices and all classes agree on the three tuples by §2, and the specified fee and site neighbors are entirely fixed in the sense below.

A sample is fixed when both it and its conjugate are near. Include ineligible samples in the geometry. We can choose the integer in (4) so **every fixed sample** stays at least $c_7 U$ steps from the radial boundaries of its translated arcs, simultaneously on the three tuples. Indeed include the extra translations for the completion and the allowed endpoint neighborhoods before the choice. At tuple 2 each radial boundary strip of width $3U$ around the trial radius $\lfloor C_7 R\rfloor$ has only boundedly many hits to each target arc even of twice the radius. This is the spacing estimate of §2 on a segment of length $O(U)$. Choose among sufficiently many equally spaced trial offsets in $[0,U]$, rounded to integers. One has a margin $2c_7U$ for a fixed $c_7>0$, using the bound on the total number of forbidden radii. Include these boundary comparisons in Lemma 2. The margin transfers, halved if necessary, by its extra conclusion, and any new candidate at 1 or 3 could be pulled back by (3). Here $U=o(R)$, so changing the radius by this amount preserves the inclusions secured with the large constant.

Consequently the fixed pairs, order and low and eligible labels agree, and each minimizing test at 1 and 3 has amount at most $B/U$ off the fixed set for fixed $B$. This construction and Lemma 2 have used **no exclusion of (1)**.

## 4. Where a simultaneous obstruction would enter

In each near interval group the fixed times at bounded distances into consecutive packets. These packets have uniformly bounded length, although their number may grow. Indeed the set of differences of size at most $2U$ has bounded cardinality. After extraction each of this bounded list is bounded or diverges in absolute value. Chain together gaps in the bounded list of bounded sizes. A chain of unbounded diameter would give arbitrarily many different differences from its first point within $2U$ as $U\to\infty$, a contradiction. In particular comparisons within packets are exact. The remaining gaps in the near intervals have lengths tending uniformly to infinity, including at their outer ends by the radial choice. We call them short gaps, and the far intervals long gaps.

Let $g$ be a shortest nonempty short gap length and $v_0$ a shortest long gap length at tuple 2, in steps. If there are no short gaps no condition is needed. Otherwise, in the absence of (1),
$$
                             g v_0/N\ \longrightarrow\ \infty .    \tag{5}
$$
Indeed if this ratio stays bounded, $g=o(U)$ since $R\prec v_0$. The gap cannot be at a radial boundary. Two fixed samples at time difference $g+1$ thus have conjugates in the arcs (4) with the enlarged translation range. Their difference is $(i'-i+g+1)Z-(g+1)$, so they give the first line of (1) with $|j|=g+O(1)$. Also $v_0=o(N)$, so it does not touch the seam. The two time origins bounding that gap differ by $c-d+lZ\bmod N$ for a bounded $l$. Their distance equals $v_0+O(R)$, proving the second line. Conversely the proof below requires only (5) for the chosen arcs, even if (1) holds elsewhere.

## 5. Interpolation without a bound on the matrix size

Take minimizing tests at 1 and 3. In each packet apply [PacketCuts Lemma 2 and §3](PacketCuts.md) to move the nonfixed amounts off the packet to the first free time on the indicated side. Its interval rule for $i+d$ applies verbatim. Indeed in a bounded run the conjugate positions have the form $Y+(i+d)Z-d$. Along bounded translates of $Y$ only one class can be involved, and membership in (4) with block completion is unchanged by the bounded radial perturbation $-d$. A changing block edge is inside the original translation range by the margin for sites. The radial margin now tends to infinity with $U$. Hence the integral description there has outer time errors $O(1)$ in steps at each height, with no summation over packets. This preserves the prefixes at specified fees and gives order and range errors $O(1/N)$ everywhere. It also preserves all fixed amounts and the total amount in the far set. In particular the new short totals together are at most the long totals together, since each nonfixed near amount originally had an equal far partner.

Use weights $1-\alpha,\alpha$ to transfer the fixed amounts to the exact identified pairs at 2. Transfer the other amounts by the same weights just as totals per slot per gap. The low slots are constant on each such gap. At every midpoint inside or bounding a packet, and every bounding midpoint of a gap, use
$$
       U_i(t)=t-A_i-\sum_{n/E'<t}\nu_{i,n}
              \quad(A_i\le t\le B_{i+1}),\qquad
                  t=(n_0+1/2)/E'
$$
with extensions $0,w$ as in [MovingPairs (10)](MovingPairs.md). All prefixes of amounts here are **exact** weighted sums. Each evaluation time and each site coordinate interpolates with error $O(W/N)$ by §2. Hence each order and range test has error $O(W/N)$, the slot totals have error $O(W/N)$, and the objective at the specified steps has error $O(W/N)$. There are only boundedly many specified steps. We have not invoked a bound on inverses of minors for a growing linear program.

Restore actual pairs by the construction of PacketCuts §5 with the following lengths. Reserve ordered target subintervals in the middle third of each long gap, one per low slot, each of length at least $c_8 v_0$. The total amount on all the gaps is at most $B/U$ and $R\prec v_0$, so the distance to either end supplies the entire possible deduction. Split the low slots of a short gap into groups by a difference at the left bounding midpoint exceeding $3B/U+C_8W/N$, with $C_8$ sufficiently large. Inside a group the values differ by $O(1/U)$. If the first value is at most $w/2$, use the right end, and otherwise use the left end. At each such end provide ordered subintervals of length
$$
                          \lceil C_9 N/v_0\rceil
$$
one per slot, with $C_9$ sufficiently large and fixed. These lengths fit by (5), and are $O(U)$. The rotation net in PacketCuts §5 gives an eligible hit from every such source subinterval to every reserved long target. In detail the net uses a denominator comparable to a sufficiently large multiple of $N/v_0$, with a fixed number of disjoint repetitions for the excluded starts. The step change error is $O(U/N^2)$ and $U=o(k)$. Each target also admits self-pairs since $k\prec v_0$. The total inequality permits arbitrary distribution to the long amounts and self-pair filling there, without a bound on uses of a sample. Thus all the prescribed totals are restored.

Consecutive slots with ordered deductions have their minimum difference at the endpoints. Across a split the left difference absorbs all deductions. A short gap has normalized length $O(1/U)$, so on a group using the right end the upper bound follows from the group choice. The lower bound follows from the left endpoint until the deductions and from the right endpoint with $O(U/N)$ error during them. The reverse checks apply to the other end. These are maximum errors, independent of the number of gaps. Apply the signed correction and bounded primal argument at the end of [MovingPairs §5](MovingPairs.md). One correction of size $O(W/N)$ per slot fixes the totals, and order error $O(U/N)$ costs $O(U/N)$ by the bounded **sum** of the diagonal slacks. This proves (2), a contradiction.

Finally the cover follows from [PacketComparison §5](PacketComparison.md), using (2) in place of (4) there. At each refined group use a tuple within $\rho$ of the infimum loss. Above an initial interval of length $O(\rho)$, the tests at 1 and 3 can be strictly recovered with better score by [StepRecovery](StepRecovery.md) and PellComparison §4. Their pressures are bounded by the group's remaining infimum pressure and the pressure under consideration, respectively, up to $O(1/N)$. The actual upper estimate at 2 and (2) give the stated pressure length. Both the closed optimum and the strict right trace are covered. $\square$

### Replay

~~~sh
python3 -B scripts/peak_paths/dense_pairs.py
~~~

On eight Pell grids direct integer scans give 161,792 hits, with 393 wall hits and 365 comparisons in the radial margins. Among 2,249,434 close comparisons there are 89,370 ties and 152,253 changes of the weak order relative to the reference. These latter tests include labels that must be separated by the refinement. The script independently computes the difference and wall candidate sets, checks the transported lists against the scans and tests 8,100 joins at lengths chosen from the target sizes. These are synthetic arc and rotation tests. They do not presume that (1) is absent at global optimizers.
