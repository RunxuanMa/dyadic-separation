# Three-tuple comparison for the full paired pressure

We remove the remaining simultaneous return and gap condition in [DensePairs](DensePairs.md). There is no restriction on the number of positive pairs in either minimizing test. For the graph of the square the result also controls the paired pressure at **all** laws on a given tuple, without a lower bound on the paired correction or on any event length.

## 1. Result

Use the seed, fixed bounds, two loss traces, laws, initial groups and three tuples of [MovingPairs §1](MovingPairs.md). In particular
$$
       W=\sqrt{k/\log k},\quad R=N/W,\quad \rho=W/k,\quad
       \alpha=2-\sqrt3,\qquad \eta/\log k\le L\le c/\log k .
$$
Use $\mathscr P_j$ for the **unboxed** paired optimum at tuple $j$ with a common law. Pressure is in the units $d$ of [StepRecovery](StepRecovery.md). The third tuple uses [PellComparison (4)](PellComparison.md).

**Theorem 1.** There is a refinement by at most $(1+\log k)^{C_0}$ classes per initial group such that for tuples 1 and 2 in the same refined class,
$$
             \boxed{\displaystyle
             \mathscr P_2\le(1-\alpha)\mathscr P_1+
                                    \alpha\mathscr P_3+C_1 W/N .}   \tag{1}
$$
This applies simultaneously to all common laws. The graph in the stated loss band is covered by the union of the following two families, with at most $\exp(C_2\sqrt{\log k})$ strips in each:
$$
     \begin{array}{ll}
      \text{intervals in loss of length }C_2\rho,
                              &\text{pressure unrestricted},\\
      \text{intervals in pressure of length }C_2 W/N,
                              &\text{loss unrestricted}.
     \end{array}                                                    \tag{2}
$$
In particular, outside loss intervals of total length $k^{-1/2+o(1)}$ the **total** pressure length is $k^{-3/2+o(1)}$ or less. The corresponding spacing length is at most $k^{-17/2+o(1)}$.

We will use the following consequence. For any fixed $C_3$ there is a fixed $C_4$ such that, off intervals of loss of total length $o(1/\log k)$, at every point of either trace and for every recoverable table and law $(C',w)$ of StepRecovery (2),
$$
       B_k(C',w)\le L+C_3\rho
          \quad\Longrightarrow\quad
       \mathscr P_\infty(C',w)\le d+\exp(C_4\sqrt{\log k})/N .     \tag{3}
$$
For sufficiently large $C_3$ this includes **every** law at the actual tuple. Its maximum paired pressure therefore differs from $d$ by at most $\exp(O(\sqrt{\log k}))/N$ at those points. The constants in these assertions can depend on the fixed extraction data and the seed.

## 2. Common lists at the three tuples

We keep the proof by increasing refinements of [MovingPairs §2](MovingPairs.md) and [DensePairs §1](DensePairs.md). If (1) fails, use a sequence of failures with both the level and the violation divided by $W/N$ tending to infinity. We may pass to subsequences and use constructions of any fixed finite depth, with any fixed size bounds. We describe in detail how to make the finite lists **before** the two tuples are compared. We use the coordinates in steps, modulo $N$, dividing them by $N$ for [ReturnClosure](ReturnClosure.md), with $\zeta=Z/N$, $U=W$. Thus class equivalence means a bounded translate by $Z$ up to $O(R)$.

An integer label $A$ moves by $T p_A+q_A$, with $|p_A|+|q_A|=O(W)$, normalized angular changes tending to zero for both shifts, and with the Pell rule of MovingPairs (4)–(5) from tuple 1 to tuple 3. Start with $\mathcal C=(C_i,TC_i)$ and allow bounded translates by $Z$. Whenever new labels are added, use the integer comparisons of MovingPairs §2, including the same tests for any integer offsets used to form the labels. Record sizes in steps with ratio bins tending to one, exact bounded values, signs, circular boxes and lifts. Every fixed list may be subjected to this refinement. A difference that is $O(R)$ has change $o(R)$ in its chosen lift, and one much larger than $R$ preserves sign and relative size. These assertions include differences at 3 by the extrapolation rule. Equalities in the limit modulo fixed translations are thus common to the three lists.

Here are two further operations on finite lists.

**Returns.** Record all possible $j$ of size $O(W)$ with
$$
                          |B-A-jZ|_N=O(R).                        \tag{4}
$$
In forming a refinement take fixed bounds for both occurrences of $O$ and an enlargement as in DensePairs. At a reference of the current class there are boundedly many possible ranks, by bad approximation. For each use the rank $j+p_B-p_A$ at a moved tuple, the shifts here measured from the reference. Indeed the residual changes by $q_B-q_A-(p_B-p_A)=O(W)$ since $Z=T+1$. Subtraction of the shifts covers any candidate at any of the three tuples. Rank changes satisfy the physical Pell rule, so the signs, exact bounded values and ratio comparisons transfer as well. This argument uses the reference after including the angular boxes of all current labels. For differences of $o(W)$ steps satisfying (4) the rank is unique by bad approximation. If this happens at one tuple, it happens at all three, with the transported rank. In particular the condition $1\prec |j|\prec W$ is common.

**Intermediate ranks.** Let $C,D$ be two current labels with $R\prec v=|C-D|_N\prec N$ in steps. For fixed bounds we can include all ranks and labels
$$
      |d|\le C_5 N/v,\qquad |A+dZ-C|_N\le C_5 v,\qquad P=A+dZ
                                                                    \tag{5}
$$
in common bounded lists. This is the small-side construction of MovingPairs §3, here given for the step $Z$ itself. Take the same dyadic scale $b_0$ comparable to $N/v$ using bins at 1 and 2 and the same choice at 3. Thus $1\prec b_0\prec W$. At each of 1 and 2 take a rank $d_i=O(b_0)$ with residual $O(N/b_0)$ by a denominator net for $z$, using $Z/N=z+O(1/N)$. The error in a segment of $O(b_0)$ starts is $O(b_0/N)=o(1/b_0)$. A fixed tie rule may be used.

For $\Delta=d_2-d_1$ we have $|T\Delta|_N=o(N)$ by the two residuals and the motions of $A,C$. Define $d_3=d_1+\Delta'$ by the physical Pell map with nearest winding. Its size is $O(b_0)$. The residual at 3 is $O(N/b_0)$ as well. Indeed the angular motion of $A+dZ-C$ is extrapolated by the factor $2+\sqrt3$ with $O(W)$ step error, since the new label uses the shifts $p_A+\Delta,q_A+\Delta$ from 1 to 2. This uses additivity for the finitely many windings, whose centered normalized changes all tend to zero. Here $W=o(N/b_0)$. At all tuples add the **same** list of integer offsets $u$ with
$$
                   |u|\le C_6 b_0,\qquad |uZ|_N\le C_6 N/b_0 .
$$
With large enough fixed $C_6$ this covers (5) at all three. Its size is bounded by bad approximation. These labels have the same motion rule and their rank differences admit the sign and ratio tests. In particular there is no need to select a nearest hit by the same tie rule at tuple 3.

These operations cost only a polynomial in $1+\log k$ for any fixed depth and fixed bounds, since the dyadic choice is shared within the class and the lists at each operation have bounded sizes. For precision in implementing the refinement, one can include all bounded index and lift choices up to a level, and all size and enlargement bounds up to that level, keeping distinct constructions separate. For the second operation one need only process $1\le b_0\le W$, allowing a constant enlargement of the residual and size bounds. Normalized angular boxes for any new physical rank are included before further use as in MovingPairs §3. The reference in the first operation may likewise be chosen on each refined class. For a fixed depth the shifts between 1 and 2 are still $O(W)$ at every stage. The formulas at 3 use exactly these changes and their nearest windings, independently of the successive choices of reference.

**Lemma 2.** After extraction there is a finite common list containing the initial labels which is closed in the sense of ReturnClosure Theorem 1 simultaneously at 1, 2 and 3.

**Proof.** Whenever a new class is possible, even on a further subsequence at any of the three tuples, apply (4) and (5) to its four named predecessors, with any required fixed translates. Indeed (3)–(4) of ReturnClosure give $|d|=O(N/v)$, and changing the proposed position by $O(R)$ is harmless. Take the exact label $A+dZ$ provided by (5). It is enough to include this one label from the common list, choosing its name by extraction. The rule for this insertion holds at all three tuples. The return (4) transfers, and the rank comparisons of $d$ with zero and $j$ preserve the bounded errors at both ends. For the angular inclusion, errors $O(R)$ at either end are preserved. Larger signed distances transfer by the order tests. The width and rank product remains bounded in units of $N$. Equivalence modulo bounded translates is common as well, by the same comparisons for every fixed translate. One can make these comparisons on a diagonal subsequence if further choices are necessary.

If this continues indefinitely, the labels at tuple 2 give the forbidden infinite iteration of ReturnClosure, including its persistence of inequivalence. We may thus use the finite closed list. The proof uses arbitrary fixed finite depths on the failure sequence, and does not require a uniform effective bound on the depth in advance. $\square$

## 3. Choosing the centers of the arcs

The choice of representatives matters. We arrange exact relations for the short returns and a common translation range for arcs which approach the same place in normalized time.

On the finite list group two labels if they satisfy (4) for $j=o(W)$, including the bounded ranks. This is an equivalence relation. The ranks add exactly by uniqueness. In each group take a root $A$, and replace every $B$ there by
$$
                               r_B=A+jZ .                         \tag{6}
$$
This changes it by $O(R)$. The transported rank in (4) shows that these representatives are common moving labels as in §2. In particular $r_B$ has the angular shift of $B$. Keep one representative modulo bounded translates. Now if two of the representatives differ by $jZ+O(R)$ for $j=o(W)$, they differ by **exactly** $jZ$ modulo $N$. This remains true under bounded translations of the representatives. The closure assertion is unaffected by changing to (6), since the endpoint errors in the two lines of ReturnClosure (4) are $O(1)$ in rank and $O(R)$ in sample position.

Further translate each representative by a bounded multiple of $Z$ so that whenever two have normalized limits differing by an integer multiple of $z$ modulo one, the limits are equal. There is a unique aligning integer by irrationality. This is possible simultaneously by the common limits and the fixed number of representatives. From now on call the resulting representatives $r$. In particular
$$
     |r-r'+lZ|_N=o(N),\quad |l|=O(1)
                      \quad\Longrightarrow\quad l=0              \tag{7}
$$
eventually. Distinct representatives still have $|r-r'+lZ|_N/R\to\infty$ for every bounded translate, by (2) of ReturnClosure and extraction.

Use the arcs and whole time blocks of [DensePairs (4)](DensePairs.md), here
$$
       |I-r-lZ|_N\le D_0,\qquad |l|\le P_0,\quad
       D_0=\lfloor C_7R\rfloor+O(W).
$$
First take $P_0$ large, then $C_7$, and use the common radial choice of DensePairs §3. These choices include the bounded translates needed for all the original marks and endpoints. We use its full order lemma, which requires only finitely many moving origins of the type in §2 and their translates. In particular the radial margin for every fixed sample inside its arc is $c_7 W$ or greater. As there, the arcs containing the samples of the completed blocks can use a boundedly enlarged translation list, with the **same** radius. Fixed means that the sample and its conjugate belong to near blocks, regardless of eligibility.

We spell out an additional property of the completion. Write $H=Z/2$ and use the common time period of $E'$ steps with seam as in DensePairs. The candidate time centers are
$$
                             r-H+lZ                              \tag{8}
$$
in the sample circle, for bounded $l$, using $O_i=H+iZ$ and absorbing bounded changes of period. If a time interval of radius $D_0$ at (8) is included in the near set, it is included with $r$ replaced by any $r'$ having the same normalized limit. Indeed use a fixed bound on slot indices and lengths in the lifts in use. For $|l|$ at least this bound below $P_0$, every block at that time meets the original arcs. For the remaining candidate indices the set of slots is constant and the same near the two centers. Otherwise there is a change of slot at their normalized limit. Such a change has time index a site minus $O_i$ up to bounded terms and fixed lifts, so by (7) it is among the **fixed** central indices, included with room by taking $P_0$ large first. For those remaining indices with a common set of slots, the test is just whether some slot $i$ satisfies $|l+i|\le P_0$. The time seam is away from all relevant normalized limits. This proves the property even at the outermost translations.

All the conclusions of DensePairs §§2–4 up to the use of its condition (1) now apply. In particular, if (1) of the present note fails by an unbounded factor, then $\mathscr P_2-D_2$ divided by $W/N$ tends to infinity after extraction. The input minimizing tests at 1 and 3 have amount $O(1/W)$ off the fixed samples by DensePairs §3. The near intervals have length $O(R)$, far intervals have length $\succ R$ (meaning ratio tending to infinity), and packets of fixed times have bounded diameter and common exact internal differences. The proof of these statements was independent of the arithmetic exclusion in DensePairs. Each short gap is the piece of a near interval between packets or between a packet and a radial end, or the entire interval if it has no packet. Long gaps are the far intervals split at the seam.

## 4. The product bound for every pair actually needed

On either input test move the nonfixed amounts in packets to the adjacent free times, exactly as in [PacketCuts §3](PacketCuts.md). Keep the old pairing as a record of the two target slots and gaps for these amounts. Every nonfixed near incidence has a long partner. We claim, uniformly over the required short-to-long joins, that if their gap sizes are $g,v$ in steps, then
$$
                             gv/N\ \longrightarrow\ \infty .      \tag{9}
$$
This is only for the pairs being used, and permits failure of (5) in DensePairs for arbitrary combinations of the shortest gaps.

Suppose otherwise and choose one such incidence on a subsequence with $gv=O(N)$. Since $R\prec v$ and $g$ tends to infinity, $g=o(W)$ and $v=o(N)$. In particular the short gap cannot touch a radial boundary, by the $c_7W$ margin and the length of the arcs. The long gap cannot touch the seam. Use adjacent fixed times $n_0,n_1$ on the two sides of the short gap and fixed samples $X_0,X_1$ there in slots $i_0,i_1$. Let $X$ be the **original** near incidence, at time $n$ in slot $i$, with conjugate $Y=TX$ in the long gap. The packet move was bounded, so
$$
      n_1-n_0=g+1,\qquad n_0-O(1)\le n\le n_1+O(1).
$$
Put $Y_0=TX_0,Y_1=TX_1$. Write $Y_0=A+e_0$, $Y_1=B+e_1$ modulo $N$ with $A,B$ bounded translates of the synchronized representatives, $|e_0|,|e_1|\le D_0-c_7W$. In particular $e_0,e_1$ are in steps. The identities $TZ=Z$, $T=Z-1$ give exactly
$$
 \begin{array}{ll}
      Y_1=Y_0+jZ-(n_1-n_0), &j=i_1-i_0+n_1-n_0,\\
      Y=Y_0+dZ-(n-n_0),     &d=i-i_0+n-n_0 .
 \end{array}                                                      \tag{10}
$$
Thus $B=A+jZ+O(R)$, $j=g+O(1)$, and $d$ lies between $0,j$ up to bounded error.

The long gap lies between two intervals centered at (8), with origin distance $v+O(R)$. Add $O_{i'}$ to each center where $i'$ is the slot of $Y$. This gives bounded translates $C,D$ of representatives. The point $A+dZ$ lies in their short arc up to $O(R)$ by (10). It is precisely a candidate in ReturnClosure (3)–(4) after dividing positions by $N$. Lemma 2 supplies a representative $r'$ and bounded $l'$ with
$$
                          A+dZ=r'+l'Z+O(R)\pmod N .
$$
Now use the exact synchronization (6). Since $d=o(W)$, the error in this last equality can be taken **zero**. Consequently
$$
                    Y=r'+l'Z+e_0-(n-n_0)\pmod N,
                    \qquad |e_0-(n-n_0)|<D_0                    \tag{11}
$$
for large grids. The second assertion uses $g=o(W)$ and the radial margin, not just proximity on the scale $R$.

Subtract $O_{i'}$ again. The center $r'-H+(l'-i')Z$ has the same normalized limit as the two time centers bounding the long gap since $v=o(N)$. By (7) the three translated indices agree, in the indicated common lift. The property following (8) therefore includes the radius-$D_0$ interval at this center. Equation (11) puts $Y$ in a near block, a contradiction. This proves (9). It is important both to use complete time blocks and to synchronize the representatives. An extra $O(R)$ radial error in (11) could put the target outside the near set.

## 5. Simultaneous restoration

Transfer the fixed amounts and all gap totals by interpolation as in [DensePairs §5](DensePairs.md). Retain in addition the records of the paired incidences off the fixed samples, with the input amounts multiplied by their interpolation weights. Long-to-long incidences, including self-pairs, may be filled at their two ends by self-pairs, counting a given occurrence once. For a short gap needing any joins let $v_*$ be the **smallest length of its requested targets** from either input, using their identified lengths at tuple 2. Corresponding lengths at the three tuples are asymptotically equal uniformly, by DensePairs Lemma 2 and its extra conclusion, including short lengths tending to infinity. Thus $g v_*/N\to\infty$ uniformly for these short gaps by (9), and $R\prec v_*$.

Use the same split into slot groups, choice of end, and ordered target subintervals in the middle third of the long gaps as in DensePairs §5. In the short gap take source subintervals of length $\lceil C_8 N/v_*\rceil$ with sufficiently large fixed $C_8$. They fit with room, their lengths are $O(W)$, and they give eligible hits to every required target by the same denominator net. There is no capacity bound on any one hit. All fixed amounts, gap totals, eligibility conditions and pair equalities are restored, the latter before the $O(W/N)$ signed correction for the slot totals. The endpoint and interior order tests and the bounded primal argument are precisely those of DensePairs §5, with maximum error $O(W/N)$. Hence (1) holds on the failure sequence, a contradiction.

The passage to (2) is the strict comparison of DensePairs §5 using (1). The reciprocal spacing factor is $dt/dd\asymp k^{-7}$ by [ThinPressure (1)](ThinPressure.md), proving the assertion for spacing. No graph point at a change of winning configuration was excluded by a smoothness requirement.

## 6. Comparison with an entire price neighborhood

For (3), discard the loss strips in (2). Use $H_k=\exp(C_4\sqrt{\log k})$ and one of the remaining pressure intervals of width at most $C_2W/N$. At any violation recover the better pressure by StepRecovery (2). For large $k$ there is a packing strictly feasible at $d+H_k/(2N)$ with normalized loss at most $L+C_9\rho$, since the recovery costs $O(1/N)$ in pressure and $O(1/k)$ in loss. Attach the closed interval $[L,L+C_{10}\rho]$ with $C_{10}>C_9+1$. Any point of the two traces of loss above that interval must have pressure strictly greater than $d+H_k/(2N)$.

A disjoint family of attached intervals in this pressure strip therefore has cardinality at most $1+2C_2 W/H_k$. Enlarging a maximal such family threefold covers all its violation losses, since lengths are equal. Summing over the strips, the discarded length in addition to the original loss strips is at most
$$
             3C_{10}\exp(C_2\sqrt{\log k})\rho(1+2C_2 W/H_k)
                                   =o(1/\log k)
$$
by $W\rho=1/\log k$ and the choice of $C_4>C_2$. All the law prices at the selected centers differ by $O(\rho)$ by [PricedRows](PricedRows.md), and the actual law gives the reverse pressure bound up to $O(1/N)$ by StepRecovery (1). This proves (3). $\square$

For example, for any fixed $\xi>0$ the portions of the pressure graph with $0\le L'(d)\le k^{3/2-\xi}$ contribute at most $k^{-1/2+o(1)}+k^{-\xi+o(1)}$ to the continuous increase in the band, by integrating on (2). The same estimate had required extra hypotheses in [PellComparison (3)](PellComparison.md). The argument still permits continuous loss at faster rates. In particular (3) is an upper bound in **pressure** and is not a small oscillation bound on the scores of all near-maximizing laws.

### Replay

~~~sh
python3 -B scripts/peak_paths/return_closure.py
python3 -B scripts/peak_paths/dense_pairs.py
python3 -B scripts/peak_paths/all_pairs.py
~~~

The last script scans 15 Pell grids with synthetic short gaps and reciprocal long targets. It chooses representatives only at 1 and 2, checks the extrapolated common list against 17,218 direct rank hits, and tests (10)–(11) at 1,943,224 source indices. The 4,630 hits in the prescribed gaps include 20 ranks beyond the exact end indices, and 2,580 which an unsynchronized center one radial scale away would miss. All 13,890 translated time checks pass. The experiment tests the arithmetic of the proof, independently of the asymptotic statements about optimal packings.
