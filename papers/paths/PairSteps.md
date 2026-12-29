# A positive prefix and the rigidity of two-column chains

We show how to pay for an extra path at the maximum regular pressure. This works with signed rows and with time orders that are accessible only from one side. In particular a two-column chain has just finitely many possible staircases at saturation, even if some of its rows have zero multipliers in a given equilibrium. The optimization here allows **all** chain lengths and angles in the other chains.

## 1. Saturated laws

Fix the seed, the four blocks of sites $S^*$ and the logarithmic band of [PricedRows §1](PricedRows.md), including both traces. Write $D_*=D_{\rm reg}(S^*)$, $W=\sqrt{k/\log k}$ and $\rho=W/k$. We use the finite regions of [CutValues §§4–5](CutValues.md) for a fixed radius and chain partition. Include all rows in the radius, even those of fee zero, all needed comparisons and both reflected halves. The region fixes the sign of every membership and time comparison and orders the height events. A point on the closure uses the values **from this region**, with the same polytope $P$ of cumulative laws. Thus the pressure has the form
$$
                  D(S,y,u)=\sum_j w_j(S,y)g_j(u),\qquad
             g_j(u)=\min_{\alpha\in\mathcal A_j}q_{j\alpha}(u) ,
$$
where the lengths $w_j$ are nonnegative affine and the costs are sums of row fees with nonnegative integer coefficients. A saturated law at a point on the slice $S=S^*$ is a law in $P$ with value $D_*$. We only use regions with regular interior data as in CutValues, allowing fixed lower-dimensional equalities.

**Lemma 1.** In the band, the laws of [StepRecovery](StepRecovery.md) on the actual centers are within $O(1/W)$ of saturated laws at a **fixed finite list of vertices**. This holds uniformly for closed optimizers and strictly feasible packings approximating the right trace to the precision of StepRecovery.

**Proof.** By [GridPressure §4](GridPressure.md), [PricedRows (3)](PricedRows.md) and [StepRecovery (14)](StepRecovery.md), the data have
$$
                 |S^k-S^*|=O(1/W),\qquad
                   D(S^k,y^k,u)\ge D_*-O(1/W).
$$
Use the finite choice of radii of [FaceRounding §1](FaceRounding.md). In any of the fixed closed angle and height regions occurring arbitrarily far, the slice at $S^*$ is nonempty by compactness. The linear error bound for its fixed inequalities in a bounding box gives some $\bar y$ in the slice with $|\bar y-y^k|=O(1/W)$. With $u$ unchanged the value there is at least $D_*-O(1/W)$, by bounded costs. It is affine in the angles on this region. Some vertex $y_0$ of the slice therefore has at least this value. By [CutValues (11)](CutValues.md), every law at that vertex has value at most $D_*$. By finiteness, only vertices with maximum exactly $D_*$ need be kept for large grids. At each, the saturated set in $P$ is given by requiring all the convex quadratics $\sum_j w_j q_{j\alpha_j}$ to be at least $D_*$. [CutValues Lemma 2](CutValues.md) on these fixed lists gives the claimed distance. The vertex only specifies a set of comparison laws. It need not be near $y^k$. $\square$

We recall the reason for the upper bound on this slice. Approach the point along regular data of the given region, with regular angles also for the limiting sites. At rows meeting sites in the limit, move the missed comparison through the run as in GridPressure §4. The minimal updates on low and high links are $u_i\mapsto\max(u_i,u_{i-1})$ and the identity, respectively, and they commute. Changes to rows approaching sites cost $o(1)$ uniformly over tests. Moving the sites in the remaining integral costs $o(1)$ by the fixed number of slot events. Thus the limiting value is at most $D_*$. This argument works at any enlarged **fixed** row radius, by extraction of the extra comparisons. In particular any modification feasible along the approaching data with fixed radius and limiting value strictly above $D_*$ gives a contradiction. This last test includes new rows with earlier offsets.

## 2. Adding a path

Use the ordered cut of [OrderedPressure §1](OrderedPressure.md), with slots $P_x,\ldots,R_x$ at height $x$ and outer times $-x,J-x$. At $S^*$ choose an open interval of heights of positive length less than one on which all slot indices are fixed. Shorten it away from the ends so they stay fixed on approaching data as well. Choose an open interval of times strictly between the two outer times for all these heights, shortening the height interval again if needed. Write $L=R_x-P_x+1$. Every such time lies inside all $L$ gaps. The row phases for this time are
$$
                  (P_x+i+1/2)z+e\tau\bmod 1,\qquad 0\le i<L.
$$
They occur on consecutive rows of a single chain if the first phase occurs at the specified slot and time. For any limiting chain angle this can be arranged at arbitrarily early offsets by irrationality of $z$. The time remains in the interval on close regular data. Every cut charges one of these rows, by taking the first slot whose right cut is later than $\tau$. Adding nonnegative fees everywhere, at least $\delta>0$ on these rows, increases the pressure by at least $\delta$ times the length of the chosen height interval. This uses the signed cut formula directly. No path duality for signed capacities is necessary.

A separate pair of columns can always supply such a path. Use consecutive rows $(v_j,v_{j-1})$ with a final $v=1$, earlier values given successively by $v_{j-1}=v_j^2/8$ for a sufficiently long finite list, then zero before it and one after it. Each row from the first positive $v$ through the first one has positive fee
$$
              F(v_j,v_{j-1}),\qquad F(b,a)=b^2-ab+a^2-a .
$$
Indeed $a\le b^2/8$ gives $F(b,a)\ge 3b^2/4$. The comparisons hold even if all links are low. Reflect the pair in the other half. When choosing new angles in the prescribed open interval the regularity exceptions are countable. The gain of this addition can therefore be bounded below by a constant depending only on the seed.

**Corollary 2.** In the first half, each of the two constant blocks has at most one singleton chain at saturation. More generally deleting two columns of that block, with their reflections, and repacking the other columns in any regular list at $S^*$ leaves a fixed positive deficit from $D_*$, where the deleted rows are omitted from the fees and the slot and site data are unchanged.

**Proof.** Reorder whole chains within the block, leaving all their angles, lengths and laws intact. Reflection gives the same operation in the opposite block. Two vacant positions suffice for the new pair just constructed. This proves the deficit. In the case of two singletons, each of their row fees $v^2-v$ is nonpositive, so omission cannot hurt. For a law given from one side, transfer the lists to $S^*$ as in §1 first. The loss tends to zero and the two singleton chains are still singletons. $\square$

The same deficit rules out any two chains of the same block whose **combined** total positive row fee is sufficiently small, if they contain at least two columns in all. Indeed omitting these chains costs at most $J$ times that total, counting both halves, by the test formula (4) of OrderedPressure. Use two of the places for the added pair and any others for single whole atoms.

## 3. A pair inside an arbitrary optimal list

Write $(v_j,w_j)$ for the row of a first-half two-column chain. Both coordinates increase weakly from zero to one. A low link at $j$ requires $v_j\le w_{j+1}$ and a high link has no such requirement. Group the consecutive rows into blocks ending at each low link, so a block consists of one low row or a high row followed by a low row. Indeed the high interval ending at site $X_i$ starts at $X_{i+1}-z$ and has length $e(S_{i+1}-S_i)\le e$. Its $z$ translate is just after $X_{i+1}$ in low, since that low length is at least $el>e$ by the slot formula ($q\ge1$). This is for the approaching regular list, so all signs are strict.

For block $t$ let $b_t$ be its last row index, and define the staircase
$$
                         x_t=\max(v_{b_t},w_{b_t}).
$$
It increases from zero to one. On every row of this block with $a=x_{t-1}, b=x_t$ we have
$$
                0\le v_j\le b,\qquad a\le w_j\le b .
$$
The **canonical** pair puts $(b,a)$ throughout the block. This is an admissible pair, also after reflection, and it weakly increases every fee, since
$$
     F(b,a)-F(v,w)=(b-v)(b+v-w)+(w-a)(1+b-a-w)\ \ge\ 0 .         \tag{1}
$$
If $b>a$, equality requires $v=b,w=a$. In treating end blocks one can add zero and one rows and enlarge the offset radius by a fixed amount. In particular a high link out of a terminal constant row causes no truncation convention. Use the same enlarged tables on the approach, extracting the finitely many extra signs and orders. Extra rows on the original constant tails have fee zero. The reflection sends offset $j$ to $1-j$ with reversal and complementation and has the same fees. Thus at saturation the replacement leaves the value exactly $D_*$ and every positive-length event minimum is unchanged.

**Theorem 3.** At saturation the list of staircases of a two-column chain, with fixed original radius, is finite. At every strict step $x_{t-1}<x_t$ at least one row of the block is exactly $(x_t,x_{t-1})$ in the original law. The staircase values can be taken algebraic.

We first prove the following necessity for a canonical law. In the finite table call a block used if a minimizing assignment on some **positive-length** event counts a row of that block or its reflection. Count the row in this definition even if its fee is zero. Every strict step is used.

Suppose a strict step $t_0$ is unused. We can perturb the staircase before $t_0$ so that fees do not decrease there, and add a strictly positive path on earlier zero rows. The only possible small fee loss will be at $t_0$ itself. Here are the details. Before $t_0$ all old values are strictly below one. Let $t_1\le t_0$ be the first positive index. Put a small $\epsilon>0$ at $t_1-1$ and use the backward squaring recurrence of §2 on preceding blocks out to a fixed earlier cutoff. Use zeros before that cutoff. Choose the cutoff so that the new positive rows contain a full path of §2, strictly before the old nonconstant rows. This is possible by first choosing a fixed run of row indices at the limiting angle and then covering the run by entire blocks. All earlier zero-block fees stay nonnegative, with strictly positive fees along this path. If necessary extract extra block memberships on the enlarged fixed radius.

From $t_1$ to $t_0-1$ add $K_t\epsilon$ to $x_t$, where $K_{t_1-1}=1$ and the increasing constants are chosen successively so that
$$
                 (2b-a)K_t>(1+b-2a)K_{t-1}.
$$
This is possible since $2b-a\ge b>0$. By differentiation of $F$ each of these fees increases for sufficiently small $\epsilon$. The staircase stays ordered, including across $t_0$ by its strict step. At and after $t_0$ keep the old $x_t$. Thus the only possible fee loss is $O(\epsilon)$ in block $t_0$ and its reflection.

In the table before addition of the path, even decreasing just those fees by $O(\epsilon)$ does not lower the limiting value for sufficiently small $\epsilon$. On each positive-length event every assignment counting such a row has fixed strictly positive excess, and the list is finite. Zero-length events have no effect in the limit. This comparison of fees is allowed whether or not the intermediate fee list comes from a law. Further zero rows do not change the minimum, since assignments on a subsequence of times can always be extended in nondecreasing order. Now include all the fee improvements. For fixed small $\epsilon$ the added path gives a fixed positive gain along the approach. All changes respect the low links, and reflection makes the changes on the other half with the same fees. This contradicts §1 and proves the necessity.

To prove finiteness, consider the set of all saturated laws in the enlarged fixed table with the given pair canonical. It is semialgebraic. If its staircase image were infinite, some staircase coordinate would have an interval in its image. Use semialgebraic choice on this interval and restrict to an open subinterval with differentiable law, constant active sets of assignments on positive-length events, and constant tight linear constraints, as in [CutValues §1](CutValues.md). The chosen coordinate can be the parameter. Each positive-length minimum is constant there by CutValues Theorem 1 applied to just those events. Write $d$ for a tangent vector to this arc with nonzero change of the staircase. Let $t_0$ be the first index whose staircase derivative is nonzero. It is a strict step since an equality with the previous index would force identical derivatives.

Move a small positive distance along the **straight** tangent at this point. All linear constraints including the canonical ones still hold. Every previously active cost has derivative zero, and all costs are convex quadratics. Any active cost counting the indicated block or its reflection increases strictly, since its Hessian includes the squared changes of the consecutive differences of that row, and the first entry of the canonical row changes. The other active costs do not decrease. Inactive costs on positive-length events retain their slack. Hence no event minimum decreases and saturation implies every one is unchanged. Now no minimizing assignment on a positive-length event counts that block. This contradicts the necessity just proved since the step is still strict. This argument uses the enlarged table with enough constant tails to specify the block variables, and the path contradiction always permits a further fixed enlargement. The finite sets are semialgebraic over the real algebraic numbers by [FiniteProfiles Theorem 2](FiniteProfiles.md) and the fixed vertex data of Lemma 1. Equivalently for arbitrary angles on a fixed slice one may first take a vertex having the same maximal value for the given law, by affinity. Thus the staircase values are algebraic.

Finally, take a minimizing assignment counting the strict block at the canonical law. All fees of the original law are no larger. The minimum on this event is unchanged, so equality holds at each counted row, possibly on the reflected side. Use (1). This proves Theorem 3. $\square$

## 4. Which first moments can vary?

A strict block with just one row is fixed in full by Theorem 3. At every block end the first coordinate is $x_t$, and at every block start the second is $x_{t-1}$. Indeed this follows at a strict step by monotonicity from the row of equality and the bounds preceding (1). Along a plateau following such a step the first coordinate is forced too by monotonicity, and the second by its two bounds. Initial zero blocks are constant. Thus on a two-row strict block the only possibilities are
$$
 \begin{array}{c|cc}
             &\text{high}&\text{following low}\\\hline
    \text{first possibility}&(v,a)&(b,a)\quad (a\le v\le b)\\
    \text{second possibility}&(b,a)&(b,w)\quad (a\le w\le b).
 \end{array}                                                       \tag{2}
$$
This is a necessary list, without asserting that all such variations preserve saturation.

For the prices now take closed optimizers or strictly feasible packings within $k^{-8}$ in **score** of the right trace. Either both first moment terms of the pair in [PricedRows (2)](PricedRows.md) are $O(1/k)$, or use the orientation (direct or reflected) making $\Psi\ge 1/k$ throughout the bounded neighborhood in question. This dichotomy follows from [BandMinima (5)](BandMinima.md) as in [LocalRows §2](LocalRows.md). Take the oriented chain before applying the staircase result, with its own row numbers. Reflection preserves the signed pressure and the low comparisons. In particular the proof of Theorem 3 can modify that half and copy to the other half.

**Corollary 4.** In this orientation the first possibility of (2) requires $v=b+O(1/W)$ in the finite comparison. Up to $O(1/k)$ in normalized price, the first moment part of the pair is given by a finite list of staircases with a **one-sided** remaining correction. In the oriented coordinates the sum of the two mean offsets is
$$
        m_1^{\rm can}+m_2^{\rm can}-\xi+O(1/W),\qquad
          0\le\xi\le\sum_{\text{two-row blocks}}(x_t-x_{t-1})\le1. \tag{3}
$$
Here $m_i^{\rm can}$ are the means of the canonical pair on the indicated finite list. If no high link occurs at a strict block, the means are determined to $O(1/W)$ by the list, without any lower bound on a cut multiplier.

**Proof.** By Lemma 1 work at an exact saturation within $O(1/W)$ of the selected laws. At bounded offsets the cumulative values in the original packing are within $O(1/W)$ of these as well by [StepRecovery (15)–(16)](StepRecovery.md) and the cumulative estimates in that proof. All assertions about a first or second possibility are up to these errors. In the first possibility the single-index inequality [LocalRows (4)](LocalRows.md) at the first column of the high row gives
$$
                     b-v\le (a-2v)_+ + O(1/W)=O(1/W).
$$
Indeed the next value is $b$ and the outgoing comparison is high. The local inequality uses the original packing, and its substitution error at these bounded offsets is $O(1/W)$ as in LocalRows (5). This also works if extra zero or one rows were included at the ends, by using the original local test there.

In the second possibility the change from the canonical row is $w-a\in[0,b-a]$ in one cumulative entry. For laws with the same total mass the difference of first moments is minus the sum of cumulative differences. Summing gives (3). On a pair the two $\Psi$ values differ by $O(1/k)$ and both are $O(\rho)$, so the price effect of the uncertainty in (3) is the term $-\Psi_{C_1}\xi/c_1$ in that orientation, up to $O(1/k)$. Reflection reverses the signs of the means and changes the signs of the corresponding increments up to $O(1/k)$, giving the same price rule. The finite approximation error costs $O(\rho/W)=O(1/k)$. $\square$

The argument applies without choosing any particular stress or pressure multiplier. It fixes a two-column chain completely to the stated precision away from its high links, allowing other chains of arbitrary lengths. It does not yet bound the variation of all longer chains or the number of free translations of the first centers. These estimates alone do not give a jump count.

## Replay

Run
~~~sh
python3 -B scripts/peak_paths/pair_steps.py
~~~
The integer checks cover the domination and equality cases of (1), low and high links, reflection, the propagation of changes through early blocks, and the ordered cut on adding a path to signed fees. The proof of finiteness uses the perturbation argument independently of the numerical checks.
