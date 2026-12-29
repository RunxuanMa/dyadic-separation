# Independent coordinates at both pressure maxima

A law at the second maximum of [SecondPrice](SecondPrice.md) can be on a curved boundary. We show that it always belongs to the closure of a piece on which **all undetermined entries can vary independently**. At regular points of the piece every active pricing expression and every tight order inequality has a strictly positive multiplier in a single system. A version on the finite grids gives simultaneous strict packings for a full box, including when the original law was taken at a boundary. We also keep track of how much of the affine price can be recovered this way.

## 1. A finite result

Use independent cumulative coordinates, taking only one copy of a law and substituting its reflection. A fixed zero or one may be substituted too. Write $P$ for the polytope given by the box and the order inequalities $u_i\le u_j$. Indeed for the comparisons in [CutValues §4](CutValues.md) reflected inequalities give just this same form. For any remaining identifications of equal variables use a single coordinate. We allow any subset of the order inequalities.

Let $f_a$ be the signed row fees. A row uses the coordinates in it, including those which enter through complementation. Thus $D^2f_a$ is positive definite on its used coordinates and zero on the rest. This follows by summing the squared variations of consecutive differences, with the two end variations zero. Consider any compact nonempty set
$$
          Z=\{u\in P:Q_s(u)\ge0\ (s\in\mathcal S)\},
          \qquad Q_s=n_s\cdot f+c_s,\qquad n_s\ge0,              \tag{1}
$$
with finite lists over a real closed field $E\subset\mathbb R$. Write $h_i\ge0$ for the box and order inequalities, including any fixed bounds used instead of substitutions. A constraint is active at equality. It **uses** a coordinate if its formula involves that coordinate, using only rows of positive coefficient in $Q_s$. We write $A(u)$ for the list of all active constraints at $u$, and $M(u)$ for their gradient matrix.

**Theorem 1.** There is a finite list of choices of a coordinate subset $D$ and values $v_D\in E^D$ with the following properties. Every $u\in Z$ belongs to the closure of at least one of the following pieces with $u_D=v_D$.

* The piece is relatively open in the coordinate plane $u_D=v_D$. Its active list is constant, and all active constraints use only $D$. At every point of the piece the rank of the active matrix is $|D|$.
* There are strictly positive multipliers on **all** members of that active list with zero total gradient. In particular the cone of directions satisfying the active linearizations is exactly $\{z:z_D=0\}$.
* From $u$ one can enter this piece by finitely many arbitrarily short straight displacements in $Z$. Every displacement preserves all the active constraints that are active at the end, keeping their used coordinates unchanged. At the last point there is a relative box of positive radii in all coordinates outside $D$ together. Every constraint active at $u$ and lost along the way has strict slack on a smaller closed box.

An empty active list uses the empty multiplier family. All lists can be taken over the field $E$. In particular for ordinary saturation on a fixed slice vertex the values are from finite algebraic lists, and for $Z'_b$ of SecondPrice they belong to that note's field $\mathbb E$ for the extracted program.

**Proof.** At the current point let $C$ be the cone of directions with $M z\ge0$. In its relative interior choose $z$ avoiding every coordinate hyperplane that does not contain $C$. A small forward segment stays in $Z$ by convexity and inactive slack. An active affine inequality survives exactly if its linear form vanishes on $C$. An active quadratic survives only when every coordinate used by it vanishes on $C$ in direction coordinates. Indeed a change in any such coordinate gives positive second derivative, with nonnegative first derivative. Repeat whenever a constraint can be dropped. No new one is acquired if the displacements are small. This process stops within the size of the initial list. At the last point every active gradient annihilates $C$, so $C$ is a vector space. Every coordinate used by an active quadratic is zero in all directions of that space.

For an active affine bound on a coordinate this conclusion is automatic. For the active order inequalities group the coordinates connected by equality edges. Their variations must agree within each group. If a group touching an edge has neither a bound nor a coordinate used by an active quadratic, its values can be varied just within this group to satisfy all its order linearizations, with at least one strict. Indeed a directed cycle would force a global identification already made in the choice of coordinates. Use a strictly increasing numbering of the acyclic graph. This contradicts termination. Thus every used coordinate is fixed infinitesimally. Let $D$ be the union of all the used coordinates. Then $C=\{z:z_D=0\}$, and the rank is $|D|$. Since the cone is a vector space, the negative of each active gradient is a nonnegative combination of the active gradients by the polar cone formula. Adding the resulting dependences gives the strictly positive multipliers, also allowing identically zero gradients.

For a fixed final list, the equalities in the $D$ coordinates have full column rank there. The points of full rank in that zero set are isolated by the inverse function theorem, hence form a finite set by semialgebraicity, with coordinates in $E$. All the other inequalities hold strictly, giving the stated relative openness. Every surviving quadratic had all its coordinates unchanged at each previous step. A surviving affine bound is also unchanged in its coordinate. Every coordinate in a final equality group agrees with the fixed member of that group throughout the displacements. Thus $u_D$ has not changed. Take arbitrarily small total lengths and use the finite list to pass to a recurring piece. This proves the theorem. $\square$

## 2. Simultaneous comparison on the grids

Use the sequence and omissions of [SecondPrice Theorem 1](SecondPrice.md), with $u_k\to u$, $k w_j\to a_j$, the long indices $H$ and the bounded indices $B$. Use all primary constraints at $b$ on $H$ and all expanded secondary constraints at $q$, so that (1) describes exactly $Z'_b$. Take the piece supplied by Theorem 1. If it has free coordinates, choose a sufficiently small closed relative box $V$ in that piece, arbitrarily close to $u$. Put
$$
                  V_k=\{u_k+v-u:v\in V\}.
$$

**Theorem 2.** For all large grids $V_k\subset P$, and uniformly on the whole box,
$$
 \begin{split}
    g_j(v_k)&\ge g_j(u_k) \quad(j\in H),\\
              \mathscr P(f(v_k))&=d+o(1/k)\quad(v_k\in V_k).
 \end{split}                                                       \tag{2}
$$
There is one $\delta_0>0$ such that the same conclusions hold when **subtracting** arbitrary amounts in $[0,\delta_0]$ simultaneously from the fees at all rows containing any of the free coordinates, using the altered fees on the left of (2) only. In particular every minimizing paired test at any of these unaltered laws charges all such rows together by $o(1/k)$, uniformly over the box. For the unaltered laws there are packings at the same centers strictly feasible at $t(d-\epsilon_k/k)$ with $\epsilon_k\to0$ common to the box and with loss $B_k(C,v_k)+O(1/k)$, using the notation of [PricedRows](PricedRows.md).

**Proof.** Active constraints on the final piece contain only unchanged coordinates. For all others the slack on $V$ has a strictly positive minimum, by choosing the box inside the piece. This proves the order assertion, and the same argument with the finite assignment lists on long intervals gives the first inequality of (2), including the fee decrease with sufficiently small $\delta_0$. In fact a surviving active assignment evaluates exactly as at $u_k$ and the other assignments exceed $b_j$ by fixed margins. The same slack argument on the secondary expression with the long values frozen gives a lower bound $q$ at every point of $V$, also with the fee decrease. As in the proof of [SecondPrice (8)](SecondPrice.md), on the finite grids the coefficients $kw_j-r^\nu_j$ on the long values are eventually positive and
$$
      \sum_{j\in H}kw_j\big(g_j(u_k)-b_j\big)_-=o(1).
$$
Here $x_-=\max(0,-x)$. Thus [LimitProfiles](LimitProfiles.md) gives the pressure lower bound $d-o(1/k)$ uniformly. One can also argue by compactness of $V$ and of the fee decrease box, extracting limits at any sequence of violations. The upper bound follows from monotonicity in the fees and [SecondPrice (3)](SecondPrice.md).

For a minimizing coefficient vector $\gamma$ at the unaltered fees, lowering all the specified fees by $\delta_0$ bounds the new pressure above by the old one minus $\delta_0$ times their total charge. This gives the charge estimate. Use the strict construction of [StepRecovery (2)](StepRecovery.md) with the uniform lower bound and absorb its $O(1/N)$ cost into $\epsilon_k/k$. $\square$

## 3. How much price can be varied?

Use $\rho=\sqrt{k/\log k}/k$. Write the affine price as
$$
 B_k(C,w)=B^0_k+\rho\, p_k\cdot w,\qquad p_k\to p
$$
after extraction, possible by PricedRows. We take $B^0_k$ to be the constant in the independent cumulative coordinates. The actual loss is $L=B_k(C,u_k)+O(1/k)$ and $1/k=o(\rho)$. Both the use of the same centers and the scaling of the price matter in the following statement.

**Theorem 3.** For the fixed limiting set (1) of §2 there is a semialgebraic relation $\mathcal R$ over $E=\mathbb E$ in $(p,y)$ with uniformly finite fibers over $p$. It has the following alternative. Either
$$
                   \lim (L-B^0_k)/\rho=p\cdot u
                            \quad\text{belongs to }\mathcal R_p,
$$
or there are a nonzero vector $z$, positive constants $l_0$ and $c_0$, and $\epsilon_k\to0$ such that for **every** $|l|\le l_0$ there are strict packings at $t(d-\epsilon_k/k)$ of loss
$$
                           L-l c_0\rho+o(\rho) .                  \tag{3}
$$
The input laws in the strict construction are $u+l z$. The error is uniform in $l$. The two alternatives may be taken disjoint by testing membership first. The finite fibers lie in the real algebraic closure of $E(p)$, which need not be $E$.

In particular, if the loss is stable to $o(\rho)$ under every decrease of $d$ by $o(1/k)$, then the finite-fiber conclusion holds. In the other case one of the strict comparisons improves the loss by at least a fixed positive multiple of $\rho$ at a pressure decrease $o(1/k)$.

**Proof.** Take $\mathcal R_p$ to consist of $p\cdot w$ for $w\in Z$ such that $p$ annihilates $\ker M(w)$. This uses just a finite list of polynomial systems and rank tests. For fixed $p$, split according to the active list. If the image on one part contains an interval, select a differentiable semialgebraic curve parametrized by $p\cdot w$ on a subinterval. Its derivative belongs to the kernel of the active gradients and has scalar product one with $p$, a contradiction. Thus every fiber is finite, uniformly by semialgebraic decomposition. Quantifier elimination gives the assertion on fields.

If $p\cdot u$ is not in this fiber there is $z\in\ker M(u)$ with $p\cdot z=-c_0<0$. The short two-sided segment at $u$ stays in $Z$ by convexity. Use the limiting laws $w=u+l z$ **without** translating the segment by $u_k-u$. At every $w\in Z$ the long values are exactly $b$ and the secondary value is exactly $q$. Hence (2) of SecondPrice and the uniform fee limit give
$$
                    \sup_{w\in Z}|\mathscr P(f(w))-d|=o(1/k).
$$
Use strict recovery as in §2, and $p_k\cdot(w-u_k)=-l c_0+o(1)$ uniformly. This proves (3). $\square$

### A finer test using only ordinary events

There is an analogous comparison with an explicit **one grid step** allowance, at the cost of restricting the test. Suppose a subset $H'$ of the nonempty events has
$$
 g_j(u)=b'_j\ (j\in H'),\qquad
                \sum_{j\in H'}w_j |g_j(u_k)-b'_j|=O(\delta_k),
                     \qquad \sum_{j\notin H'}w_j=O(\delta_k)
$$
for some $\delta_k\to0$. Use the active gradients in $\{w\in P:g_j(w)\ge b'_j,\ j\in H'\}$ to construct the finite fibers. In the second case of Theorem 3 the same comparison (3) now holds at
$$
          t\big(d-(d-D_k(u_k))_+-C(\delta_k+1/N)\big).            \tag{4}
$$
Indeed on the short segment the ordinary pressure is at least $D_k(u_k)-C\delta_k$ by these assumptions. The construction of [GridPressure Theorem 2](GridPressure.md) applies with the adjusted centers, break margins and common law polytope of the extraction. Its allowance in pressure is $C/N$ and the error in affine price is $O(1/k)$, as also follows by [PooledPairs Lemma 1](PooledPairs.md) and StepRecovery. The pressure lower bound is positive in the application.

For example, suppose $0\le V(w)-D_k(u_k)=O(1/N)$, with $V(w)$ the maximum of the ordinary table. Take $H'$ to be all events with $Nw_j\to\infty$ after extraction. By [ChargedRows (2)](ChargedRows.md) all these coordinates have fixed limiting algebraic values with weighted error $O(1/N)$. The rest have total length $O(1/N)$. Thus $\delta_k=1/N$ suffices and there is just a fixed finite list of these ordinary relations at the fixed seed and extraction bounds. More generally that argument works at any scale $\delta_k\ge1/N$ bounding the ordinary optimization error, using $w_j/\delta_k\to\infty$.

The displacement in (3) tests a **lower** pressure. Even (4) at bounded grid error can lie below a whole interval of rapid continuous loss. The results give neither a comparison at the same spacing nor a count of the contributing centers. Also the zero dimension of $E$ says nothing alone about a varying price direction $p$.

## 4. A marked block at each end of an arbitrary chain

Here we give a consequence for every chain length, using the *ordinary* saturation at a slice vertex of [PairSteps §1](PairSteps.md). Use the block laws and block numbers of [FixedBlocks §1](FixedBlocks.md), including the comparison $U_i(t)\le U_{i+1}(t+1)$, with constant tails. One can use the end identifications of that note. We allow the end identifications for $m\ge3$ and the canonical pair for $m=2$. For the next result write $U_0(t)=0$, $U_{m+1}(t)=1$.

Use the following marking. In (1) impose the saturation requirement that every **total** assignment cost be at least $D_*$, using the given positive lengths and one assignment at every positive-length height event. Apply Theorem 1, substituting identified coordinates and the original zero and one entries. Mark all blocks used by any active assignment at the resulting piece, including use on the reflected half. The active list there is nonempty as regards total costs, since $D_*$ is the maximum. All marked rows at the original law have their coordinates in the finite lists. Indeed they have remained unchanged. Moreover there is a single mixture of active assignments at the original law charging **all and only** the marks, whose derivative is nonpositive in every direction towards a law in the polytope used for (1). Normalize the positive multipliers of the total costs to sum to one. The affine terms in the gradient identity give the asserted derivative sign. This is a statement about the table, without identifying this mixture with the physical contact equilibrium.

**Proposition 4.** On every chain of $m\ge2$ columns with any number of blocks, suppose
$$
                 U_m(t)=U_{m-1}(t-1),\qquad
                 U_1(t)=U_2(t+1).
$$
Let $s$ be the first block where $U_{m-2}$ or $U_{m-1}$ is positive. At least one of $s,s+1$ is marked and has **both** a positive entry among the last three and a zero among the last two. If $U_{m-1}(s)>0$, then $s$ itself is marked. At the other end put $r$ equal to the last block where $U_2$ or $U_3$ is less than one. At least one of $r-1,r$ is marked with both an entry below one among the first three and a one among the first two. If $U_2(r)<1$, then $r$ itself is marked. For a pair use the given constant end entries. The assertions hold simultaneously with one marking and one mixture, with no dependence of the two-block bound on $m$.

**Proof.** We can work at a point of the piece arbitrarily close to the given law. The substituted zero and one entries ensure the same onset index. These substitutions are from a finite list. The mixture statement then refers to that restricted polytope. All positive entries and entries below one remain so by proximity. Increasing the support or changing a zero is allowed in testing a contradiction to $D_*$.

Let $j$ denote the first positive block of the penultimate column. Then $s\le j\le s+1$ by the block comparison. The last column first becomes positive at $j+1$. Before $s$ the final three entries are zero. Use the positive prefix argument of PairSteps §2, now on the **last two** columns. More explicitly put $a_{s-1}=\epsilon>0$, use $a_{t-1}=a_t^2/8$ backwards to a fixed earlier cutoff, put zero before the cutoff and keep $a_t=\epsilon$ for $t\ge s$. Set
$$
         U'_{m-1}(t)=\max(U_{m-1}(t),a_t),\qquad
         U'_m(t)=\max(U_m(t),a_{t-1}).
$$
All original block comparisons hold, including the one from column $m-2$ when present. There is no need to retain other end identifications imposed only for marking. Use the reflected change as well.

At $t<s$ in the positive prefix the fee gain is
$$
                a_t^2-a_t a_{t-1}+a_{t-1}^2-a_{t-1}
                            \ge 3a_t^2/4 .
$$
This uses the preceding zero, and works also when that zero is the exterior entry at a pair. At $t\ge s$ the only possible losses for sufficiently small $\epsilon$ are on $[s,j]$. On these blocks the last column is zero and the last three entries are not all zero. If none is marked, the fixed slacks of the finitely many total assignments counting them on this piece absorb the possible decreases. The other assignments on the old table do not lose. Take the earlier cutoff sufficiently early to include an entire path at common time on an open height interval as in PairSteps §2. Every assignment there must pay a positive prefix gain. More formally retain the old costs plus the possible decreases first, then add the nonnegative gains. Enlarging the old list by zero times does not change its minimum, since assignments extend. Thus we exceed $D_*$ in a fixed enlargement, a contradiction, including on a specified side of coincident angles as in PairSteps Lemma 1. Passage to the original law retains the same zero and one entries and marks. Reverse block time and columns and complement entries for the other assertion. $\square$

Together with the end reduction of [ShiftChains](ShiftChains.md), this gives marked entries with these localizations even for chains with several different staircases. It does not require either end of the chain to supply the same path as the other end.

### Replay

~~~sh
python3 -B scripts/peak_paths/free_entries.py
~~~

The exact regressions include 512 directed affine systems with 80 linear cones, 7,290 price directions and 21,870 signed fee probes in the box example with a circular boundary. The last two-column modification is checked on 1,876 triples of monotone sequences with the required link and end identification. All 2,198 decreases occur within the claimed range. No identification of a table multiplier with a physical load is used.
