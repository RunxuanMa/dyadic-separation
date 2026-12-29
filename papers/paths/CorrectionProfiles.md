# A common estimate for the price of pairing

The comparison in [SparsePairs](SparsePairs.md) was for a **fixed** center tuple and an absolute pressure. Here we subtract the ordinary pressure first. At scale $1/k$ the remaining functions of the entire law vector have a uniform modulus of continuity across grids and tuples. We also obtain finite lists shared by all tuples, and an exact local Lipschitz bound where the discrepancy is comparable to $1/k$.

## 1. The normalized correction

Use the fixed data and uniform bounds of SparsePairs. Keep zero marks as well as positive and negative fees. Write $f=f(u)$ for the vector of row fees in PairedProgram, and $g_I(f)$ for the minimum on the ordinary height event $I$ of ReserveCuts §1. Use the order and regularization of the given tuple. Thus
$$
 D(f)=\sum_I |I|g_I(f),\qquad
 c_k=\frac{\mathcal Q'_k e'}{\mathcal Q e}=1+O(1/N),\qquad
 R_k(f)=k\left(\mathscr P(f)/c_k-D(f)\right).
$$
Here $\mathscr P$ is the unboxed paired optimum at this tuple, and $N=2Mk$. This note uses $R_k$ for the correction, unrelated to the support radius. Comparisons of two inputs on a given table use the same slots, centers, exemptions, order, ordinary heights and pairing map. We can allow arbitrary uniformly bounded signed row fees on these lists. Indeed the cut formula, wall estimate and reserve argument only use their bounds, the step groups, and the geometric margins for the centers. Feasibility and duality for these fees follow as in PairedProgram §1 and PairedCuts §§1–3.

**Theorem 1.** There are constants $C,C_1$ such that, uniformly on these data, $|R_k|\le C$ and the following hold.

1. For each integer $1\le m\le k$, there is a single nonempty compact polytope $\mathcal B_m$ for the tuple, independent of $f$, with nonnegative coordinates $(z_b,r_I)$ of sum at most $\exp(C_1m^2)$, for which
$$
 0\le \min_{\mathcal B_m}
          \left\{z\cdot f-\sum_I r_I g_I(f)\right\}-R_k(f)
                                                    \le C/m .     \tag{1}
$$
The left side is zero whenever $E_m(f)>1/m$ with $E_m$ as in SparsePairs §2. In particular it is zero if $R_k(f)>C/m$ for sufficiently large fixed $C$.
2. For $0<\epsilon=\|f-f'\|_\infty<1/2$ one has
$$
             |R_k(f)-R_k(f')|
                         \le \frac{C}{\sqrt{\log(2/\epsilon)}}.   \tag{2}
$$
For each fixed $c>0$ the correction is uniformly Lipschitz on the set $R_k\ge c$, with constant depending on $c$. The assertions apply to the laws as well, since $f$ is uniformly Lipschitz in them.
3. The functions $R_k$ on **all** the tuples, after specifying the finite ordinary assignment lists, have a common uniform $C/m$ approximation for $k\ge m$ by a list of at most
$$
                          \exp(\exp(C_1m^2))                      \tag{3}
$$
functions. Each is a minimum of at most $\exp(C_1m^2)$ expressions as in (1) with fixed coefficients. Only the ordinary assignment lists, not the event lengths, occur in these functions.

For instance if two laws differ by $O(1/k)$ on the same tuple and the discrepancy at the first law exceeds a fixed positive multiple of $1/k$, then the **change** of $\mathscr P-D$ is $O(1/N)$. This conclusion does not presume regularity of the optimizer in the pressure program.

## 2. Partial tests

We use height measure in one period of PairedCuts (9)–(10). A choice at a height consists of all its internal cuts in order, on eligible samples, with the exact end constraints. It has a vector of charges $a_b$ given by the number of steps of group $b$ assigned to the indicated slots by (10), divided by the size of the group and summed over the relevant lifts. The vector has bounded norm. The integrated cost in units $\mathscr P/c_k$ is the integral of $a\cdot f$.

Call a height exceptional if discarded or boundary in [ReserveCuts §2](ReserveCuts.md). In particular include all heights with an end within $4k/E'$ of an ordinary mark, and the $O(1/N)$ changes in endpoint conventions there. Use a common set for all laws. The exceptional heights have total length $O(1/k)$. At every other height the following two properties hold, disregarding endpoints of measure zero.

* Every ordinary assignment can be realized with self-paired walls and has exactly its ordinary charge vector.
* Every exact choice of eligible cuts has cost at least $g_I(f)$ for the containing ordinary event. In fact its vector $a$ is an average of ordinary vectors by the step comparison in [ChargedRows Lemma 2](ChargedRows.md).

The second property also holds with just the $O(1/N)$ convention changes discarded. Hence the wall comparison gives $-C/k\le R_k\le C$.

A partial test takes a subprobability on the choices at each height, of total mass $b(x)$ equal to one at exceptional heights. Require its integrated cut amounts to agree at every pair. In particular the test can be completed by ordinary minimizers on walls on all unused height measure. Let
$$
       z=k\int a\,d\pi,\qquad
       r_I=k\int_I b(x)\,dx,                                      \tag{4}
$$
where $\pi$ is the measure of the partial choices, including the height integration. Impose the bound
$$
                         k\int b(x)\,dx\le B_m=\exp(C_2m^2).
$$
Define $\mathcal B_m$ by these projections. This is a compact polytope, since one can subdivide height by the finitely many exact cut and charge changes, ordinary events and exceptional boundaries. On each interval retain only the total amounts per choice, bounded in sum by the interval length, with equality on exceptional intervals. Constant mixtures realize them. The dimension of the **projection** in (4) is bounded independently of $k,m$. Self-paired walls on just the exceptional heights prove nonemptiness with $C_2$ sufficiently large. Completing a partial test gives cost exactly
$$
                   D(f)+\frac1k\left(z\cdot f-\sum_I r_I g_I(f)\right).
$$
This proves the first inequality of (1), and the sum bound on the coordinates follows by increasing $C_1$.

## 3. Canceling balanced choices

We give an elementary estimate used to thin an exact minimizer. Let $A$ be an integer matrix with $d$ rows and column Euclidean norms at most $H\ge1$. For any finite nonnegative vector $v$ there exists $v'$ such that
$$
       0\le v'\le v,\qquad Av'=Av,\qquad
       \|v'\|_1\le d\, H^d\|Av\|_1 .                              \tag{5}
$$
If $d=0$ take zero. Repeatedly subtract a positive multiple of a nonzero nonnegative kernel vector on the current support up to the first vanishing entry. This terminates. On the surviving support the nonnegative solutions with right side $Av$ form a bounded polytope. Otherwise normalize an unbounded sequence to obtain a nonzero nonnegative kernel vector. At a vertex the positive columns are independent. Choose a nonsingular square minor on them. Its determinant has absolute value at least one and the cofactors have absolute values at most $H^d$ by the column norm bound. Cramer's rule now bounds the sum at each vertex, hence throughout the polytope. Use the surviving restriction of $v$, so the coordinatewise domination in (5) holds.

Suppose $E_m(f)>1/m$. Start with any minimizing exact paired test. Retain all exceptional choices and all choices having at least one cut outside the set $\mathcal H_m$ of [SparsePairs Lemma 2](SparsePairs.md). The latter lemma bounds the total height measure so retained by $Cm/k$, including the exceptional choices. The set $\mathcal H_m$ is a union of whole pairs with at most $Cm^2$ samples. Thus on the remaining choices we only need to record imbalances on its nonself pairs. Use one row per pair, contributing $+1$ for each use at one end and $-1$ at the other. A full choice at one height contributes an integer column of norm at most a fixed $H$, since the number of simultaneous cuts is bounded.

Take $v$ to be the amounts of the remaining choices grouped by their columns. We have $\|Av\|_1\le Cm/k$ by the exact initial balance. Apply (5) to keep subamounts of total at most $\exp(C_2 m^2)/k-Cm/k$, increasing $C_2$ if necessary. This is possible by scaling down each group proportionally. All imbalances remain canceled, including the pairs outside $\mathcal H_m$ which were entirely retained. The partial test meets the bound in §2. On the unused portions we have removed only nonexceptional choices, and their replacement by ordinary minimizing wall choices cannot increase the cost. Optimality gives equality in (1).

## 4. Wide or cheap reserves

If $E_m\le1/m$, use the boundary construction of [ReserveCuts §§2–3](ReserveCuts.md). We specify the size of the resulting partial test. For bounded $m$ it suffices to keep the exceptional heights with common walls, at correction cost bounded by a constant. Otherwise take $m$ large enough that $m\ge A_1$ in that construction and $1/m<B_0$. For a boundary height outside the convention changes let $z(x)$ denote the closer end distance in steps in ReserveCuts (4). For $z(x)\ge A_2 k/m$ one has $A_2/z(x)\le m/k$. Hence the reserve there can be taken to cost at most $1/m$ over its ordinary minimum per unit of height. More explicitly one can use the single assignment attaining $E_m$, its available interval of width at least $m/k$ in the sense of the supremum, and the common subinterval from ReserveCuts §2. The partner requests total $O(1/k)$ and fit disjointly in its available heights by the choice of $A$. Every end string fits by the rotation estimate there since $z(x)m/k\ge A_2$. Keep the boundary choices and precisely these additional reserve portions. On the convention changes and on the remaining boundary heights use common walls. The latter exceptions together cost $O(1/N+k/(mE'))=O(1/(km))$ by the bounded number of marks. Thus the retained measure is $O(1/k)$ and the cost over $D(f)$ at most $C/(km)$. All pairs on the retained portions are balanced. This finishes (1). The last exactness criterion follows from SparsePairs (3) and $c_k=1+O(1/N)$.

## 5. Uniformity and the common list

The functions $g_I$ have fixed Lipschitz constants in $f$, since they minimize finitely many sums of bounded multiplicities. Formula (1) gives
$$
           |R_k(f)-R_k(f')|\le 2C/m+\exp(C_3m^2)\epsilon .      \tag{6}
$$
Take $m$ of size $c_3\sqrt{\log(2/\epsilon)}$ for a sufficiently small fixed $c_3>0$, with a minimum of one. If this would exceed $k$, at $m=k$ the partial test bound can include the entire measure, giving exactness unconditionally. In this last case retain only the second term of (6), increasing the fixed constants for small $k$. This proves (2). On $R_k\ge c$ use fixed $m>C/c$, where (1) is exact, to obtain the Lipschitz bound.

Round every profile in (4) down to a multiple of $1/m$ in each coordinate. Since the dimension is fixed and all inputs bounded, the minimum with the rounded list differs by at most $C/m$. There are at most $\exp(C_1m^2)$ possible rounded vectors and at most (3) possible subsets, increasing $C_1$ throughout. The ordinary choices of assignment lists take only finitely many forms at the fixed radius and seed. This proves the theorem. $\square$

## 6. Long event values at the actual optimum

Take the price band and graphs of [PellComparison §1](PellComparison.md), with the extraction bounds and accuracy in StepRecovery. Thus
$$
     W=\sqrt{k/\log k},\qquad \rho=W/k,\qquad
                       \eta/\log k\le L\le c/\log k .
$$
Write $u$ for the law selected in StepRecovery (1) at a graph point $(d,L)$. The following conclusion holds for both traces and arbitrary switches, without differentiating the optimal value.

**Theorem 2.** Fix $c_*>0$. Outside intervals of losses of total length $o(1/\log k)$, every graph point with
$$
                              R_k(f(u))\ge c_*                    \tag{7}
$$
has a law $v$ at the **same centers** with the following properties, for fixed $A_*,C_4$ (here $A_*$ denotes a length constant only). Write $K_k=\exp(C_4\sqrt{\log k})$.
$$
 \begin{split}
  |v-u|&\le K_k/k,\\
  |\mathscr P(f(v))-d|+|D(f(v))-D(f(u))|&\le K_k/N,\\
  |R_k(f(v))-R_k(f(u))|&\le K_k/k .
 \end{split}                                                       \tag{8}
$$
On **all** the events of length greater than $A_*/k$ the vector of ordinary minimum costs at $v$ belongs to a fixed finite list. More precisely $v$ belongs to one of a fixed finite collection of compact semialgebraic subsets of the law polytope on which those entries are constant. Thus the ordinary contribution of these events can be frozen in the actual comparison with subpower error in grid steps. The hypothesis (7) holds, decreasing $c_*$ by a fixed factor, when $d-D(f(u))\ge 2c_*/k$, by StepRecovery.

We first prove a finite comparison that applies **without** (7). Below we can increase the fixed exponent constant in $K_k$ a bounded number of times.

**Lemma 3.** Outside intervals of losses of total length $o(1/\log k)$, simultaneously for every law $w$ at the selected tuple,
$$
      \mathscr P(f(w))\le d+
                    \frac{K_k}{k}\left(\rho|w-u|+1/k\right).      \tag{9}
$$
The same bound holds for all other tuples in the common collection of StepRecovery (2) on replacing $\rho|w-u|$ by $(B_k(C',w)-L)_+$, when this positive part is $O(\rho)$ with a fixed constant.

**Proof.** By PellComparison Theorem 1 we may discard $k^{-1/2+o(1)}$ total length of losses and work in at most $\exp(C_5\sqrt{\log k})$ pressure intervals each of width $\omega=(\log k)/k$ (enlarge to this width or split at fixed factor cost). Use just the second formulation, since $L=B_k(C,u)+O(1/k)$ and the price on the fixed tuple has Lipschitz constant $O(\rho)$. At a point in such a pressure interval let
$$
                   b=(B_k(C',w)-L)_++1/k .
$$
On a violation of (9) in that formulation, strict recovery gives a packing of loss **less** than $L+C_6 b$ at separation strictly above $t(d+\xi)$ for
$$
                   \xi=\min(\omega,K_k b/(2k)).
$$
Indeed the recovery pressure loss $O(1/N)$ is absorbed by half the violation and $d$ tends to $D_*>0$. The pressure parametrization is in the interior for these comparisons. Since $K_k \rho=o(1)$, the second entry gives $\xi$ for large $k$.

Attach the interval $[L,L+C_6 b]$ to the violation. Any later graph point of loss above this interval must have pressure strictly greater than $d+\xi$, even for the strict trace, by the strict competitor. Thus for disjoint attached intervals ordered left to right, the sum of the increments $\xi$ is at most $2\omega$ in the pressure interval under consideration. The total length of this disjoint family is at most $4C_6 k\omega/K_k$. A fivefold interval covering gives the same estimate with a factor five for covering all violations there. One can select successively disjoint intervals of length at least half the remaining supremum, discarding each time the ones meeting the selection. This terminates for each grid by the positive minimum length. Summing over all the pressure intervals proves the result with $C_4$ sufficiently large. $\square$

**Proof of Theorem 2.** Use the fixed law polytope and events and the decomposition (9) of [CutValues](CutValues.md) for the weight vector of event lengths. Write
$$
 D=\sum_{i=1}^s t_i D_i,\qquad \max D=\sum_i t_i V_i,
 \qquad V_i=\max D_i,\quad t_i\ge0 .
$$
Here $D_i$ use fixed nonnegative weight vectors $a_i$ of sum one and all have a common maximizer. The number $s$ and possible lists are bounded. In this paragraph $D,D_i$ act on laws by composition with $f$.

Take $H$ a sufficiently large fixed number. For some $j\in\{0,\ldots,s\}$ there is no $t_i$ in $[H^j/k,H^{j+1}/k)$. Put $\theta=H^{j+1}/k$, $I_+=\{i:t_i\ge\theta\}$ and let $v$ be nearest to $u$ in
$$
           Z=\bigcap_{i\in I_+}\{w:D_i(w)=V_i\}.
$$
This set is nonempty and on a fixed finite list after passing over all possibilities. The error bound of CutValues Lemma 2 gives
$$
 |v-u|\le C_7 \max_{i\in I_+}(V_i-D_i(u)).
$$
Indeed each maximum requirement is a fixed family of quadratic lower bounds. For large $k$ the selected list is nonempty since $\sum t_i=1$. The discarded $t_i$ are smaller than $\theta/H$, so
$$
 D(v)-D(u)\ \ge\
             (\theta/C_7-C_8 s\theta/H)|v-u| .                   \tag{10}
$$
Before using the Lipschitz conclusion of Theorem 1, note that $V-D(u)\le C/k$ with $V=\max D$. Apply (9) at a maximizing law for $D$, use $R_k\ge -C/k$ and $d\le\mathscr P(f(u))+O(1/N)$, and recall $K_k\rho=o(1)$. Thus $|v-u|\le C_9/(k\theta)\le C_9/H$ independently of $H$.

Take $H$ large using (2) so that $R_k(f(v))\ge c_*/2$. Now apply the Lipschitz bound on this set, increasing $H$ at its original choice so that the Lipschitz error divided by $k$ is absorbed in (10). We get
$$
                \mathscr P(f(v))-\mathscr P(f(u))
                                      \ge c_{10}\theta |v-u| .
$$
Use (9) at $v$ and StepRecovery at $u$. The term $K_k\rho|v-u|/k$ is absorbed, giving $|v-u|\le C K_k/(k^2\theta)$. Inserting this in (9) and in the correction estimate gives all of (8), enlarging $C_4$.

Finally every event of length greater than $s H^{s+1}/k$ belongs to the positive support of $\sum_{i\in I_+}a_i$. On $Z$ all these ordinary minima take only finitely many fixed joint values by CutValues Theorem 1. Split $Z$ by this vector, taking the maximum length constant over the finite possibilities. This proves the theorem. $\square$

The price at $v$ differs from $L$ by $O(1/k)$ by StepRecovery and (8). The comparisons leave the law within its compact level set undetermined. Also the actual sets $\mathcal B_m$ in (1) may differ between tuples with the same ordinary order. The common list (3), for example with $m$ a sufficiently small multiple of $\sqrt{\log\log k}$, gives a subpower number of choices with uniform error tending to zero in the **normalized correction**. This precision alone does not settle whether all intermediate scores occur.

### Replay

~~~sh
python3 -B scripts/peak_paths/correction_profiles.py
~~~

The rational checks use 225 synthetic imbalance systems, 834 cancellations of nonnegative dependences, 2,700 signed replacement costs and 10,000 choices of scale lists. They verify the preservation of the right side, domination by the original amounts, the norm bound in (5) and the subtraction of the ordinary costs after refilling. The square-specific concentration and price estimates are analytic.
