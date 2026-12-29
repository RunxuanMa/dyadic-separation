# Simultaneous motions of the actual rows

We obtain a restriction on **every** subset of the fractional levels, including levels with zero charge in a limiting pressure test. It uses a displacement in the original square at the original separation. The criterion keeps both signs, several rows at once and the possibility of zero first-order score gain. A second result below eliminates multiple free vertices even across one-sided obstructions on a row.

## 1. Data and statement

Use the fixed lists, radius $R$, graph and loss band of [StepRecovery §1](StepRecovery.md). Use closed global optima, or packings with strict separation greater than the tested spacing whose scores are within $k^{-12}$ of the strict trace. The same tolerance is allowed at the closed optimum. These are available at every interior spacing. We do **not** assume a positive external load, a bound on the inverse slope, or contact equilibrium.

Take a subsequence, one chain of $m$ columns starting at $C$ and its list of vertices
$$
          I_{ij}=C+(i-1)T+j,\qquad 1\le i\le m,\quad -R<j\le R.
$$
Work in the open reflected tile in the square enlarged by $\ell$, as in [LocalRows §1](LocalRows.md). In particular $P=1,Q=T,Z=1+T$ are the three directions, $J,\bar J$ the displacement vectors, $B\asymp 1/N$ and $A$ the mass parameter. Use $\sigma=\ell t$ as the target even for a strict competitor. Extract limits $u_i(j)$ of the cumulative entries with the usual endpoints $u_0=0,u_{m+1}=1$ and constant tails. For $P,Z$ edges $E$ incident to the list write
$$
               r_E=\lim\frac{|E|^2-\sigma^2}{2BA}.
$$
Extract also, for the $Q$ edges from $I_{ij}$ to $I_{i+1,j}$, including $i=0,m$,
$$
 s_i(j)=\lim\frac{|E_i(j)|^2-\sigma^2}{B^2 A^2 |J|^2}\in[0,\infty].
$$
For an outgoing $P$ or $Z$ edge, respectively,
$$
 r_E=u_i(j+1)-u_i(j),\qquad
 r_E=u_{i+1}(j+1)+H^b_j-u_i(j),                                    \tag{1}
$$
where $H^b_j$ is one on high and zero on low. Include incoming edges with their predecessor indices. Indeed [LocalRows (1), (5)](LocalRows.md) and the horizontal formula of [CornerScale (7)](CornerScale.md) give (1). They also give
$$
 \frac{E_i(j)\cdot J}{B A|J|^2}
                   = u_{i+1}(j)-u_i(j)-\tfrac12+o(1),
      \qquad E_i(j)\cdot\bar J=1+O(B).                              \tag{2}
$$
The formulas only use convergence of the labels, available without equilibrium. All $P,Z$ vectors have scalar product $1+O(B)$ with $J$.

Call an incident $P,Z$ edge tight in the limit if $r_E=0$. For a fractional entry ($0<u_i(j)<1$) such edges go only to fractional entries at the same level, by (1). Join the fractional entries along these edges and take connected components, including singletons. There is no identification of equal levels without such a path.

Choose **any nonempty subset** of the components. Let $U$ be its vertices. In each row take the maximal consecutive strings of vertices in $U$. For a string $H=[a,b]$ in row $j$, include the edges indexed $a-1,\ldots,b$ in its test. Keep the string in the list $\mathcal H_U$ only if
$$
                          s_i(j)=0\quad(a-1\le i\le b).
$$
Thus both end edges count. Components can meet several strings, and a string can meet several components. Set
$$
   g_{ij}=2u_i(j)-u_{i-1}(j)-u_{i+1}(j),\qquad
   M_H(z)=\sum_{i=a}^b g_{ij} z_{ij}.                              \tag{3}
$$
A vector $z$ on the selected components takes one value per component and is zero off $U$.

**Theorem 1.** There is no vector $z$ nonzero on **each** selected component with
$$
                       M_H(z)=0\qquad(H\in\mathcal H_U).           \tag{4}
$$
If $\Psi_*=\max_{U}|\Psi_{I_{ij}}|$ has $\liminf k\Psi_*>0$, take a further limit $p_{ij}=\lim\Psi_{I_{ij}}/\Psi_*$ on $U$. Even the following inequalities have no solution nonzero on each selected component:
$$
          M_H(z)\ge0\quad(H\in\mathcal H_U),\qquad
                          \sum_U p_{ij}z_{ij}\ge0.                \tag{5}
$$
For a chain oriented at an active price, $k\Psi_{C}\to+\infty$, all the $p_{ij}$ are one. The conclusions hold for any simultaneous extraction of the limits. In particular (4) does not require an active price.

For instance every single component in an active chain has a string of its own, with **all** its incident $Q$ edges tight at the squared $B$ scale and with strictly negative sum of the $g_{ij}$. This includes components that cannot be detected by taking the limit of any particular pressure coefficient. Tightness at this scale means slack $o(B^2)$ in enlarged squared lengths. It need not mean exact contact.

## 2. Proof by moving along both grid directions

We first record the displacement calculation. Use a fixed set of moving vertices within the list, split on each row into maximal consecutive strings $[a,b]$. At each moving vertex use
$$
                BA(v_{ij}J+B w_{ij}\bar J)
$$
with zero coefficients at the stationary vertices. Suppose the $v_{ij}$ are bounded, and on every incident $P,Z$ edge oriented from $l$ to $l'$ one has
$$
                          r_E+v_{l'}-v_l>0 .                      \tag{6}
$$
Here the $v$'s are fixed throughout the subsequence. Then all such edges have strict slack after the displacement for any bounded $w$, by (1) and the scalar products with $J$. Use the non-neighbor margin and interiority of LocalRows §1. It remains to handle just the $Q$ edges.

On one string omit $j$ and put $\Delta v_i=v_{i+1}-v_i$ with $v_{a-1}=v_{b+1}=0$, and similarly for $w$. Whenever
$$
  \sum_{i=a-1}^b s_i+\sum_{i=a-1}^b (\Delta v_i)^2
                                +2\sum_{i=a}^b g_i v_i>0,         \tag{7}
$$
all these edges can be made strictly feasible simultaneously. Indeed at edge $i$ the new squared length minus $\sigma^2$, in the units defining $s_i$, is the old slack in these units plus
$$
        (\Delta v_i)^2+(2u_{i+1}-2u_i-1)\Delta v_i
                         +\frac{2}{A |J|^2}\Delta w_i+o(1).
$$
This is (2) and the expansion of the square. Truncate the limiting slacks to a fixed finite cap preserving (7). Call the truncated slack plus the first two terms $d_i$. Its sum is positive by telescoping. Choose $\Delta w_i=(A|J|^2/2)(\bar d-d_i)$ with $\bar d$ the average over the string, so the increments sum to zero, are bounded, and make every new slack at least $\bar d-o(1)$. Two different strings use disjoint edges, even with a single stationary vertex in between.

The derivative of the score in the unit square along the displacement is
$$
       \frac{nBA}{2\ell}
                  \left(\sum_{ij}\Psi_{I_{ij}}v_{ij}+O(1/N)\right).
                                                                    \tag{8}
$$
This is the single-vertex estimate of LocalRows §1 summed on the fixed set, also valid with both signs. The bounded $\bar J$ correction costs $O(B)$ inside the parentheses. No displacement of the reflected copy is to be counted a second time. A fixed positive multiple of $1/k$ in the parentheses gives gain at least $c/k^2$ by convexity, more than the score tolerance.

### A tilt when the first-order price cancels

Suppose first that $\liminf k\Psi_*>0$ and (5) holds. Set $v=\delta z$ with fixed $\delta>0$ sufficiently small. On each kept string the second sum of (7) is strictly positive because of the fixed zero endpoints. The last sum is nonnegative. On other strings use the positive total slack to obtain (7) for small $\delta$. Also (6) holds with strict margin on all incident edges except the tight ones. Every tight one is internal to a selected component and has zero difference of $v$.

On a tight edge $l\to l'$ the prices obey $p_{l'}\ge p_l$. In fact [BandMinima (4)–(5)](BandMinima.md) gives an **increase** in $\Psi$ by at least $c/k$ on both $P$ and $Z$ steps. Thus $p$ itself is a permitted weak correction. First add a small positive multiple of $p$ to $v$ on $U$, keeping all strict margins. This makes $\sum_U p_{ij}v_{ij}$ strictly positive since $\max_U|p_{ij}|=1$. Next add a still smaller positive multiple of the row number $j$ on $U$. Every tight edge increases that number by one, giving (6) everywhere. Both perturbations can be taken small enough to keep (7) strictly on each string and to retain the support. Now (8) contradicts optimality. This proves (5), and proves (4) in this case by choosing one of the two signs of $z$.

### Very small prices

For (4) it remains to treat a subsequence with $k\Psi_*\to0$. No two vertices of $U$ are consecutive on a row, by the strictly negative $Q$ increment times $k$ in BandMinima (4)–(5). There is no incident tight $P,Z$ edge either, since its other vertex would be in $U$ with price larger or smaller by at least $c/k$. Every string is a singleton with all its transverse slacks bounded away from zero in (1).

Fix one such vertex. Use both signs of $BA\delta D$ for a **common** direction $D=J+O(B)\bar J$ perpendicular to one incident $Q$ edge. Choose that edge with zero limiting slack if just one has zero slack. The direction exists by (2). If the other edge has positive limiting slack, it accepts both signs for sufficiently small fixed $\delta>0$ by (2). If both slacks vanish, then (4) implies $g_{ij}=0$ at this vertex. Hence the other edge has scalar product $o(B)$ with $D$, by subtraction in (2). The positive square makes it strictly feasible for either sign. The perpendicular edge also gains strictly. Take $\delta$ sufficiently small for all transverse edges.

For completeness, one sign gains at least $c\delta^2 B^2$ in score, even in the presence of the permitted error. In unit coordinates the segment has half-length comparable to $\delta B/\ell$. Along this segment the second derivative in its unit direction of the score of a single moving point is at least $c n$. Indeed a fixed positive proportion of the grid lies at a fixed positive distance from the line containing the segment. This follows by uniform distribution of the grid and compactness of the lines meeting the square, or by a strip area bound. The actual points are within $O(B/\ell)$ of the grid in the matching, so those terms give the lower bound by the Hessian of the norm. Add the two Taylor inequalities and use $n/\ell^2\asymp1$. This contradicts optimality with either trace, completing the proof. $\square$

## 3. The matrix and the number of independent changes

At the limiting law the conclusions for the different subsets hold **simultaneously**. In particular for every $U$ the row span of (3), on the selected component coordinates, contains a coordinate vector. Otherwise for each coordinate some element of the kernel would be nonzero there. A finite union of proper subspaces cannot cover the kernel, contradicting (4). Remove the corresponding component. Repeat on the remaining vertices, forming new strings after every removal. Extend the resulting linear forms back to the original space by using the same sums over their indicated intervals. This proves the following.

**Corollary 2.** If there are $b$ components there are $b$ linearly independent first variations of the form (3), each on an interval of fractional entries whose $Q$ slacks including the ends are $o(B^2)$ in enlarged squared lengths. They can be selected on intervals which within each row are nested or disjoint. In particular for each collection of components there is a matching into distinct such intervals, each meeting the component it is assigned.

Indeed at the next step restriction to the remaining coordinates kills the coordinate vectors already obtained, so the full span contains a new independent direction. All new strings are subintervals of the previous strings, with the possibility of using a string that formerly failed the slack test after it becomes shorter. Finally select a basis of the forms and use a nonzero term of the determinant. Apply the same argument starting from an arbitrary collection for the last assertion. This argument does not presume that the original rows of the matrix before removal have full rank.

One interpretation involves actual chord lengths. Set $d_H=b'-a+2$ for an interval $H=[a,b']$ on a row, and let $L_H$ be the distance in the enlarged square from vertex $a-1$ to vertex $b'+1$ on that row. For intervals with the stated slack condition the limit
$$
 \lim\frac{d_H^2\sigma^2-L_H^2}{B^2 A^2|J|^2}
          =d_H\sum_{i=a-1}^{b'}(u_{i+1}-u_i)^2
                                     -(u_{b'+1}-u_{a-1})^2       \tag{9}
$$
follows from the sum of squared differences of the edge vectors. Indeed $E_i-E_l=BA J[(u_{i+1}-u_i)-(u_{l+1}-u_l)]+o(B)$ by the short labels and the vanishing conjugate mass there. The error from using $d_H\sigma^2$ in place of $\sum |E_i|^2$ is $o(B^2)$.

For a fixed choice of the components and binary entries, there is a selection of at most $b$ such limiting chord quantities determining all the levels locally, with a nonsingular Jacobian. To see this use the same removal order. The differential of (9), divided by $2d_H$, restricts to (3) on the remaining components because both end vertices are fixed on that space. Thus the preceding span argument and basis selection apply. Globally there are at most $2^b$ nonsingular solutions per such specification and vector of quantities, by the degree bound for isolated nonsingular roots of $b$ quadratic equations. Alternatively, uniform finiteness without the explicit bound follows from semialgebraic uniform finiteness and the inverse function theorem. This assertion allows separate selections of intervals from a finite list. It does not say that the chord quantities themselves form a finite list.

## 4. Signed comparisons within a row

This part also permits vertices which are **not** fractional. For each vertex of a row let
$$
 q_i^+=\min_{\rm outgoing} r_E,\qquad
 q_i^-=\min_{\rm incoming} r_E
$$
on its incident $P,Z$ edges only. Call a vertex fixed on this row when $q_i^+=q_i^-=0$. Take any nonempty interval $I=[a,b]$ of vertices containing no fixed vertex. A vertex with $q_i^+,q_i^->0$ will be called free on the row. Thus even on a row with many tight edges, intervening vertices may have one available sign. In row formulas omit $j$.

**Theorem 3.** There is at most one free vertex in $I$, with no price hypothesis. If $k\Psi_C\to+\infty$, then for every nonzero $v$ supported on $I$ satisfying
$$
             -q_i^-\le v_i\le q_i^+,\qquad
                              \sum_{i\in I} v_i\ge0 ,
$$
one has
$$
       \sum_{i=a-1}^b s_i+\sum_{i=a-1}^b(v_{i+1}-v_i)^2
                                       +2\sum_{i=a}^b g_i v_i\le0 ,
                 \qquad v_{a-1}=v_{b+1}=0.                       \tag{10}
$$
In particular for distinct $i,l\in I$ with $q_i^+q_l^->0$,
$$
        g_l-g_i\ \ge\ (2+\mathbf1_{|i-l|=1})
                              \min(q_i^+,q_l^-)>0 .              \tag{11}
$$
The same inequality (11) for $i<l$ holds without the active price assumption if $\max_{I}k|\Psi_{I_{ij}}|$ stays bounded. The subscripts $i,l$ here order vertices along $Q$.

**Proof.** If $i,l$ are both free, normalize the price vector on the two vertices by its maximal absolute entry. That entry is at least $c/k$ by the strictly negative $Q$ increment. Extract the normalized price limit $p\ne0$. Choose a nonzero vector supported on this pair and orthogonal to $p$, with sign giving $\sum g_i v_i\ge0$. Take it small enough for the free bounds. The quadratic in (7) is strictly positive on this vector, taking the entire interval $I$ as one string. Tilt slightly toward $p$ to get strictly positive normalized price gain. Give **every** other vertex of $I$ a sufficiently small nonzero displacement in an allowed sign, choosing amplitudes strictly inside the bounds. Perturb the two free entries off zero if necessary. All prices on $I$ divided by the normalization stay bounded by BandMinima (5), so the gain and strict inequality persist. Every incident edge now satisfies (6), since no $P,Z$ edge connects two vertices of the same row. Equations (7)–(8) give the contradiction.

For (10), a violation gives (7) on the entire interval. Some $v_i$ is strictly positive. Thus there is a vector in the **interior** of the box with strictly positive sum, by taking sufficiently small absolute values in every coordinate except this one. Take a small convex combination toward it, avoiding zero entries. This preserves (7) and gives strictly positive total movement. Again (6) holds everywhere on the incident edges, and (8) is strictly profitable since the prices divided by $\Psi_C$ tend to one. To get (11) use $v_i=-v_l=\min(q_i^+,q_l^-)$, all other coordinates zero. For the last assertion of the theorem, this same vector at $i<l$ gives gain at least a fixed positive multiple of $1/k$ inside (8), by BandMinima (5). If (11) fails, (7) holds strictly and a small perturbation into the box interior, with all entries nonzero, preserves the gain using the assumed bound. $\square$

**Corollary 4.** At an active price the row vector on $I$ maximizes its own **energy** under the box constraints and the condition that its sum must not decrease. The energy is the sum of squared consecutive differences, including the two end edges and holding the neighboring entries fixed. If there is a positive allowance anywhere on $I$, all its indicated $Q$ slacks vanish in the limit. Any other vector with no smaller sum and the same energy has at most one entry off the box endpoints, and if its sum is strictly larger, all its entries are endpoints.

Indeed (10) gives the energy assertion and taking arbitrarily small positive moves in a single allowed coordinate gives the slack assertion. The energy is strictly convex since both neighbors are fixed. Hence every maximizing vector is a vertex of the box intersected with the sum half-space, as claimed. Equality at an alternative vertex is not excluded by (10).

In particular a finite list of tests for (10) only needs the box vertices with nonnegative total move and the intersections of its edges with the hyperplane of zero total move. One must check also the zero vector by continuity when a positive allowance exists. If no positive allowance exists the nonzero test is empty.

## 5. Scope and checks

The no-motion tests use unchanged separation, so no estimate of the speed of a branch is needed. The tests concern all global competitors at either optimal score, even when there are switches at that score. They still permit different sets of tight rows and different chord quantities as the spacing increases. In particular they do not bound the measure of all continuously attained losses in the band.

~~~sh
python3 -B scripts/peak_paths/joint_rows.py
~~~
The [regression](../../scripts/peak_paths/joint_rows.py) uses integer arithmetic for 4,500 balances and chord identities, 168,000 signed exchanges, 23,653 integer points in cut boxes and 4,268 candidates for their maxima. A separate rational check tests 1,200 synthetic systems of strings. Of 548 successful removals, 37 have a rank deficit at some step before use of the shorter intervals. These checks concern the identities and the rank implication. They do not certify any candidate as an actual optimizer.
