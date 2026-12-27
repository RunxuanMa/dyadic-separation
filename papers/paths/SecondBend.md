# A fourth-root cost after the first front reaches full height

We use the notation and hypotheses (1) of [BendingScore](BendingScore.md). The coordinate $t$ below is measured **inward** from the lower or upper side, with $0<t<T=1/(2\sqrt3)$, and the required separation is $1/\ell$. The scaled compression is $E_m=2(m-\ell)/g^2$.

**Theorem.** There are absolute $c,C,\delta_0>0$ such that for every fixed $0<\delta<\delta_0$ and $E_m\to1+\delta$,
$$
 C_0+C_1+c\delta^{1/4}\ \le\ \liminf D_m
        \ \le\ \limsup D_m\ \le\ C_0+C_1+C\delta^{1/4}.             \tag{1}
$$
The constants $C_0,C_1$ and normalization $D_m$ are as in BendingScore. The lower bound on loss holds for arbitrary competing packings. The upper bound comes from a deformation with two stages. At $E_m\to1$ we have $D_m\to C_0+C_1$ even on approach from above.

For each fixed large grid, put $\Delta=g-\sigma$, and let $\sigma_c$ be the small solution of $2\sigma_c-\sigma_c^2=(g-\sigma_c)^2$. At $\ell=m-\sigma_c$ the single front of BendingScore §6 has reached its full height. **It belongs to the closure of configurations with strictly larger separation**, even before any deletion. This also holds after *any* prescribed deletions. Thus this particular critical configuration cannot witness a true right drop. If it were a global maximizer there, the value would be continuous at that spacing.

The mechanism for the fourth root is geometric. Almost full steps on a few rows force early rows to have heights near zero or one apart from a short interval. In that interval a further rise from left to right consumes a positive part of the available change along the rightward diagonals. We bound the number of rows with such a rise through either of two specified height intervals. On many remaining rows only the small tails can supply additional squared variation. The finite construction in §5 shows why those tails are needed twice, with different sizes.

## 1. Paths between full-width rows

We give details allowing exceptions on many lattice edges. Use any fixed compact subband of $0<t<T$, slightly enlarged for the estimates. Fill as in [BendingScore §2](BendingScore.md), use the integer grid of full-width rows $(i,j)$ with step $1/m$ in both coordinates and suppress additive offsets of at most $1/m$ in the times. A vertical step is the two-step comparison to the next full-width row. An upward step to the right transports $P=V+U/s$, one to the left transports $Q=V-U/s$, and a vertical step transports $V$. For each, transport means nondecrease up to a nonnegative error. By (5) of BendingScore the total error, plus the sum over rows of $u_j=\sup_i |U_{ij}|$, is $O(m^{1-\gamma})$. One may include any fixed finite number of bands and reflected comparisons. When following a path backwards use the reversed inequality.

Assign to each row the total errors of all three tests from it and $u_j$. We can restrict starting rows by all of the following tests while deleting $o(m)$ rows. Throughout, a regular row also satisfies (4) and the uniform range bounds there, has no exception and passes the retention tests of (8) there.

1. For every integer $L\ge1$ the mass of the rows within $L$ is at most $\eta_m L$, where $\eta_m=m^{-\gamma/3}$. This follows by covering the failing row indices by triples of greedily selected disjoint intervals of failure.
2. At distances $0,1,3,7,\ldots,2^j-1,\ldots$ before and after the row, up to the end of the bands, $u$ is at most $\eta_m$. Indeed each shift costs $O(m^{1-\gamma}/\eta_m)$ rows and there are $O(\log m)$ shifts.

**A family of paths.** From a prescribed vertex on such a row and in either time direction, use vertical steps and diagonal steps with a chosen horizontal sign. Over $H=2^j-1$ rows take consecutive blocks of lengths $1,2,4,\ldots,2^{j-1}$. In a given block use diagonal steps throughout if its bit in an integer $b\in[0,H]$ is one, otherwise vertical steps. The final horizontal change is $\pm b$. We may append vertical steps up to length $h\in[H,2H+1]$. Assume the paths stay in the column range and the terminal row has $u=o(1)$.

For $b$ uniform in any subinterval of $\{0,\ldots,H\}$ of size at least $c h$ with $c>0$ fixed, the probability of using any vertex at row distance $l$ is $O_c(1/(1+l))$. For the uniform whole set the preceding bits are independent and give a uniform offset on all integers up to the sum of their block lengths. Restriction costs a bounded factor. The same holds in the appended segment. By the first test, summing the expected errors in dyadic distance bands costs $O_c(\eta_m\log m)$. At block endpoints the cost of changing projection is $O(\eta_m)$ by the second test, except at the final vertex where we use the specified bound. Thus all except a vanishing fraction of choices transport $V$ between the endpoints with error $o(1)$, uniformly in the starting column and the length. In a bounded number of steps the same assertion holds directly by the first test, including the horizontal component at each row.

**Cone comparison on regular rows.** Consider two such rows at a positive limiting time distance, and vertices on them with limiting horizontal separation strictly less than that distance. The later height is at least the earlier height up to $o(1)$. In the upper half alone use the reversed coordinates as usual. Across the middle use original upward coordinates, for two vertices lying on the same side of the vertical midline at a fixed distance from it. For this last assertion we can take the two rows regular using also the reflected physical tests on the corresponding bands.

Here is a direct proof. Use paths of the preceding paragraph from the two ends, inwards in time, with $H\asymp m$ sufficiently small compared with all the fixed margins, using the same $b$, say $H/4<b<H/2$. Choose horizontal signs pointing in from the nearest end of the column range. For two vertices on the same side use the same sign. If the signs differ and the columns are close to the middle, one may choose a common sign. In the remaining opposite-sign case the order of the columns is unchanged. The two new endpoints have a time margin for a middle path consisting of diagonal steps with one sign and vertical steps.

For clarity, when the two offsets have the same sign the middle paths may all be translations of a single path. Use a consecutive diagonal run for the required change, choosing its starting row in the spare time so both projection changes have $u=o(1)$, possible by (5) of BendingScore. All paths are disjoint in the middle as $b$ varies. When the offsets differ, put the diagonal run at the start of the middle path. Its ending row varies by two as $b$ increases by one. All but $o(m)$ choices have $u=o(1)$ there. In the diagonal run a fixed edge selects at most one $b$ by the starting column, and in the vertical part by the ending column. In either case the mean error tends to zero. If a run has zero length no switch is needed. In a comparison across the middle the two offsets have the same sign, and one works in a rectangle of columns away from the vertical midline. On this rectangle (14) of RowBending for the straight steps still holds across the middle, with the sum of errors $O(m^{1-\gamma})$ by the same disk and squared estimates. Across the middle strip we avoid all vertical steps as follows.

In the across-middle case, choose a time strip of small fixed thickness about $T$ where no projection change will be made. Traverse it along a rightward diagonal, keeping a fixed horizontal clearance from the midline. If the columns are on the right, one may instead take a leftward diagonal. Choose its length and both surrounding strips so small that the available strict margin in time absorbs twice this length. The initial or final column near the outside wall can be moved a fixed amount inwards by the common choice of $b$. Use thickness much smaller than $H/m$. To join the endpoints outside the strip, one can use a constant-speed straight interpolation with speed strictly less than one between the two inward endpoints, replacing the middle of the interpolation by the short diagonal run and making an $O(\text{thickness})$ correction to its endpoint positions. The two remaining sections still have strict speed margins and lie in the allowed column rectangle. Choose the beginning and end of the middle run in small fixed open buffers outside $T$ with $u=o(1)$. Use rounded integer columns, with the exact step count as the shift in the middle run. In each of the two remaining sections use a vertical and diagonal path as in the common-offset case. The entire path translates with $b$. This uses only straight comparisons across the middle. The full-width row parity agrees across the middle since the same original parity $e$ is used. This proves the comparison.

We can always impose these tests on any fixed finite list of bands and buffers. For statements on open cones take a countable exhaustion by compact subsets, imposing successively more tests by diagonal selection. In the reverse half the vertical comparison reverses sign after subtracting the height from the constant, and the roles of the two diagonal projections interchange upon reversing the direction of travel. If the two fillings differ on a disk, transitions on entering or leaving the disk still cost only a bounded amount each. The actual central disk can be taken sufficiently small for all the across-middle comparisons just described. Displacements and the matching labels on common regions agree off the union of the exceptions. The same proof compares prescribed regular vertices to typical vertices on another row with fixed strict margins. In particular a limiting vertex of height at least $a$ forces the limiting section to have height at least $a$ almost everywhere in its open forward cone. A vertex of height at most $a$ gives the opposite bound in its open backward cone. These conclusions follow by taking subsequences of putative violating regular vertices in compact subsets and using convergence in measure. They apply to either end of a large step, whose two columns have the same limit.


## 2. Near equality and three rows

Fix $E=1+\delta$ and use a subsequence on which the scaled loss tends to $C_0+C_1+\lambda$ with finite $\lambda$. Here $\lambda>0$ by Theorem 1 of BendingScore. It suffices to treat sufficiently small fixed $\lambda$. Constants below are independent of $\lambda,\delta$ unless otherwise stated. First let $m\to\infty$ for fixed parameters.

In either half put $M(t)=\int v$, $M_r(t)=\int_r^{1-r}v$ as in BendingScore. By (10)–(13) there,
$$
 t\le M(t)\le t+C\lambda\qquad (0<t\le .281),                      \tag{2}
$$
at continuity times. Indeed $M(t)-t$ is nonnegative and nondecreasing, and $w(0,t)$ has a positive lower bound on $[.281,.285]$. Moreover the integral of
$$
              w_x(r,t)\big(M_r(t)-(t-r)_+\big)                    \tag{3}
$$
over the full range of $r,t$ is at most $\lambda/s$. It is nonnegative everywhere up to null sets.

In any prescribed interval of positive fixed length inside $(0,.281)$ one can select a regular row with a horizontal step of clipped heights spanning
$$
                     [K\lambda^2,\ 1-K\lambda^2]                   \tag{4}
$$
for some fixed $K$ depending only on the interval. Here and below regularity may include all tests of §1. To prove this let $h_i=(|p_{i+1}-p_i|-\mu)_+$ as in (9) of BendingScore. Take continuity endpoints in the interval. By (4), (8), (9) there, (2) here, and Cauchy–Schwarz for the norm error, some retained regular row satisfies
$$
                \sum h_i\le 1+C\lambda,\qquad
                \sum h_i^2\ge1-o_\mu(1)-o_m(1).
$$
More explicitly, first discard a small fixed fraction of rows where the squared truncation error exceeds a fixed small multiple of $\lambda^2$, taking $\mu$ sufficiently small. To preserve the $O(\lambda)$ bound on the excess of the sum, discard at most a $\lambda$ fraction for that test. On every remaining row the sum of the truncated lengths is at least $1-O(\lambda^2)-o_m(1)$. Averaging gives the claimed upper bound and squared lower bound $1-O(\lambda^2)$. The largest term $H$ is at least $1-O(\lambda)$ by dividing the squared sum by the sum. The sum of the other terms is $O(\lambda)$ so their squared sum is $O(\lambda^2)$. Hence $H\ge1-O(\lambda^2)$, as required.

We also need a frequency version. In any such interval with continuity endpoints the upper limit of the number of regular rows having **no** step spanning $[a,1-a]$, divided by $m$, is at most $C\lambda/\sqrt a$ for each fixed $0<a\le1/4$. In fact a row with $H\le1-a$ and squared sum at least $1-o_\mu(1)$ has sum at least $1+c\sqrt a-o_\mu(1)$. For $H\le1/2$ use the quotient bound. Otherwise use $H+\sqrt{(1-o_\mu(1)-H^2)_+}$ and minimize over $[1/2,1-a]$ by concavity for sufficiently small errors. In this argument discard a fraction tending to zero with $\mu$ using (9), use the ordinary lower bound on the sum on all remaining rows, apply (8) and send $\mu$ to zero. This proves the frequency estimate. In §4 only one fixed $a$ will be needed.

Select such steps on a lower row at $t_1\in(.270,.272)$, on an upper row at reversed time $t_2\in(.003,.005)$ and on a lower row at $t_0\in(.003,.005)$. Use a common constant in (4). Extract their limiting positions $x_i$ and times, allowing the closed endpoints of these intervals. Each satisfies
$$
               \min(x_i,1-x_i)\le t_i+C\lambda^{1/3}.             \tag{5}
$$
Indeed if the excess on the left over $t_i$ is $d>0$, use $d'=\min(d,.001)$. In the time range from $t_i+d'/8$ to $t_i+d'/4$ and for $t<r<t+d'/4$ the forward cone of the high endpoint gives a contribution at least $c d'$ to $M_r(t)$. Here $r\le .274$, so $w_x$ is bounded below by a fixed positive number on the required compact ranges. The integral of (3) is at least $c(d')^3$. This proves (5).

Reflect horizontally to have $x_1$ on the left. Then $x_2$ must be on the right. If it were on the left, the horizontal separation would be at most $.272+O(\lambda^{1/3})$ and the time difference at least $2T-.272-.005>.300$. Apply the across-middle comparison in §1 to the high endpoint at $t_1$ and the endpoint of high reversed height at $t_2$. The latter has original height at most $K\lambda^2+o(1)$. This is impossible.

We next locate $x_1$ from below. On lower times $0<t\le .019$ the upper high endpoint forces $v\le K\lambda^2$ for $x\ge .51$, by the same-side comparison since $2T-.019-.005>.55$. The low endpoint at $t_1$ forces the same bound whenever $|x-x_1|<t_1-t$. The latter interval **must reach** $.51$ for all these times. We justify this separately, since (5) alone is one-sided.

First exclude $x_1<t_1-.005$ for all sufficiently small $\lambda$. Otherwise take a sequence $\lambda\downarrow0$. The monotone cone limits $v$ have strongly convergent subsequences on compact bands by the bounded monotone variations along the two diagonal directions (or by the same translation argument as in BendingScore §2). At the limit (2), (3) and (11) of BendingScore give $v(x,t)=A_1\mathbf1_{x<t}+A_2\mathbf1_{x>1-t}$, with $A_1+A_2=1$, as in BendingScore §5, throughout the lower half. The forward cone at $x_1$ forces $A_1=1$ since $x_1$ is on the left. The backward cone would then force zero on an open part of the occupied left interval. This proves the fixed bound. In fact this argument gives $x_1=t_1+o_{\lambda\to0}(1)$. Thus $x_1+t_1-.019>.51$ and the two low regions above overlap. Only the fixed bound is needed.

Consequently on $0<t\le .019$ we have
$$
               v(x,t)\le K\lambda^2\quad (x>t+C\lambda^{1/3}) .    \tag{6}
$$
The corresponding bound on actual regular rows holds with any fixed increase in the coefficient of $\lambda^{1/3}$ and of $K$ on compact time bands. This follows directly from the strict cones of the selected vertices using §1. In applying the upper cone use a fixed small overlap about $.51$, on the right of $1/2$. Extracting a violating sequence would contradict the strict comparison. In particular $x_0$ is on the left by (5) and these cones.

For $x_0$ we need the lower bound $x_0\ge t_0-O(\lambda^{1/3})$. In (6) choose any continuity time $u$ between $t_0-.001$ and $t_0-.0009$. The interval in $[0,u]$ cut out by $|x-x_0|<t_0-u$ has length at least $\min((t_0-x_0)_+,.0009)$, since $x_0\ge0$. It has height at most $K\lambda^2$ by the low endpoint. By (6) and $M(u)\ge u$ its length is $O(\lambda^{1/3})$, as claimed. Propagate the high endpoint forward from $t_0$. Since $x_0\le .005+O(\lambda^{1/3})$, for $.011\le t\le .019$ the propagation reaches zero. We obtain on **every regular row** of this band, writing $D=C_2\lambda^{1/3}$ and $\eta=K_2\lambda^2$ with fixed sufficiently large constants,
$$
       V_i\ge1-\eta\quad(x\le t-D),\qquad
       V_i\le\eta\quad(x\ge t+D).                                 \tag{7}
$$
Regularity can be taken on a slightly larger band as needed. Constants can be increased once to ensure the strict cone margins in (7) also for rows approaching the indicated endpoints.


## 3. Rising steps inside the moving interval

Use the band $I=[.011,.019]$ and a smaller interval $J\subset[.013,.017]$ of length at least $.003$ with continuity endpoints for $M$. Increase $K_2$ if needed. Use the nondecreasing function $\Phi$ with $\Phi(-\infty)=0$ and
$$
         \Phi'(z)=\frac1\eta\big(\mathbf1_{[2\eta,3\eta]}(z)
                         +\mathbf1_{[1-3\eta,1-2\eta]}(z)\big).
$$
The two bands suffice since we will compare every undesired rise with an endpoint of a main step. Along rightward diagonals put
$$
          B_{ij}=(\Phi(P_{i+1,j+1})-\Phi(P_{ij}))_+ .
$$
Choose regular rows near the two ends of $I$, still bounding $J$ with a fixed buffer. For example use rows within $.0002$ of the endpoints on the inside. Then between those two rows
$$
                       \sum B_{ij}\le C Dm+o(m).                  \tag{8}
$$
Indeed the negative parts before taking the positive part sum to $o(m)$ by (5) of BendingScore and fixed $\eta$. On every regular row of $I$ we have
$$
        \sum_i \Phi(P_{ij})=2mt+O(Dm+1),\qquad
        \Phi(P_{0j})=2,\qquad\Phi(P_{mj})=0
$$
by (7) and the small horizontal component. When summing the signed changes, at each time step subtract $\Phi(P_{0,j+1})$ and add $\Phi(P_{m,j})$ to the change of the row sum. This cancels the growth $2mt$ up to $o(m)$ from irregular rows. This proves (8).

On a regular row of $J$ call a pair $i<i+r$ a rise if either
$$
 \begin{array}{ll}
             V_i\le\eta,      &V_{i+r}\ge4\eta,\\
 \text{or}\quad V_i\le1-4\eta,&V_{i+r}\ge1-\eta .
 \end{array}                                                        \tag{9}
$$
Both columns must belong to $[t-D,t+D]$ in normalized coordinates. We claim there are at most $C Dm+o(m)$ rows with a rise, with an absolute $C$ after fixing the numerical bands. We take $\lambda$ so small that all row intervals up to radius $2Dm$ about $J$ are well inside the summation range of (8).

For a pair on row $j$ with large integer $r$, choose an integer $h$ between $.37r$ and $.40r$ with $u_{j-h}+u_{j+h}=o(1)$. The first test in §1 gives this by averaging. The largest $H=2^l-1\le h$ satisfies $H\ge(h-1)/2$. Take all integers $b$ with
$$
       .08r\le b\le .15r,\qquad
       .08r\le b'=r-2h-b\le .15r .
$$
There are at least $c r$ choices and both offsets are at most $H$ for all sufficiently large $r$. From $(i,j)$ travel backwards in time with horizontal change $b$ to $(i+b,j-h)$, and from $(i+r,j)$ forwards with horizontal change $-b'$ to $(i+r-b',j+h)$ using the paths of §1. All but a vanishing fraction of choices transport the corresponding inequalities with $o(1)$ error. The endpoints are joined by $2h$ consecutive upward right steps, and these joining paths for different $b$ are disjoint. Since the endpoint projections differ from the vertical heights by $o(1)$, (9) forces a rise of at least one in $\Phi(P)$ on each such path for large $m$. Thus there is mass at least $c r$ of the $B_{ij}$ in the row interval $[j-r,j+r]$. For the bounded remaining $r$ take the upward right path starting at the low point with $r$ steps and the vertical path from the high point of the same length. They meet, and the first test in §1 again gives mass at least one there. This proof is uniform even for pairs selected after seeing the rows.

Choose one such interval for each row with a rise. Greedily select disjoint intervals in decreasing order of radius. Their triples cover all the selected rows, and the sum of their radii is bounded by a constant times (8). This proves the claim. It controls a rise spread over arbitrarily many small increments, which would not follow by counting large edges.

## 4. The lower bound on loss

Take $K_2$ so large that the frequency estimate of §2 at $a=\eta$ costs less than $|J|/8$ in the normalized row count. For all sufficiently small $\lambda$ the cost of §3 is also below $|J|/8$. Thus on at least $|J|m/2$ regular rows in $J$ there is a step spanning $[\eta,1-\eta]$ and there is no rise (9). The step must descend. Every site up to and including its left endpoint then has height at least $1-4\eta$, and every site from its right endpoint onward has height at most $4\eta$, by comparing each with the appropriate endpoint in (9).

In (8) of BendingScore use the clipped weight with derivative one on $[0,4\eta]\cup[1-4\eta,1]$ and zero elsewhere. Its entire range has length $8\eta$. Consequently, for fixed $\mu>0$, the sum over these rows of $(|p_{i+1}-p_i|-\mu)_+^2$ **apart from the main step** is at most
$$
                            32\eta^2 m+o(m).
$$
Indeed every such difference has clipped size at most $4\eta$ and is entirely within one tail. The clipped main step contributes at most one per row. Apply (4), (9) of BendingScore and then send $\mu\downarrow0$, keeping $\lambda$ fixed. This gives
$$
              \frac{|J|}{2}\,\delta\le32\eta^2=32K_2^2\lambda^4 .
$$
The constant here is absolute even though the rate at which the row errors vanish may depend on the exponents in the hypotheses. This proves the first inequality of (1). For losses having no finite limiting subsequence the lower bound is immediate.

## 5. Two small bends and an exact extension

We now give the construction, allowing the excess over the full-height spacing to tend to zero at **fixed** large grid size. Set
$$
  H(v)=1-\sqrt{1-v^2},\quad \Delta=g-\sigma,\qquad
  \rho=\sqrt{\frac{2\sigma-\sigma^2}{\Delta^2}-1},
   \qquad 0\le\rho\le1/100 .
$$
Thus $\sigma=H(\Delta\sqrt{1+\rho^2})$. Take $m$ sufficiently large and $g$ sufficiently small. Use $b=.135$, $w_m=m^{-1/2}$ and physical coordinates as in BendingScore §6. The following intervals specify a height factor $p$ from left to right in the lower half.

* For $0\le t\le b$, take $p=1$ on $x\le t+w_m$, and $p=\rho$ on $|x-.29|\le t+w_m$. Take $p=0$ elsewhere.
* For $b<t\le k/(4m)$ take $p=1$ on $x\le t+w_m$, and $p=2\sqrt\rho$ on $|x-.52|\le t-b+w_m$. Between the two intervals take $p=2\rho$, and to the right take $p=0$.

Give each vertex the vertical displacement $\Delta p$. Start the horizontal displacement at zero. At a transition from $p$ to $p'$ subtract $H(\Delta|p-p'|)$, stopping the cumulative subtraction at $\sigma$. In the upper half use the central reversal of BendingScore §6, i.e. evaluate the formula at $1-x,(k-j)/(2m)$ and subtract the resulting pair from $(-\sigma,\Delta)$. All computations are on the original labels.

**Widths and steps.** Each row contains all four indicated intervals for large $m$. Indeed $2b<.29$, $2T-b<.52$ and $.52+2T-b<1$. The initial widths dominate a mesh step. The last horizontal displacement is $-\sigma$ in both stages. In the first the available decrease is
$$
                H(\Delta)+2H(\rho\Delta)\ge\sigma ,
$$
using $\sigma-H(\Delta)\le .6\rho^2\Delta^2$ for small $\Delta$. In the second it is
$$
 H((1-2\rho)\Delta)+H((2\sqrt\rho-2\rho)\Delta)
                       +H(2\sqrt\rho\Delta)\ge\sigma .
$$
Indeed the first term is at least $H(\Delta)-2.1\rho\Delta^2$ by differentiation, and the last two together are at least $(2(.9)^2+2)\rho\Delta^2$ by $H(v)\ge v^2/2$. Each horizontal edge therefore has length at least one and all sites fit between the walls.

On each upward diagonal in a stage the height stays constant with identical horizontal displacement or increases. In fact the main plateau and the small island expand at speed one. In the second stage the intervening plateau is bounded by these two expanding intervals. At the transition between stages the old island ends before $.29+b+w_m$ and the new island starts near $.52$, so the old island either joins the main plateau or at least doubles its height. The first zero gap enters the main or the intervening plateau. The right zero interval may persist with the same horizontal displacement. These statements follow with a fixed margin for the transition for large $m$.

For a step gaining the main height from a lower value the vertical gain is at least $.8\Delta$ and the horizontal change is at most $\sigma=O(\Delta^2)$. For the other increasing steps all horizontal displacements in question are within $3\rho\Delta^2$ of $-\sigma$, by the bounds on the first subtraction. For $\rho>0$ the smallest positive height change here is at least $\rho\Delta$. Hence the projection on the upward step increases for small $\Delta$, uniformly down to $\rho=0$, where the horizontal displacements agree on all low intervals.

Across the middle, the lower main plateau and the upper reversed main plateau face constant regions of matching displacement. This follows from $.52+2T-b<1$, with a fixed margin for the adjacent row. All remaining transitions have vertical increase at least $(1-4\sqrt\rho)\Delta$. All remaining pairs have reference distance at least $\sqrt3$. This proves separation for both parities, including when $k$ is odd.

**Score and the trace.** At $\rho=0$ this deformation is exactly the single front at $\sigma_c$ on the same labels. For fixed large $m,k$, take $\sigma\downarrow\sigma_c$ from above. Each position after scaling by $1/(m-\sigma)$ converges to its position there, by the explicit capped subtractions. Each separation requirement is strictly larger than $1/(m-\sigma_c)$. This proves the assertion about the right trace.

Under (1) of BendingScore with $E_m\to1+\delta$, one has $\rho\to\sqrt\delta$. For sufficiently small fixed $\delta$ the construction applies. In the limit its height profile differs from the full-height single front by at most $2\delta^{1/4}$ almost everywhere. Apply BendingScore §6 to the highest-potential selection. Formula (10) there holds with equality and gives the last bound in (1). When $E_m\to1$ and $\sigma\ge\sigma_c$ the same argument has $\rho\to0$, giving $D_m\to C_0+C_1$. For $\sigma<\sigma_c$ use the single front itself. Both cases use the lower bound of BendingScore, whose proof for arbitrary packings is independent of this note. This completes the proofs. $\square$

**Order of limits.** In (1) first hold $\delta$ fixed as $m$ grows. The estimate gives a fourth-root order as $\delta\downarrow0$ for the resulting upper and lower limits. Its constants do not give a Puiseux expansion at a fixed finite $n$, or imply that the selected fronts maximize the score exactly. The closure assertion is a separate finite geometric fact. A finite arithmetical check of the construction and indexing is in [second_bend.py](../../scripts/weighted_flux/second_bend.py). The bounds for all competitors are analytic.
