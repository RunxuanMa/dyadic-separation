# Horizontal contact work through the center of a complete mesh

We bound the horizontal part of the work even when the abscissas of **all** its significant contacts tend to the center. A horizontal segment either has contacts throughout a specified neighborhood, or its load is bounded by diagonal forces near a break. The latter forces can be counted by the number of column intervals visited by a force path.

## 1. Results

Use $s=\sqrt3$, $m=M/2$, $h_*=sk/2$, $n=\lceil(M+1)(k+1)/2\rceil$, $k|m-h_*|=O(1)$. At unit separation in the centered square of side $L$ put
$$
       a=(L-m)/2,\qquad D=ka,\qquad b=(L-h_*)/(2a).
$$
We consider global maximizers of the sum of the unordered pair distances. In the growing range
$$
                    D\to\infty,\qquad D=o(k^{1/6}),               \tag{1}
$$
we have $b\to1$. We use the matched axes of [TransverseWork](TransverseWork.md) (TW). Suppose there is a nonnegative equilibrium on contacts and active walls, with contact loads $l$ normalized by $\sum l=L$. Let $B_x,B_y$ be the total right and top reactions at this finite size. Write
$$
 X_{ij}=(mx,h_*y)+aW_{ij},\qquad W=(U,V),\quad x=i/M-1/2,\quad y=j/k-1/2 .
$$
Here the complete labels have one parity of $i+j$. Use $d$ for the actual unit vector along an oriented contact. Split the work of TW(9) into $\Omega_H,\Omega_D$ according to the **reference** direction, horizontal or either diagonal.

**Theorem 1.** Under (1), for every such choice of maximizers and equilibria,
$$
 \begin{aligned}
 \Omega_H=\frac a2\sum_H l|\Delta W|^2 &\le 2b B_y+o(1),\\
 \Omega_D=\frac a2\sum_D l|\Delta W|^2 &\ge 2B_x-o(1),\\
                       B_y D^2 &\gtrsim k^{1/4}.                  \tag{2}
 \end{aligned}
$$
The diagonal work is concentrated at the center in the limit. The last inequality is a positive lower bound on the liminf of the ratio along any sequence as above. In particular, if $D=O(k^{1/8})$ the case $B_y\to0$ is impossible. For $k^{1/8}=o(D)$, (2) alone still permits vanishing $B_y$.

**Corollary 2.** For $L\ge h_*$ and $0<c_0\le k(L-m)=o(k^{1/8})$, every maximizer eventually admits an instantaneous motion strictly increasing all contacts within the walls. On the sequence
$$
 M+sk=(1+s)(2+s)^j,\qquad n=(M+1)(k+1)/2
$$
there is an absolute $c>0$ such that for all sufficiently large $j$,
$$
             F_n \text{ is continuous on }
                 [T_n-c n^{-23/16},T_n].                         \tag{3}
$$
In particular any true jump of one of these populations, anywhere in the feasible interval, has capacity deficit $\mathcal P(1/t)-n\gtrsim n^{1/16}$, for $\mathcal P$ as in [FullCount](FullCount.md).

Indeed the linear alternative would give a nonnegative equilibrium as above. Bounded $D$ is covered by [CentralWork](CentralWork.md) and in the remaining range the last part of (2) contradicts $B_y\le1$. For the orbit use [DiagonalWork, Corollary 2](DiagonalWork.md), including its endpoint argument, to cover $\ell\le L\le h_*$ with $\ell=1/T_n=Mk/\sqrt{M^2+k^2}$. Beyond that, $k(h_*-m)\to1/(2s)$. A sequence of jumps with $T_n-t=o(n^{-23/16})$ would have $L-\ell=o(k^{-7/8})$, so the strict motion applies. Such a motion at a global maximizer gives configurations at strictly greater spacing converging to it, which precludes a right jump. Compactness gives left continuity. Failure of any uniform $c$ in (3) would give just such a sequence. Finally $\mathcal P(\ell)-n=O(1)$ and $\mathcal P'(L)\gtrsim k$ for $L\ge\ell$. This interval is still shrinking on the $t\sqrt n$ scale.

## 2. Input estimates and cuts

Use TW §§1–3 and [CentralRays](CentralRays.md) (CR), §§1–3. The bounded field, the score estimates TW(2)–(4), and the contact equations apply by (1). In particular
$$
    \Omega_H+\Omega_D=2B_x+2bB_y,\qquad B_x+B_y=1,\qquad B_x\ge1/4-o(1).
$$
The sum of loads on all contacts with abscissas in an interval of length $v$ is $O(1+kv)$ by the vertical cuts. The corresponding bound on diagonal loads in a height interval is $O((1+kv)B_y)$, since the absolute vertical component on these edges is bounded below. One can integrate the actual cut over the interval enlarged by a constant number of mesh steps. We use reference locations in these estimates.

Choose $D=o(R)$ with $R^6=o(k)$, and put
$$
 \xi=1/R,\qquad v_0=R^{-3/2},\qquad r=R/\sqrt k,\qquad
 T=kr,\qquad h=\lceil R^3\rceil .
$$
In particular $r=o(\xi^2)$ and $T/R^4\to\infty$. The horizontal work outside $|y|\le3r$ is $o(1)$. To see this, remove $O(\xi)$ strips at the vertical axis and sides and at the exceptional trace intercept of TW(7), using transversality as in CR §2. The cost is $O(D\xi)$. TW(7) and (10) cost $O(aD/r^2)=O((D/R)^2)$, and the top and bottom cost $O(D^3(v_0^2+k^{-2}v_0^{-6}))=o(1)$ by TW(8). These estimates use no comparison between $r$ and the cubic deviation of the curved boundary.

Call a horizontal move in $|y|\le3r$ marked if its midpoint satisfies
$$
  8\xi\le |x|\le 1/2-8\xi,\qquad \big||x|-x_c\big|\ge8\xi,\qquad
                      x_c=1/2-1/(2s).
$$
Only $O(D\xi)$ more work is lost. On either side of the axis take a dyadic interval $u\le|x|<2u$, $u=2^i\,8\xi$, $i\ge0$, containing marked midpoints. Enlarge on the same side to
$$
                      u/2\le|x|\le1/2-2\xi.
$$
In the band $|y|\le 5r$ write $s_j$ for the supremum of $|U-\operatorname{sgn}x|$ on this enlarged part of row $j$. There
$$
            \sum_j(s_j+\operatorname{var}_j U)\le C S_u,\qquad
                         S_u=R/u^2 .                               \tag{4}
$$
This is the proof of CR(7) with left margin $u/2$. In detail, the buffer $u/4\le|x|\le u/2$ has $|c|-|g|\gtrsim u$ in the notation of TW §1, since $r=o(\xi)$, and costs $O(D/u^2)$ in row mean errors by TW(2), with at most one axis row added by boundedness. The outer end costs $O(D+1/\xi)$ by the two zigzags of CR §2. The total negative variation costs $O(D)$, giving (4). Thus it is not necessary here that the left margin divided by $\xi$ tend to infinity.

At $3r\le |y|\le4r$ and abscissas in the enlargement with $\big||x|-x_c\big|\ge2\xi$, we have
$$
                 (\operatorname{sgn}y)V\le b+s_j/s+o(1).            \tag{5}
$$
Indeed the positive excess of $U+sV$ over $1+sb$ in the upper right is $O(D\xi+D/(k\xi^3))$ by the propagation at CR(8), and one reflects. This uses $|c|-|g|\gtrsim \xi$ in the slightly wider buffers and an intercept at least a constant times $\xi$ away from the exceptional point. All little-oh bounds here are uniform.

## 3. Moving through a small set of rows

Orient every contact of nonzero vertical component upwards in actual height and decompose $l|d_y|$ into paths of measure $\mathfrak p$ and mass $B_y$ as in TW §5. Each path takes one diagonal per row transition. A horizontal move preserves the row and strictly increases $V$. Write $N$ for the number of horizontal moves in $|y|\le5r$ and $H$ for the sum of increases of $V$ on the marked ones. Thus
$$
   \int N\,d\mathfrak p\le CD,\qquad
   \Omega_H=\tfrac12\int H\,d\mathfrak p+o(1).                     \tag{6}
$$
In fact $|d_y|=a|\Delta V|$ on horizontal contacts, and $|\Delta U|\le Ca|\Delta V|$ there. A horizontal contact with zero vertical component has zero work. On every upward diagonal lattice step of horizontal index sign $\epsilon$,
$$
                  s\Delta V\ge-\epsilon\Delta U-Ca,                \tag{7}
$$
by separation, with equality up to $O(a)$ on contacts. Along a horizontal lattice step to the right $\Delta U\ge-Ca$, with $|\Delta U|\le Ca$ if touching.

We need only paths with a mark. If $N>k\xi/100$, use (4) with $u=8\xi$ on each side. A portion staying in one enlargement has total absolute diagonal change of $V$ bounded by $C(R^3+aT)$, using (7) on the contacts and one diagonal per row. Thus horizontal increases on the portion sum to $O(R^3)$ by telescoping. There are at most $C(1+N/(k\xi))$ such portions needed to include all marks, since the diagonal travel is $O(T)=o(k\xi)$ and a departure and return takes travel of order $k\xi$. The integral of $H$ on these paths is $O(R^3D/(k\xi))=o(1)$.

For the other paths, assign each to the dyadic interval and side of its first mark. Throughout the band it stays within $o(\xi)+\xi/20$ horizontally of the mark, hence in the enlargement and away from the exceptional abscissas. By the cut bound applied to the abscissas of **all** its horizontal moves in the band,
$$
               \int_{\text{assigned to }u} N\,d\mathfrak p\le C D u . \tag{8}
$$
On $h<N\le k\xi/100$ the same diagonal estimate gives $H\le C S_u$. Their total contribution is bounded by
$$
                 C\sum_u S_u D u/h=O(D/R)=o(1).
$$

Put $\delta=(Ru)^{-2}$ for the assigned interval. A bad row has $s_j>\delta$ and an unsafe row belongs to some integer interval of band rows with more than $1/20$ bad. By (4) at most $C S_u/\delta=O(h)$ rows are bad. The number unsafe is also $O(h)$, by taking disjoint witnessing intervals greedily in decreasing length and tripling them. A safe row has $s_j\le\delta$. Since $T\gg h$, we can choose a safe cut above and one below at heights $3r<|y|<4r$, separately for each assignment. On the path between cuts include all horizontal moves on the two cut rows.

For $N\le h$, group the horizontal moves between cuts, including the unmarked ones there, as follows.

* On each consecutive stretch of unsafe rows containing moves, take one piece from the preceding safe row to the next safe row. Include the diagonal steps to and from these safe rows, but no horizontal move on them.
* Each horizontal move on a safe row forms a piece by itself.

The pieces occur in path order and have total row height at most twice the number of unsafe rows. The remaining gaps, including the two end gaps, are purely diagonal between safe rows.

For such a gap of height $q$ the net increase of $V$ is at least $-C\delta-Caq$. In fact we may order the required numbers of left and right steps afresh since (7) applies on all lattice steps. Place the minority run in the middle and split the majority run around it. With $p\ge q/2$ majority steps there are $p+1$ splits, and at most $2q/20$ of them can have a turn on a bad row, since the initial row is safe. At each turn and endpoint $U$ differs from the same constant by at most $\delta$. Sum (7) on at most three straight runs. The argument works also for any horizontal translate of this gap within the enlargement.

## 4. Pairing the paths

Introduce a second lattice path starting on the lower cut a large even multiple of $h$ columns **to the left** of the given path. It takes the same diagonal displacement as the first in each gap. It omits all horizontal moves. On pieces, between horizontal moves (and between the piece ends and those moves), reorder the diagonals of the first path left first, then right, leaving their endpoints fixed. Use the opposite signs on the second path. The relative displacement changes by at most twice the total piece height plus $2N$ columns. Thus we may keep the first path strictly to the right and within $C h$ columns of the second throughout. The construction uses only available sites. The index parity is preserved and all intermediate positions are within $O(T+h)+2N$ columns of the first mark. In particular (4)–(5) apply. Paths are used to sum inequalities. Reordered diagonals need not carry load.

On each pair of reordered runs put $D_i=U_i-U_i'$ for the difference between paths on the same row. On a straight part their combined increase of $sV$ is at least $-\epsilon\Delta D_i$ summed along the part, less $Ca$ per step. The sole possible turn is from $-1$ to $+1$, so the intermediate contribution is $2D_i\ge-Cah$ by horizontal comparison. At the two endpoints bound the costs by $|D_i|$. On safe rows this is at most $2\delta$. At an endpoint of a horizontal move $e$ of the first path, it is bounded by $E(e)$, the oscillation of $U$ on its row within $C_1 h$ columns of the move for a fixed large enough $C_1$. Each move occurs next to at most two such runs.

Add over the pieces and gaps, using (5) at the two cuts and the preceding gap bound on both paths. All horizontal increases of the first path are nonnegative and include those in $H$. There are $O(N+1)$ runs and gaps. We obtain
$$
 H\le4b+o(1)+C\left((\delta+ah)N+aT+
                       \sum_{\text{moves between cuts}} E(e)\right),        \tag{9}
$$
where $N\ge1$. In integral, $aT=o(1)$, $ahD=o(1)$, and $\sum_u\delta D u=O(D/R)$ by (8).

## 5. A broken row needs force from the neighboring rows

It remains to integrate the last term in (9). Each horizontal move has mass $l|d_y|\le Cal$. We use the whole band of §3, with no repetition across assignments. Split the tangential index $i$ into consecutive blocks $I$ of $h$ columns. Use fixed enlargements $I^+$ containing all the windows defining $E(e)$ for midpoints in $I$, with two columns to spare. Restrict to blocks used in (9), so the enlargements are contained in the regions of (4) with $u=8\xi$, on the relevant side. Put
$$
 \begin{aligned}
  V_I&=\sum_{\text{band rows}}\operatorname{var}_{I^+} U,\\
  F_I&=\max_{\text{band rows }j}
               \sum_{\substack{\text{diagonal contacts incident to}\\
                          \text{row }j\text{ in }I^+}} l .
 \end{aligned}
$$
Then
$$
      \sum_I V_I\le C R^3,\qquad
      \sum_I F_I\le C\big(1+(T+D)/h\big).                         \tag{10}
$$
For the first use bounded overlap and (4). For the second, each diagonal has vertical component bounded away from zero, and any path visits at most two incident diagonals at a particular row. Thus $F_I$ is at most a constant times the mass of paths visiting the enlarged block in the band or one extra step at either end. A path visits at most $C(1+(T+N)/h)$ such blocks by its total horizontal travel, proving (10). The maximizing rows in this argument may depend on $I$.

If a row has contacts on all horizontal edges in $I^+$ then $E(e)\le Cah$ there, costing $O(ahD)=o(1)$ in (9). Otherwise take an edge of that row in $I^+$ which is not a contact. Its load is zero. From there to any marked or unmarked move in the block on that row, sum horizontal equilibrium. There is no vertical-side reaction here, so the horizontal component of the load on the move is at most the total incident diagonal load on the intervening sites. Thus $l\le C F_I$. On these rows the integral cost in the block is at most $Cah F_I V_I$, counting at most $C h$ possible moves per row. It is also at most $Cah$ by the vertical cut bound and boundedness of $U$. The total is at most
$$
 \begin{aligned}
   Cah\sum_I\min(1,F_I V_I)
      &\le Cah\sqrt{\sum_I F_I\,\sum_I V_I}\\
      &\le C a h\sqrt{R^3(1+(T+D)/h)}
       =O\left(\frac D R \left(\frac{R^6}k\right)^{3/4}\right)=o(1).
 \end{aligned}
$$
This proves $\int H\,d\mathfrak p\le4b B_y+o(1)$ by (9) and the path exclusions. The first two bounds of (2) follow from (6) and total work.

## 6. The remaining diagonal work

We spell out the dependence on $B_y$. Put $v=R k^{-1/4}$, so $v^2=R r$. All but $o(1)$ diagonal work occurs at $|y|\le v$ and within $O(r)$ of the curved wedge boundaries and their reflections, up to discarding the strips $|y|\le 2\xi$ of cost $O(D\xi)$. Here and below a location restriction that leaves no sites just means that the entire corresponding work is $o(1)$.

Indeed use the proof of CR §2 with the present $r$. At abscissas and heights outside the strips of width $O(\xi)$ the transverse row estimate TW(6) gives $O(aD/r^2)=o(1)$ outside the $O(r)$ strips about the wedge boundaries. In the upper right, the down-right contacts are dealt with by TW(7), after removing the exceptional intercept at cost $O(D\xi)$. The up-right contacts near the straight boundary cost $O(Dr)$. For the up-right contacts near the curved part apply the fixed-vector test of TW §3 starting at height $\max(v,\xi)$, extending the curve by its tangents. Its direction errors $O(a+1/k)$ are $o(v^2)$, so the cost is $O(Dr/v^2)=O(D/R)$. When $v<\xi$, the omitted heights up to $\xi$ were already discarded. Constants at the ends of the strip can equivalently be allowed by using $2v$ in the localization. This argument uses the individual estimates of CR, without its additional scale conditions for a prescribed central disk. Since $v\to0$ and the dividing curves satisfy $|x|\le .8|y|$ here, the diagonal work is concentrated at the center.

The diagonal cut bound now gives
$$
       1/2-o(1)\le\Omega_D\le C D(v+1/k) B_y+o(1).
$$
If $B_yD^2/k^{1/4}$ tended to zero on any subsequence, we could choose $R/D$ tending to infinity so slowly there that $R^6=o(k)$ and $D v B_y\to0$, a contradiction. This proves (2). $\square$

These estimates do not infer the direction of a limiting stress from the direction of the work. The work counts a factor $a|\Delta W|^2$ per unit load, while the stress trace counts $1/L$. Their ratio need not stay bounded.

[Finite consistency tests](../../scripts/peak_paths/broken_rows.py) check the two turn signs, including the failure of the opposite ordering, the gap splitting with bad rows at small sizes, and the powers of all error terms. The proof above is independent of these tests.
