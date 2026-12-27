# Estimating contact work by summing over transverse lattice lines

We enlarge the endpoint interval of [WideExclusion](WideExclusion.md). The pressure argument uses two different projections of the displacement. On an edge in contact the change of the whole vector is bounded by the change of **any transverse projection**. For each line in that transverse direction we can sum the loads meeting the line, while paying for the maximum error of that projection just once.

**Theorem 1.** Let $s=\sqrt3$, $m=M/2$, $h_*=s k/2$, $n=\lceil (M+1)(k+1)/2\rceil$ and $k|m-h_*|=O(1)$. At unit separation in a square of side $L$, suppose
$$
                L\ge h_*,\qquad 0<c_0\le k(L-m)=o(k^{1/10}).
$$
For all sufficiently large terms every maximizer of the distance sum admits a velocity increasing all contacts strictly within the walls.

**Corollary 2.** For
$$
        M+s k=(1+s)(2+s)^j,\qquad n=(M+1)(k+1)/2 ,
$$
there is a constant $c>0$ such that for every sufficiently large $j$ the optimal value is continuous throughout
$$
                         [T_n-c n^{-29/20},T_n].                 \tag{1}
$$
At every genuine jump of these populations the capacity deficit $\mathcal P(1/t)-n$ is at least $c' n^{1/20}$ for another fixed $c'>0$.

Indeed by [DiagonalWork](DiagonalWork.md) we have $T_n=1/\ell$ with $\ell=Mk/\sqrt{M^2+k^2}$, continuity on $[1/h_*,T_n]$, $h_*-\ell=O(1/k)$ and $k(h_*-m)\to1/(2s)$. If no $c$ worked, there would be an increasing sequence of exponents and jumps with $T_n-t=o(n^{-29/20})$. Then $L=1/t$ satisfies $L>h_*$ and $L-\ell=o(k^{-9/10})$, contradicting Theorem 1. The bound on the deficit follows from $\mathcal P(\ell)-n=O(1)$ and $\mathcal P'(u)\gtrsim k$ for $u\ge\ell$. Continuity from the other side, including at $T_n$, follows from compactness.

The constants in (1) have not been evaluated. The range still has vanishing length in $t\sqrt n$ units. In particular there is no conclusion on $J(n)$ for the entire feasible interval.

## 1. Quantitative estimates from the score

By [CentralWork](CentralWork.md) we need only treat sequences with
$$
          a=(L-m)/2,\qquad D=k a\to\infty,\qquad
          b=(L-h_*)/(2a)\to1,\qquad B=s b .
$$
Write the centered coordinates of a maximizer at unit separation as
$$
        X_{ij}=(m x,h_* y)+aW_{ij},\quad
        W=(U,V),\quad x=i/M-1/2,\quad y=j/k-1/2,\quad |W|\le C .
$$
The complete matching follows from [FullCount](FullCount.md), since the capacity deficit is $O(D)$ and both mesh dimensions are the nearest integers. All lattice locations below are in normalized $(x,y)$ unless explicitly given in steps. Put
$$
 P=U+sV,\qquad Q=U-sV
$$
and call the rightward lattice directions horizontal, $P$ and $Q$ respectively, the latter two going up and down. Along their own directions $U,P,Q$ increase up to errors bounded by $Ca$ per edge and $CD$ in total over the array. Indeed the error is at most $Ca|\Delta W|^2$ and $\sum|\Delta W|^2=O(k)$ as in [SquareLift §2](SquareLift.md).

Use the upper right quarter and its reflections. Write $c=\Psi_x$, $g=\Psi_y/s$, $h(y)=(1/2-y)/s$ and
$$
         H=(g-c)_+/2,\qquad F=g-H,\qquad
         p_*=1+B,\qquad
         U_*=\begin{cases}0&x<h(y),\ c<g,\\1&\text{otherwise}.\end{cases}
$$
The ideal field $W_*$ has first component $U_*$ and $P=p_*$. The following estimates are in sums over sites, using $f$ for the clipped top trace of $U$ with $f^{\rm ext}$ its extension by $2-f(1-x)$ to the right. Write $h_k=(k-j)/M$, so $h_k=h(y)+O(k^{-2})$. In the trace arguments one can always use the exact lattice values.
$$
\begin{split}
 \sum\bigg(&(|U|-1)_++(c-g)_+|1-U|\\
 &+ F|P-B-f^{\rm ext}(x+h_k)|
       + H|-Q-B+f(x-h_k)|\bigg)\le CkD,                            \tag{2}\\
 &\sum (P-B-f^{\rm ext}(x+h_k))_+\le CkD,\\
 &\sum_{0<|t|<1/2}\min(|t|,1/2-|t|)\,|f(t)-\operatorname{sgn}(t)|
                                      \le CD .                    \tag{3}
\end{split}
$$
Here $F|P-B-f^{\rm ext}|$ and $H|-Q-B+f|$ use the same arguments as in SquareLift (10). The last sum is on the top row. These are the slack estimates of WideExclusion §2 before dropping the weights. To see explicitly why they apply, the proof through (5) there needs only $D\ge1$ and $a=o(1)$ once the full matching is available. The three directional errors above replace the original bounded errors by $O(D)$. Thus (7)–(9) of SquareLift cost $O(kD)$ including the unweighted upper errors on both incident rays. The variation of the trace is $O(D)$. The score comparison with the trial field and the mesh quadrature of the trace therefore cost $O(kD)$ in the sum of divided linear scores. This bounds the negative slacks in (10) of SquareLift too, since the positive violations have already been bounded, and proves (2) and the first part of (3). The integral (11) there is $O(D/k)$, so WideExclusion (5) and one more trace quadrature give the last part. These bounds hold separately in each reflected quarter with the corresponding components.

For a width $v\gg 1/k$ and any fixed small $\gamma>0$, call a site regular in this paragraph if
$$
 y\ge\gamma v,\quad |c-g|\ge\gamma v,\qquad
   \operatorname{dist}(x\pm h_k,\tfrac12\mathbb Z)\ge\gamma v .
$$
Then
$$
                \sum_{\rm regular}|W-W_*|\le C_\gamma kD/v .     \tag{4}
$$
Indeed $F\ge g/2\gtrsim y$, and either $c-g$ or $H$ is bounded below by a constant times $v$. In the latter case $U=(P+Q)/2$ uses the sign of $x-h_k$. Each trace label costs at most $O(k)$ uses, giving (4) by (2)–(3). If the $P$ error alone is needed we may omit the tests on $c-g$ and $x-h_k$ in this argument.

Choose $R$ so that
$$
  D=o(R),\qquad R^{10}=o(k),\qquad
                    \eta=R^{-1},\quad r=R^{-4},\quad v_0=R^{-2}.   \tag{5}
$$
In particular $kr\to\infty$.

## 2. Two line estimates

In this section we restrict to $2\eta\le x\le1/2-2\eta$ in the upper right quarter. Let $w(y)=\min(\psi(y),h(y))$, where $c(\psi(y),y)=g(\psi(y),y)$ as in WideExclusion §3. The minimum can be read directly as the transition of $U_*$ from zero to one. Its straight part applies above a fixed height $y_0<.30$.

First, on the set
$$
      \eta\le y\le1/2-\eta,\qquad |x-w(y)|\ge 10r
$$
we have
$$
       \sum_{\text{horizontal rows}}\sup |U-U_*|\le C D/r^2 .     \tag{6}
$$
All suprema are over the indicated part of that row, using zero for an empty part. For each tested site take on **both** sides a buffer of horizontal length $r$. The ideal value is unchanged over these buffers. On either one, points excluded from (4) with $v=r$ take at most half the sites for a sufficiently small fixed $\gamma$, since $\partial_x(c-g)$ is bounded below by a positive constant and the trace arguments have slope one. Compare with the mean on the remaining sites on each side, using the total negative variation of $U$ on the row. For the row supremum this costs at most $C/(kr)$ times the entire regular error on that row plus its negative variation. Summation proves (6).

Second, on
$$
       2r\le y\le1/2-2r,\qquad
                        |x+h_k-1/2|\ge 2\eta
$$
one has
$$
          \sum_{\text{lines of direction }P}\sup|P-p_*|
                                 \le C D/r^2 .                    \tag{7}
$$
Use comparison segments of $\lfloor kr/2\rfloor$ steps on either side, the negative variation of $P$ on its own line, and the $P$-only estimate in (4). Indeed $x+h_k$ is constant on each such line and stays away from the other half-integers by the abscissa restriction. This estimate includes both parts of the wedge boundary.

We need one more estimate within $2r$ of the top in the same abscissa range. It is
$$
                 |W-(1,b)|\le C(Dv_0+D/(k v_0^3)).                \tag{8}
$$
First take sites at depths from the top between $3v_0$ and $6v_0$, with the abscissa restriction relaxed to $\eta$. Within a disk of radius $v_0$ the ideal value is $(1,b)$. If the pointwise error has size $\delta\gg Dv_0$, some signed lattice projection of that error is at least $c'\delta$. Move forwards in that direction for a small fixed multiple of $kv_0$ steps. At each of these sites the projection persists to half this bound by the one-step estimate. The unit direction is the sum of its two neighbors at angles $\pm\pi/3$, so one of these projections is large at at least half the sites, with a common choice of direction. Moving forwards on these parallel lines gives $\gtrsim (k v_0)^2$ distinct sites with error at least $c''\delta$ in the disk. A fixed fraction survives the regularity tests at $v_0$ by the same row count as for (6), taking $\gamma$ small. Equation (4) gives $\delta\lesssim D/(k v_0^3)$. This proves the interior estimate.

Now at a top label continue both incoming upward diagonal rays from the interior region just used. They give $sV\ge B+|U-1|-O(Dv_0+D/(k v_0^3))$. Since $V\le b$ there, both components have the claimed errors. Continue both rays from the interior to a label within $2r$ of the top, and then onward to the top. The two lower and two upper bounds prove (8). All horizontal travel here is $O(v_0)=o(\eta)$, and the same argument applies at the other horizontal wall.

## 3. How the force crosses a line

Suppose the strict motion does not exist along a subsequence. Use the nonnegative equilibrium of CentralWork §1, with $\sum l=L$, contact vector $d$ of unit length, and total reactions $B_x,B_y$ on the right and top walls. Then
$$
 \begin{gathered}
 B_x+B_y=1,\qquad B_x\ge1/4-o(1),\\
             \frac a2\sum l|\Delta W|^2=2B_x+2b B_y .              \tag{9}
 \end{gathered}
$$
Only nearest lattice neighbors can touch. On a contact in a reference direction $e$, the identity $e\cdot\Delta W=-a|\Delta W|^2/2$ implies
$$
                   |\Delta W|\le C|e'\cdot\Delta W|               \tag{10}
$$
for either other lattice direction $e'$, by independence and boundedness of the field. On the contacts in one specified direction meeting any **one** line transverse to it in (6) or (7), the sum of $l$ is at most an absolute constant. Indeed, in the normalized actual square they are contained in a strip of width $C/k$ about the line, transverse with angle bounded away from zero. The normal force crossing any cut parallel to that line is bounded by the total wall reactions by summing equilibrium on one side. Integrating in the location of the cut gives the assertion. This argument gives $O(ku+1)$ instead in a strip of width $u$.

We can discard abscissas $|x|\le 3\eta$, $|x|\ge 1/2-3\eta$ on all contacts, and ordinates $|y|\le2\eta$, $|y|\ge1/2-2\eta$ on diagonals. Their contribution to (9) is $O(D\eta)=o(1)$. Use (6) on the diagonal contacts, away from the strip $|x-w(y)|\le C r$ and the reflected strips. Equations (10) and (6) show that their work is at most
$$
                         C a D/r^2=o(1).
$$
Here both endpoints have the same $U_*$, the squared error is bounded by a constant times the absolute error, and each endpoint row is charged for a bounded sum of loads.

In the upper right quarter on the straight part of the boundary the $P$ contacts are transverse and cost $O(Dr)$. On the curved part put $f=x-\psi(y)$. A useful improvement of the squared normal test is to use a **fixed** vector $v=(1,-1)$ and a nondecreasing function of $f$. On the whole height range $\eta\le y\le y_0$ we have
$$
          (v\cdot d)(d\cdot\nabla f)\ge c'\eta^2
$$
for all three contact types. Indeed $\psi'(y)-1/s\gtrsim y^2$ by WideExclusion (8), the two factors are both negative for an up-right diagonal and both positive for each other rightward direction. The errors are $O(a+k^{-1})=o(\eta^2)$, including the use of actual positions. Extend $\psi$ by its tangent lines at $\eta,y_0$. The same sign and lower bound hold everywhere. Test equilibrium by $v\,T(f)$ with $T$ increasing, derivative one on $[-C'r,C'r]$ and constant beyond that interval, $|T|\le C'r$. The wall cost is $O(r)$. Each contact in the curved strip contributes at least $c'l\eta^2/L$, and all other terms are nonnegative, integrating along the segments. The resulting work is $O(Dr/\eta^2)=o(1)$.

It remains to handle the horizontal contacts and those $Q$ contacts in the straight strip, along with the reflected versions. For these types the exceptional strip $|x+h_k-1/2|<3\eta$ is transverse, so it costs $O(D\eta)$. Use (8) at the top for horizontal contacts at heights within $2r$ of the wall, with a fixed change in the depth constant if needed at a cut. Their work is $O(D(Dv_0+D/(k v_0^3))^2)=o(1)$. Elsewhere, except for the central horizontal band $|y|\le 3r$, apply (7) and (10) with the transverse line count in this section. This costs $O(aD/r^2)=o(1)$ as before. Thus only horizontal work in the central band remains.

## 4. One-sided bounds on the cuts of the central band

Put $x_c=1/2-1/(2s)$. Use the **inner** intervals
$$
        4\eta\le |x|\le1/2-4\eta,\qquad
                         \big||x|-x_c\big|\ge4\eta .
$$
The **outer** intervals use $2\eta$ in place of $4\eta$. Discarding horizontal work outside the inner intervals costs $O(D\eta)=o(1)$ by the cuts. Write $U_0=\operatorname{sgn}x$. For $|y|\le 6r$ in each outer interval we have
$$
     \sum_j \big(\sup |U-U_0|+\operatorname{var}_j U\big)
                              \le C D/\eta^2=o(R^3).              \tag{11}
$$
Indeed on the positive intervals and a buffer of width $\eta$, $c-g\gtrsim\eta$ above the axis. Use (2) to estimate the two buffer means in each row. Together with the negative variation they bound the supremum and the variation between them. Reflect for the other parts. A possible row exactly on the axis costs $O(1+D)$.

We can thus select two cuts through rows at $3r\le |y|\le 4r$ on opposite sides with $U=U_0+o(1)$ uniformly in all outer intervals. We claim
$$
                  V\le b+o(1)\text{ on the upper cut},\qquad
                  V\ge-b-o(1)\text{ on the lower cut}              \tag{12}
$$
there. For the upper cut on the right, consider $r\le y\le 6r$ and use the outer intervals with their abscissa margins reduced to $\eta$. We have
$$
       \sum \big(|U-1|+(P-p_*)_++(-Q-(B-1))_+\big)
                                         \le C kD/\eta .          \tag{13}
$$
The first term is as in (11). Use the unweighted upper bound in (3) for the second term. If the trace is extended, $1-x-h_k$ is bounded below by $.21$ and above by $1/2-\eta/2$ since $|x-x_c|\ge\eta$ and $r=o(\eta)$. Each reflected trace error occurs at most $O(k)$ times. The last term follows from $-Q=P-2U$.

If $P-p_*=\delta>0$ at a tested cut label and $\delta$ is larger than a sufficiently large multiple of $Dr$, propagate this lower bound along $P$ for a small multiple of $kr$ steps, retaining at least half. Use $P=2U-Q$ to propagate a positive excess in either $U$ or $-Q$ for another small multiple of $kr$ steps along the corresponding direction. A common second direction works for at least half the first steps. This forces $\gtrsim (kr)^2$ distinct terms of size $\gtrsim\delta$ in (13). Hence
$$
                      (P-p_*)_+\le C(Dr+D/(k\eta r^2))=o(1)
$$
on the cut, by (5). This and the estimate on $U$ give the first inequality of (12), and reflections give all others. Only the indicated signs of the bounds on $V$ will be needed.

## 5. Vertical paths

Use the closed band between the two cuts. Decompose the upward flow $l|d_y|$ into paths as in [CentralWork §2](CentralWork.md), with path measure $\mathfrak p$ of mass $B_y$. Indeed the actual height strictly increases, the flows balance by equilibrium, and only the bottom and top rows can meet the horizontal walls. Diagonal steps advance the row by one and horizontal steps preserve the row, increasing $V$. Write $N$ for the number of horizontal steps anywhere on a path and $H_{\rm in}$ for the sum of increases of $V$ on horizontal steps with midpoint in an inner interval in the band. Then
$$
          \int N\,d\mathfrak p\le C D,\qquad
          \tfrac12\int H_{\rm in}\,d\mathfrak p
               =\frac a2\sum_{\rm retained\ horiz}l|\Delta W|^2+o(1).       \tag{14}
$$
In fact $|d_y|=a|\Delta V|$ on these contacts and $|\Delta U|\le Ca|\Delta V|$ by contact equality and boundedness. The discarded component thus costs $O(Da^2)=o(1)$, and a step with $d_y=0$ contributes nothing.

Each diagonal upwards with horizontal sign $\varepsilon$ satisfies
$$
                 s\Delta V\ge -\varepsilon\Delta U-O(a)            \tag{15}
$$
with equality up to $O(a)$ on contacts. On a portion of a path staying in an outer interval through part of the band, absolute diagonal changes in $V$ thus have sum $O(R^3)$ by (11) and $O(Dr)$ total error. Telescoping $V$ shows that the total of horizontal increases on this portion is $O(R^3)$ as well. Only $1+C N/(k\eta)$ such portions visiting an inner interval are needed, since between successive visits separated by an exit from an outer interval there is travel of order at least $k\eta$ and the diagonals of the whole band give only $O(kr)$ travel. Paths with $N>R^4$ therefore contribute at most
$$
                   C R^3\left(D/R^4+D/(k\eta)\right)=o(1)
$$
to the integral of $H_{\rm in}$.

Each remaining contributing path stays within one outer interval through the entire band, since $R^4/k=o(r)$. Mark one counted step, of midpoint abscissa $x_0$. Put
$$
               E(x_0)=\sum_j\operatorname{osc}_{|x-x_0|\le C_5r}
                                                       U(\cdot,j)
$$
on band rows, with $C_5$ large enough to include this path and the comparison path below. All these windows are in the outer interval. Take one row value $u_j$ in each window. Then
$$
                 \frac1s\sum_j|u_{j+1}-u_j|
                                   \le 2b+o(1)+C E(x_0).          \tag{16}
$$
Indeed from the lower cut near $x_0$ choose each diagonal step to make $-\varepsilon(u_{j+1}-u_j)$ nonnegative. Sum (15), using (12) at the endpoints and $Dr=o(1)$. On the actual path through the band the same sum of absolute differences bounds the total diagonal decrease, up to $o(1)+C E(x_0)$, by (15). Since the horizontal increases are positive, another application of (12) gives
$$
                           H_{\rm in}\le 4b+o(1)+C E(x_0).
$$
All little-oh errors here are uniform. The mass marked in any abscissa bin of width $1/k$ is $O(a)$ by the vertical cut bound and $|d_y|\le Ca$ on horizontal contacts. Charging each elementary horizontal variation in (11) to $O(kr)$ bins now gives on the marked paths
$$
                     \int E(x_0)\,d\mathfrak p\le CDr R^3=o(1).
$$
In particular a growing number of rows with anomalous displacement cannot evade the estimate by carrying most of the marked flow.

Together with §3, (14) bounds the entire work in (9) by $2b B_y+o(1)$, contradicting $B_x\ge 1/4-o(1)$. This proves Theorem 1. $\square$
