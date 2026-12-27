# Pressure on complete bands of rows

For the nearly commensurate square on the wide-grid side, contact forces can in principle pass through many small changes of direction. A particular concern is a single row bent alternately up and down, with order-one forces on a positive proportion of that row. We prove that this cannot transmit a positive amount of **first-order work** in a complete band of rows. The estimates are for the actual configuration, with the actual contacts, including sites near the two vertical walls. No periodicity of the bends, lower bound on a positive contact force or bound on the number of contact directions is needed.

There are two parts. The first is a local equilibrium theorem on a band of a perturbed crystal. The second applies it to all sufficiently large populations at the sharp losses of [RowClocks](RowClocks.md). There can still be large forces on unbent rows. Finitely many exceptional limiting heights on each compact range and the rows passing through the central hole are outside the conclusion.

## 1. Statement for a perturbed lattice

Work at unit lower separation in the square of side $\ell=m-\sigma$, with $m$ an integer tending to infinity,
$$
          0\le\sigma=O(m^{-2}),\qquad g\asymp 1/m,\qquad
          s=\sqrt3,\qquad \alpha=s/2.
$$
Consider a band of consecutive rows of height comparable with $m$, staying away from the top and bottom. Use these physical coordinates for all its sites
$$
      X_{ij}= (i/2,\alpha j)+g(U_{ij},V_{ij}),\quad
                 i+j\equiv e\bmod 2,\quad 0\le i\le2m .
$$
An arbitrary common vertical translation is allowed. Suppose these labels are complete throughout the band, with no other sites there, and $|U|+|V|\le C$. We work on compact inner bands throughout, with fixed buffers in the coordinate $j/m$. Only nearest lattice neighbors can touch.

Use the loads of [BoundaryStress (2)](BoundaryStress.md), so the contact load $l_{ab}\ge0$ is multiplied by the **unit** contact direction. The normalization is $\sum l_{ab}=\ell$. We allow any body forces with sum of norms bounded and pointwise norm $O(m^{-2})$, with the same outward wall convention. These hypotheses include self-stresses, the high pressures obtained on regular optimal branches and, more generally, all bounded $c_n$ in that formula for $n\asymp m^2$. The wall loads have bounded sum by the test with the position divided by $\ell$ relative to the center. Orient a diagonal contact upwards and a horizontal contact to the right, using the **reference** direction to name the type. Write $d=(d_x,d_y)$ for the actual unit vector in that orientation. Write $\Delta$ for the change from initial to terminal vertex.

**Theorem 1.** On any compact inner band
$$
  \boxed{\quad \sum_{\rm horizontal} l\,d_y^2=o(g),\qquad
         \sum_{\rm diagonal} l\,|\Delta(gU,gV)|^2=O(g^2).\quad}      \tag{1}
$$
The first estimate improves on the immediate $O(g)$ from the supremum and the normalization. In fact the upward flow of forces transports the divided height $V$ with vanishing change in the following sense. Decompose the vertical force flow into paths as in §3. Restrict to paths crossing an inner band between two cuts at distinct limiting heights where the suprema of $|U|$ on the end rows tend to zero. Then
$$
            \int |V_{\rm end}-V_{\rm start}|\,d\mathfrak p=o(1),   \tag{2}
$$
where $\mathfrak p$ counts each path with its vertical flow. This also holds for the portions of paths starting or ending at body forces, apart from end rows carrying $o(1)$ total flow. Any two distinct fixed limiting cuts in the open band admit choices of the discrete cuts as required.

The idea is to compare the two components of work. A horizontal contact contributes a nonnegative amount of vertical work. The horizontal equilibrium requires half of it back as negative vertical work on diagonals. Near a row carrying significant lateral shifts, two comparison paths can use the favorable diagonal at every level. Starting one of the comparisons at the top of a bend and ending the other at its bottom gives a *strict* gain. We control the exception in which a vertical path sees changes in the horizontal component across a short spatial interval.

## 2. Bounds across rows and along diagonal paths

On each fixed inner band we have
$$
   \sum_{\rm edges}|\Delta(U,V)|^2\le Cm,\qquad
   \sum_j \big(s_j+\operatorname{var}_j U\big)\le C,
   \qquad s_j=\sup_i |U_{ij}| .                                    \tag{3}
$$
Here $\operatorname{var}_j$ is total horizontal variation. To prove the first bound use a slightly larger band, cut the field to zero outside its rectangle of labels and use the elementary triangles. For each of the three unit directions $e$ the negative parts of the projected increments on internal edges have sum at most $g\sum|\Delta(U,V)|^2/2$ by separation. Boundary terms cost $O(m)$ and signed sums telescope. The symmetric gradient has integral norm bounded by a constant times the sum of these absolute projections and is bounded in supremum. For the compactly supported interpolant the squared gradient integral is at most twice the squared symmetric gradient integral by integration of the determinant. Each edge is controlled by a triangle. Thus the term $Cg\sum|\Delta(U,V)|^2$ is absorbed for all large $m$ on this rectangle.

The diagonal and horizontal projection comparisons consequently have nonnegative errors summing to $O(1)$ on the divided scale. Rows with both mirror labels (the full rows) begin with $U\ge0$ and end with $U\le-\sigma/g$. Hence their variations and suprema sum to $O(1)$. For two successive full rows denote their values by $U_i,V_i$ and $U_i',V_i'$ and the shorter row between them by $u_i,v_i$, at horizontal positions $i,i,i+1/2$ respectively. The two ways of reaching the next full row give
$$
 \begin{split}
 s(V_i'-V_i)&\ge U_i+U_i'-2u_i-\mathrm{err} &&(0\le i<m),\\
 s(V_i'-V_i)&\ge 2u_{i-1}-U_i-U_i'-\mathrm{err} &&(0<i\le m).
 \end{split}                                                       \tag{4}
$$
Adding at the two outside ends and summing over the band bounds the sum of $u_{m-1}-u_0$ above by $O(1)$. Horizontal negative variations thus give the same bound on the sum of variations of $u$. Average (4) at interior columns. The total of $(V_i-V_i')_+$ is $O(1)$ there. At columns $1,m-1$ the positive changes also sum to $O(1)$ by telescoping. The second inequality at $1$ and first at $m-1$ now bound the sums of $(u_0)_+$ and $(-u_{m-1})_+$, respectively. Together with the variation this proves (3). This argument uses unprojected wall sites.

For a diagonal with horizontal sign $\varepsilon=\pm1$ we have
$$
          s\Delta V\ \ge\ -\varepsilon\Delta U
                          -C g(s_j+s_{j+1})^2 ,                   \tag{5}
$$
with equality up to the indicated error on contacts. Indeed if $s\Delta V+\varepsilon\Delta U\le0$, separation gives $|s\Delta V+\varepsilon\Delta U|\le g((\Delta U)^2+(\Delta V)^2)$, whence $|\Delta V|\le C|\Delta U|$ by boundedness. The latter conclusion always applies on contacts. The total error in (5) on *any* path using one upward diagonal per row is $O(g)$ by (3).

We use two consequences, both including paths near a wall.

* If two vertices are joined by $D$ successive upward diagonals and all intervening rows including the ends have $s_j\le\eta$, then $V_{\rm end}\ge V_{\rm start}-C(\eta+g)$.
* If $D\to\infty$, the endpoints have $s_j=o(1)$, and their horizontal distance in the integer index $i$ is at most $D$, then $V_{\rm end}\ge V_{\rm start}-o(1)$. The parities are those of the labels.

Here the paths need only consist of lattice steps. For the first claim reorder the prescribed numbers of $+1,-1$ steps into a bounded number of runs, summing (5) on each. For the second choose turns where $s_j$ is small. We give details for both. On an interval of length $D\le m/2$ starting at $i\le m$, let $p,q$ be the numbers of positive and negative steps. A single run of $p$ positive steps followed by $q$ negative steps stays inside. For turns avoiding specified large values, if $p\ge D/4$ and $q\ge D/4$, use positive, negative, positive runs with first length $r\in[p-D/8,p-D/16]$ if $i+p-q\ge D/8$. The middle run then ends at a nonnegative index. If $i+p-q<D/8$, use four runs with signs $+,-,+,-$, first positive length between $p/3$ and $p/2$ and first negative length between $D/32$ and $D/16$. All sites are inside, since the first negative run fits and the final negative run ends at the prescribed index. Each of the three turn times ranges over $\gg D$ rows with point probability $O(1/D)$ under uniform choices of the lengths. If $q<D/4$, split the positive run with the negative one between the pieces, making the first piece between $p/3$ and $p/2$. If $p<D/4$, split the negative run instead, making the first piece between $q/3$ and $q/2$. In the latter case $i\ge q-p>q/2$ since $q>3D/4$. Zero runs can be omitted. Reflection handles $i>m$. Thus when $D\to\infty$ the intervening turn costs can be taken $o(1)$ by (3).

For longer intervals one can split into a bounded number of pieces of comparable length at most $m/2$. For the first claim take intermediate vertices of a given directed path. For the second claim such a path exists by the distance and parity conditions, for example first take the shortest monotone path and spend the remaining even number of steps in backtracks inside the rectangle. Choose cut times in fixed proportional buffers so $s_j=o(1)$ there by (3). Apply the short-interval construction to each piece. This proves the assertions.

In coordinates $(i/m,j/m)$ the row fields $V$ converge, after extraction, in local integral norm to a bounded $v$ on the rectangle. The limiting field satisfies $v(x',t')\ge v(x,t)$ at Lebesgue points with $|x'-x|<t'-t$. For compactness, (5) bounds the negative projected changes by a total $O(1)$ per diagonal line, and the positive changes by telescoping. Over all lines the bound is $O(m)$. The total sum of $|U|$ at vertices is $O(m)$ by (3), so the total absolute changes of $V$ on diagonals are $O(m)$ as well. Horizontal steps decompose into two diagonals with bounded multiplicity in inner bands. Piecewise constant extension on cells of horizontal width $2/m$ and time width $1/m$ therefore has locally bounded variation. The cone comparison follows by the second claim applied on two small neighborhoods, since all but $o(m)$ rows have $s_j=o(1)$. In particular $v$ has nondecreasing vertical sections almost everywhere.

## 3. Work and the paths of vertical force

Every horizontal or vertical coordinate cut is crossed by bounded total force in that coordinate, by summing equilibrium on one side, including the bounded wall and body forces. Every individual load is bounded by testing one of its coordinate projections. Between successive lattice rows in the inner band, the sum of the diagonal loads is bounded, since their vertical components are bounded below and the actual rows remain ordered. Thus
$$
 \begin{split}
 \sum_{\rm diagonal} l\,|\Delta V| &\le C,\qquad
           \sum_{\rm diagonal} l\,|\Delta(U,V)|^2\le C,\\
 \sum_{\rm horizontal} l\,|d_y| &\le C,\qquad
       \sum_{\rm horizontal} l\,d_y^2/g\le C .
 \end{split}                                                       \tag{6}
$$
Use (5), (3) and $g\sum l=O(1)$. For horizontal contacts in a normalized horizontal interval of length $r$, the last two bounds improve to $C(r+1/m)$. Indeed the sum of their loads is $O(mr+1)$ by integrating the horizontal cut bound across an enlarged interval, using $d_x=1+o(1)$.

Orient the contacts with $d_y\ne0$ in the direction of increasing **actual** height and give them flow $l |d_y|$. This is a finite acyclic flow. By equilibrium the total supply including the walls is bounded, so it decomposes into directed paths of bounded total mass. Use any such decomposition $\mathfrak p$, restricted to the band. Within it the row number increases on diagonals and stays constant on horizontal edges. Endpoints inside the band have total mass $O(1/m)$ per row from the body forces. In particular no such endpoints arise at the two vertical walls from their wall reactions. These assertions also follow by decomposing directly on the band and treating the cut edges as sources and sinks.

Take a subband, including its two end rows, with $s_j=o(1)$ on the ends, staying inside a fixed inner band. On each path portion put
$$
        H=\sum_{\rm horizontal}\Delta V,\qquad
        R=\sum_{\rm diagonal}\Delta V,\qquad
        N=\#\{\text{horizontal steps}\}
$$
along the path in its flow orientation. Then
$$
     H\ge0,\quad |R|+H\le C,\quad
     \int N\,d\mathfrak p\le C,\qquad
     \int(H+2R)\,d\mathfrak p=o(1).                                \tag{7}
$$
The pointwise bound on $R$ follows even with absolute values inside the sum, from (3) and (5). Use $H+R=V_{\rm end}-V_{\rm start}$ for $H$ and (6) for $N$. In the last integral
$$
       \int H\,d\mathfrak p=\sum_{\rm horizontal}l g|\Delta V|^2,\qquad
       \int R\,d\mathfrak p=\sum_{\rm diagonal}l\,d_y\Delta V .
$$
To verify the identity test the horizontal equilibrium by $U$ inside the subband and zero outside. The body term is $O(m^{-1})$ by (3). At an active wall $U$ is zero or $-\sigma/g=O(g)$. The edges across the two cuts cost $o(1)$ by the endpoint condition. Hence $\sum l d_x\Delta U=o(1)$ on internal edges. On a contact,
$$
         d_x\Delta U+d_y\Delta V=\tfrac g2 |\Delta(U,V)|^2 .
$$
On a horizontal contact $\Delta U=O(g|\Delta V|^2)$, by expanding the positive horizontal component. Thus the sum of the right side is $\frac12\int H\,d\mathfrak p+o(1)$ by (6). This proves (7).

It will be important that (7) accounts for both components of work. A vertical force can make a horizontal step from a low site to a high one, but its net change of height has to agree with the work imposed by horizontal equilibrium.

## 4. A shrinking band at one height

After extraction let $\sum_j s_j\delta_{j/m}$ converge weakly to a finite measure on a fixed closed inner band, and let the projection of the horizontal variation measure $\sum|\Delta U|\delta_{i/m}$ converge as well, using initial edge indices for this projection. We work with cut heights strictly inside the band. At any fixed height $t_0$ there are shrinking subbands $J_m$ with ends at
$$
          j/m=t_0\pm(1+o(1))\delta_m,\qquad
          \delta_m\downarrow0,\quad m\delta_m\to\infty ,
$$
and $s_j=o(1)$ on both end rows. We take $\delta_m$ sufficiently slowly decreasing. In particular the error of integral convergence of the height field on a fixed neighborhood of this band is $o(\delta_m^2)$. Any fixed finite collection of row sequences with $j/m\to t_0$ can be included in the middle half of the shrinking band. The cuts can be chosen with the desired small $s_j$ by averaging in buffers of length $o(m\delta_m)$ tending to infinity.

On any path portion inside $J_m$ let $h$ be the maximum of its horizontal increases of $V$, or zero in their absence. We claim
$$
                \int (h-H-2R)_+\,d\mathfrak p\ \longrightarrow\ 0        \tag{8}
$$
with $H,R$ now taken just on the portion in $J_m$. The integral includes partial paths, of total mass $o(1)$ if they start or end there from a body force. Such paths can be dropped by (7). Paths with no horizontal steps obey (8) by the second diagonal path comparison in §2. Also paths with more than $L$ horizontal steps in the inner band cost at most $C/L$, by (7). Fix $L$ for the remaining proof.

At almost every $x$ in $(0,2)$ write
$$
            a(x)=v(x,t_0-),\qquad b(x)=v(x,t_0+)
$$
for the one-sided limits. We use representatives of the monotone sections. At almost every $x$, all sites on the two cut rows with $|i/m-x|\le 10\delta_m$ have $V$ tending uniformly to $a(x)$ on the lower cut and $b(x)$ on the upper cut. We justify this carefully because a vertical flow may select a very unrepresentative site on a row.

First, in the lower rectangle $|x'-x|\le20\delta_m$, $t_0-2\delta_m\le t'\le t_0-\delta_m/2$, the mean absolute deviation of $v$ from $a(x)$ tends to zero. Indeed squeeze vertically between $a(x')$ and $v(x',t_0-\tau)$ for a countable sequence of fixed $\tau\downarrow0$ of good slices, using horizontal Lebesgue differentiation simultaneously for all these functions. Then use convergence of the monotone sections. The discrete heights have the same property by the choice of $\delta_m$. All but a vanishing fraction of the rows of this rectangle have $s_j=o(1)$ by (3). For any putative failing site on the lower cut use sites both earlier and later, differing in time from it by between $.2\delta_m$ and $.3\delta_m$ and horizontally by less than $.1\delta_m$ in normalized coordinates. Each search region has area comparable to $\delta_m^2$. Thus both sites can be taken to have $s_j=o(1)$ and $V=a(x)+o(1)$. The second comparison of §2 works with these distances and squeezes the failing value. The upper rectangle gives the other assertion. The proof permits endpoint values of $v$ that are discontinuous as functions of time at $t_0$.

Also exclude the at most countably many atoms of the limiting projected variation measure. Then for each such good $x$ let $d_j$ be the oscillation of $U$ on row $j$ inside $|i/m-x|\le 10\delta_m$. We have
$$
                          \sum_{j\in J_m}d_j=o(1) .                   \tag{9}
$$
Indeed the sum is bounded by the variation projected to an interval shrinking to $x$. Choose in each row a representative horizontal displacement $A_j$ in this rectangle, and put
$$
              D=\frac1s\sum_{j,j+1\in J_m}|A_{j+1}-A_j| .
$$
This quantity need not be small.

Consider any sequence of paths with at most $L$ horizontal moves and at least one such move at distance at most $3/m$ from $x$ inside $J_m$. The through paths remain within $4\delta_m$ of $x$ there. By (5), (9) and (3),
$$
                    R\ge -D-o(1).
$$
In the opposite direction there is a comparison that uses $D$ with a **positive** sign. At a horizontal move of size $h$ on that path, go *backwards* from its low end to the bottom cut, and *forwards* from its high end to the top cut. In both paths choose every diagonal so that in the upward direction $-\varepsilon(A_{j+1}-A_j)=|A_{j+1}-A_j|$. These are available lattice edges, whether loaded, unloaded or not touching. The paths remain within $10\delta_m$ of $x$ and inside the rectangle of labels. Inequality (5) and (9) give
$$
                  b(x)-a(x)\ \ge\ D+h-o(1).
$$
The actual path also begins and ends on the two cut rows within this neighborhood. Consequently
$$
              H+2R=(V_{\rm end}-V_{\rm start})+R\ge h-o(1).         \tag{10}
$$
The estimate does not require the chosen horizontal move to be at a prescribed time. It uses one column neighborhood for the entire short path.

Finally, if (8) failed on these paths, on some subsequence a fixed positive mass would violate (10) with fixed positive tolerance. Mark one horizontal move in $J_m$ on every violating path. The mass marked in each horizontal index bin of width $1/m$ is $O(1/m)$ by (6) and the horizontal cut bound. Thus the union of the marked bins has length bounded below. Its limsup has positive length, giving a good $x$ and a subsequence to which (10) applies, a contradiction. Letting $L$ grow proves (8). In particular concentrating on a wall or on one exceptional column cannot evade this comparison.

## 5. Summing over the band

Choose the two outer cuts in §3 at limiting heights which are not atoms of the row measure in §4. These may bracket any given compact inner band, and can be chosen so that the cut rows have $s_j=o(1)$. Fix $\eta>0$. The rows with $s_j>\eta$ have bounded number by (3). On a further subsequence their heights have limits, each an atom of the row measure of mass at least $\eta$, hence interior if the rows are between the cuts. Take disjoint shrinking bands from §4 about the distinct limits, including all those rows, with the same slow choice of $\delta_m$. If there are no such rows, use no shrinking bands.

On the complementary intervals between these bands all $s_j\le\eta$, including the cuts for large $m$. Split a flow path into diagonal runs at its horizontal moves. Each run on the complement has net change at least $-C(\eta+g)$ by §2. The integral of the number of such runs over all paths and complementary intervals is at most $C(1+q_\eta)$, where $q_\eta$ is the number of atoms of the limiting row measure with mass at least $\eta$. Use (7) and the bounded total mass of the paths. We count each horizontal move once, assigning any on the shrinking band's cut rows to that band. The adjacent diagonal runs in the complement can use the same cut rows as endpoints.

Write $h_*$ for the maximum horizontal increase on the entire path between the outer cuts, with value zero if absent. On a complementary portion the sum $H$ dominates its maximum. On a shrinking band use (8). Adding and using the last equality in (7) gives
$$
           \limsup\int h_*\,d\mathfrak p\le C\eta(1+q_\eta).
$$
The constant on the right is independent of $\eta$. We may start on any subsequence attaining the upper limit before extracting the rows. Since $\eta q_\eta\to0$ by finiteness of the limiting measure, the integral tends to zero. Now use $H\le N h_*$ on $N\le L$ and $H\le C$ on $N>L$. By (7), first sending $m$ to infinity and then $L$ to infinity yields $\int H\,d\mathfrak p=o(1)$. This is the horizontal estimate (1). Its diagonal counterpart was proved in (6).

For (2), (1) and Cauchy–Schwarz give
$$
       \int N\,d\mathfrak p=\sum_{\rm horizontal}l |d_y|
           \le \left(\sum l\right)^{1/2}
                \left(\sum_{\rm horizontal}l\,d_y^2\right)^{1/2}
           =o(1) .                                                   \tag{11}
$$
Apply (7) on the desired subband, using (1) on a slightly larger compact band. The integral of the signed endpoint change tends to zero. Its negative part on complete paths without horizontal moves tends uniformly to zero by §2. For portions ending or beginning at body forces, all except $o(1)$ mass also have end-row suprema $o(1)$ by (3) and the bound $O(1/m)$ on their mass per row. Short portions traversing a bounded number of rows can additionally be required to avoid rows with large $s_j$, using the same mass bound on fixed enlargements of those rows. More explicitly, exclude body endpoints within $m^{1/4}$ rows of any row with $s_j>m^{-1/4}$ at cost $O(m^{-1/2})$. On bounded-length portions with such an endpoint apply the first comparison of §2. On portions whose lengths tend to infinity use the second comparison. Outer cuts for (2) may be taken at distinct limiting heights. This proves (2) and Theorem 1. $\square$

## 6. A uniform match away from finitely many points

We give the local estimate needed to apply the result to the original optimization. In particular projecting wall sites before testing equilibrium could change both the contacts and the admissible force paths. We use projection only in proving the displacement bound.

Take unit lower separation, coordinates in $[0,\ell]^2$, with
$$
        g=m-\alpha k\asymp 1/m,\qquad 0\le m-\ell=O(m^{-2}),
        \qquad a=\alpha n/\ell^2\to a_*\in(1-\delta,1)
$$
and $d=1+((\mathcal B_n(\ell)-S(X))/n)_+=O(1)$ as in [OuterResonance](OuterResonance.md). Take $\delta$ sufficiently small. Let $K$ be the limiting closed hole in coordinates divided by $\ell$, centered at $(1/2,1/2)$. Use the crystal axes from [WeightedSurface](WeightedSurface.md).

**Lemma 2.** On a subsequence, in the complement of $K$ and a locally finite set of points, the **actual** sites have the complete labeling of §1 with $|U|+|V|=O(1)$ and no additive vertical shift. The assertion holds locally uniformly, also at the walls, with $0\le j\le k$. We include the four corners in the exceptional set. As usual, local agreement of the two sets means that for every compact subset of this good region we can match all sites or labels there, using an arbitrarily small fixed enlargement for their partners.

**Proof.** Fix a compact exterior with slightly larger buffers off the hole. In its reflected triangulation of [ReflectedFans §1](ReflectedFans.md), with the log-free [PhaseRigidity](PhaseRigidity.md), the total of the following costs is bounded by a constant depending on the buffers:

* absolute length errors $b_T$ and projection depths of shallow wall sites,
* unit charges for added sites and exceptional neighborhoods,
* the integral of squared class discrepancy from the fixed global lattice frame.

Indeed use OuterResonance (5) with the positive lower bound on the weight, and the frame comparison in [ExteriorCoordinates §2](ExteriorCoordinates.md). The last term uses that the two periods are within $O(1/m)$ of the specified lattice periods. One can take the same axes and parity throughout by comparison on overlaps, or start on an outer frame and exhaust. The generic enlargement is of size $O(m^{-4})$ and we always use the actual positions on undoing it.

Outside boundedly many unit neighborhoods there is consequently a complete labeling with small absolute error and bounded **sum of squares** of the errors. To recall this implication, discard a fixed enlargement of any triangle for which $b_T$ or the integral of the squared discrepancy exceeds a sufficiently small fixed threshold. The triangles have bounded diameter and area bounded below. On each remaining one the rotation representative close to $I$ is unique. Its discrepancy in affine value from the identity modulo a lattice translation varies by at most $C(b_T+\text{rotation error})$. A single choice of translation makes the values uniformly close with squared supremum bounded by $C$ times the sum of the integral discrepancy and $b_T^2$. For the rotation error use the constant polar rotation on the triangle. Adjacent choices agree on edges by uniqueness at vertices. The maps give all labels in good unit disks with fixed buffers by the degree of a map close to the identity on a circle, as in ReflectedFans §1.2. At the mirrors the labels agree under reflections by proximity, and physical sites inside the cell correspond to labels inside, including the projected shallow sites on the mirrors. The conclusion holds first for the projected reflected data. Discard also neighborhoods of large projection depths. Undoing projection on the original side preserves the sum of squares bound and the small error.

Let $u$ denote the **undivided** displacement from the label, and $\tilde u$ the displacement on the projected reflected triangulation. In the measures of costs on the buffered exterior include unit charges for all exclusions just made, and also $|u|^2,|\tilde u|^2$ on the labeled sites, with reflected copies of the costs. Use normalized locations and take weak limits locally, on an exhaustion. We exclude the atoms of mass at least a fixed small $\varepsilon>0$, including their mirror images. These form a locally finite set. One may equivalently use the same charges everywhere on the exterior, since labels and discrepancy tests are fixed by the common frame. Any other point has a fixed neighborhood, of physical radius comparable with $m$, on which the total cost is less than $\varepsilon$ for all large $m$. Work on a smaller such neighborhood with buffers, meeting at most one wall. There are no excluded unit neighborhoods there.

Here is the estimate on this neighborhood. All constants multiplying powers of $\varepsilon$ below may be taken absolute. Let $M$ be the supremum of $|u|$ on a larger patch inside the neighborhood, and work at a point with buffer $l\ge 100$ to its artificial boundary, keeping any actual wall. Take $l\le c m$. On a patch of radius a small fixed fraction of $l$ around the point, extended by reflection if needed,
$$
   \sum |\Delta\tilde u|^2\le
             C\sqrt{\varepsilon}\,(M+C_0/m).                     \tag{12}
$$
Here $C_0$ can depend on the bounds for the period discrepancies. Indeed $\sup|\tilde u|\le M+C_0/m$ by reflection at the corresponding mirrors. Projecting a shallow site changes its normal displacement to the mirror discrepancy. Multiply $\tilde u$ by a cutoff with differences $O(1/l)$ and an extra buffer inside the larger patch, using the reflection also for the buffer. The sum of absolute directed projections before cutoff is at most $C\varepsilon$, by the metric identity on each edge, since $\sum b_T+\sum|\tilde u|^2\le\varepsilon$. The cutoff costs at most $C\sqrt\varepsilon$ by Cauchy–Schwarz on $O(l^2)$ sites. Interpolation and the determinant argument of §2 prove (12) on the inner patch. Undo the projection. Depths have sum at most $\varepsilon$ and maximum at most $M+C_0/m$. Thus the same bound holds for $\sum|\Delta u|^2$ on the actual side, with an additional $O(m^{-2})$ allowed for the generic perturbation. In particular along any simple path there the total of negative projected increments in unit steps costs at most
$$
                        B=C\sqrt\varepsilon\, M+C_1/m             \tag{13}
$$
by actual separation.

We explain the supremum estimate at a flat wall. We use the following observation, as in [FreeEdge §4](FreeEdge.md). A positive projection $b$ in a direction $e$ allowing a ray of length $2c_1l$ and then both turns by $60^\circ$ at times in $[c_1l,2c_1l]$ with new length $c_2l$ satisfies
$$
                            b\le C(B+1/l).
$$
Take small absolute $c_1$ and much smaller $c_2$. If $b>10B$, the projection stays at least $b-B$ on the ray. At each turn one of the two new directions has projection at least $(b-B)/2$ since they sum to $e$. Along that new ray it stays at least $b/4$. A common turn at a positive fraction of the times gives $\gg l^2$ distinct sites, so use $\sum |u|^2\le\varepsilon$. Bounded lengths can be covered by increasing the constant. Well away from the wall this bounds the whole vector, by using all six directions.

At the left wall the three directions with positive first component always allow this argument, including at the wall itself. Use it in a slightly smaller patch with room to repeat the estimate on nearby rows. At distance at most $3c_1 l$ from the wall on a full row, the horizontal projection is bounded below by $-B$ by comparison from the leftmost label. The three upper bounds now bound the entire vector there. On a short row in this range take both unit steps pointing diagonally left, to full rows. The projections in those directions are bounded above by the endpoint bounds plus $B$. This controls the missing negative horizontal component. At the bottom wall the two upward diagonals allow the ray argument. On row zero the actual vertical displacement is nonnegative, so these bounds control both components. At distance at most $3c_1 l$ from this wall use the two downward diagonal rays to row zero. Their endpoints are controlled, so the two additional upper bounds give the result. The right and top walls use the reflected arguments with the normal error $O(1/m)$ at the wall. The ray constants can be made small enough that all paths used here and their buffers fit in the patch of (12). For points farther than $3c_1 l$ from the wall one can decrease the ray lengths by a fixed factor and use the interior argument.

Thus in a smaller patch with buffer $l$ the supremum is bounded by
$$
                   C\sqrt\varepsilon\, M+C_2/l .
$$
Choose $\varepsilon$ so that the first coefficient is at most $1/4$. Apply successively with enlargements of widths $c_3 m\,2^{-j}$ up to the last width at least 100, with $c_3>0$ depending on the neighborhood. The final supremum is bounded and the geometric sum gives $O(1/m)$ in the initial smaller neighborhood. This is $O(g)$ and proves Lemma 2 by a finite cover on compact sets. $\square$

## 7. Application to the loss at every population

**Theorem 3.** Fix any positive integer $r$. For every sufficiently large $n$ there are $r$ disjoint interior intervals of [RowClocks (2)](RowClocks.md) with $g\asymp_r 1/m$, widths $O_r(n^{-2})$, each losing more than $nr$. In each interval, up to the first loss of $nr$, either

* a genuine jump occurs, with a normalized nonnegative self-stress at every maximizer at that spacing, or
* regular points at normalized pressure $-t F_n'(t)/n^2\ge c_r\sqrt n$ carry at least $nr/2$ of continuous loss.

For any sequence of these jump optimizers with any such self-stress, or these regular optimizers with the derivative equilibrium, take a subsequence with limiting hole $K$. In every compact range of heights in $(0,1)$ outside the vertical projection of $K$, except at finitely many limiting heights, the estimates (1), (2) and (11) hold locally on full-width bands. Heights here are physical heights divided by $\ell$. In particular on these bands horizontal contacts with $|\Delta V|\ge\lambda$, for any fixed $\lambda>0$, carry total load $o(m)$.

For the proof take $\alpha n/m^2$ in a fixed compact interval sufficiently near and below one. Use the positive one-sided grid choice of [TurningPaths §5](TurningPaths.md) and RowClocks with, for example, $\epsilon=1/2$. The starting deficit is $O_r(1)$ and the reference score changes by $o_r(n)$ through each interval by the local Lipschitz comparison of [HoleWidth §2](HoleWidth.md). Thus the starting values through the first loss, including the top of a jump crossing that loss, have bounded deficit. The logarithmic widths are $O_r(n^{-3/2})$. The alternatives follow by integration on the finite semialgebraic partition and the equilibrium argument in [StressRatio §5](StressRatio.md). Lemma 2 excludes at most finitely many points on the corresponding closed horizontal slabs. Project out their heights. Every remaining height admits a buffered band in Theorem 1, since $\alpha j/\ell$ and the normalized physical heights of the row differ by $O(m^{-2})$. On horizontal contacts $|d_y|=g|\Delta V|$, proving the last assertion. $\square$

This conclusion does not yet bound the total continuous loss. Even in a complete band a nearly straight row may carry large horizontal force. The estimates control the work to first order in $g$. A change in the available width on the scale $g^2$ could require an estimate to the next order. Nor do the estimates make a complete vertical path preserve its height across the hole or through the exceptional regions.
