# Long diagonal traversals with a growing score deficit

This note sharpens [DiagonalChannels](DiagonalChannels.md) on its side of the resonance. The triangular grid is **taller** than it is wide. All large populations occur, and we control all competitors, even when their score falls short of the reference by much more than $n$. The argument needs a particular family of long gaps in a circle rotation. Their midpoints give enough clearance from the central hole to bound displacements in all directions. A short path with one random horizontal step allows for the excess of the side over the reference width.

## 1. Statements

Use $s=\sqrt3,\ \alpha=s/2$ and the score terms $\mathcal B_n(\ell), d=1+((\mathcal B_n(\ell)-S)/n)_+$ of [OuterResonance](OuterResonance.md). Choose $q+sp=(1+s)(2+s)^l$ for a sufficiently large fixed $l$. Put
$$
 M=2m,\qquad z=k/M,\qquad z_0=1/s,\qquad
 \Delta_0=p-qz_0,\qquad \Delta=p-qz,\qquad g=\alpha k-m .
$$
Here $m,k$ are positive integers with $k$ even. Measure separation at scale one in side $\ell$ and scores after rescaling to the unit square. Let
$$
             L_0=m+\frac{s q}{p+s q}g ,
$$
and let $L_*$ be given by the small positive solution in [DiagonalChannels (3)](DiagonalChannels.md).

There is a fixed closed interval $I$ of positive length, strictly below one, on a neighborhood of which
$$
    \overline B(0,.501\Delta_0)\subset K_a\subset B(0,.503\Delta_0) . \tag{1}
$$
This follows by the uniform asymptotic for the radial function in the introduction of DiagonalChannels, taking $l$ sufficiently large. We always require $\alpha n/m^2\in I$. Constants can depend on $p,q,I$ as well as on the exponents.

**Theorem 1.** Fix $0<\theta<\epsilon<1$. Suppose that
$$
   0<g\le m^{-\epsilon},\qquad
   m\le\ell\le m+g,\qquad d\le m^{1-\epsilon}.
$$
For every sufficiently large $m$, every packing satisfies
$$
        \boxed{\ \ell\ge L_0-C\left(g+m^\theta(d/m)^2\right)^2.\ } \tag{2}
$$
There are packings at $L_*$ with $d\le C(1+mg)$, where
$$
       L_0-L_*=\frac{8pq}{3(p+s q)}u^2+O(u^3),\qquad
       u\sim\frac{sg}{2(p+s q)} .                                  \tag{3}
$$
Thus if, for example, $g\asymp1/m$, the same error $O(1/m^2)$ in the lower bound for the side holds up to $d=m^{1/2-\eta}$ for any fixed $\eta>0$. In that application choose $\theta<2\eta$ and a suitable $\epsilon$.

**Theorem 2.** Fix $0<\epsilon<1$, $0<\eta<\epsilon/2$. For every sufficiently large $n$ and every integer $1\le r\le n^{(1-\epsilon)/2}$, there exist $r$ distinct integers $m\asymp\sqrt n$, each with $g\asymp r/m$, such that
$$
 F_n(1/L_*)-F_n\!\left(1/(L_0-C_0g^2)\right)
                        \ \ge\ c n^{5/4-\eta/2}\sqrt r.           \tag{4}
$$
These intervals are disjoint, interior, of width $O(r^2/n^2)$ and on the side **below** $1/m$. The constant $C_0$ is fixed. As usual (4) includes continuous loss. The intervals for positive $m-\alpha k$ in [RowBending](RowBending.md) are on the other side of their respective $1/m$.

## 2. Clearance of the paired paths

Since $p,q$ are odd and $3p^2-q^2=2$, among $1\le j<q$ the unique solution to $jp\equiv-1\bmod q$ is
$$
                      j_0=3(q-p)/2 .
$$
In fact $p,q$ are coprime, $0<j_0<q$ and $j_0 p+1=q(3p-q)/2$. For every $1\le j<q$,
$$
   \lceil jz_0\rceil-jz_0
     =\frac{q\lceil jp/q\rceil-jp}{q}+\frac{j\Delta_0}{q}
     > 2.36\Delta_0 .                                               \tag{5}
$$
For the equality use $q\Delta_0<.58$ to see the ceilings agree. If the integer numerator is one, the ratio of the right side to $\Delta_0$ tends to $s+3(1-1/s)/2>2.36$. Otherwise it is at least $2/.58$.

In normalized coordinates $(i/M,j/k)$, start at $(1/2-z_0/2+1.18\Delta_0,0)$. Take the two segments of slopes $(z_0,\pm1)$ with vertical range $q$, followed by horizontal segments of length $\Delta_0$ to the right. The abscissa gaps from the centers at the half levels are at least $1.18\Delta_0$ modulo one by (5). Normal distances are at least
$$
            \frac{1.18}{\sqrt{1+z_0^2}}\Delta_0>1.021\Delta_0.
$$
Half levels beyond the segment cost at least $1/2$ by height. Both bridges are far from the centers and stay away from vertical mirrors. Take a fixed open disk of starting positions sufficiently close to this start with closures of bridges also missing the horizontal mirrors and with the segments missing all corners. This is possible by avoiding finitely many lines. For $z\to z_0$ and actual bridge length $\Delta$, both paired paths, repeated twice, have center clearance $>1.018\Delta_0$ on this disk. Choose a smaller closed disk inside with positive radius for averaging. Here centers are $(1/2,1/2)+\mathbb Z^2$. We will recover displacements to accuracy
$$
                          G=g+m^\theta(d/m)^2                       \tag{6}
$$
outside center disks of radius $1.015\Delta_0$, allowing a set of exceptions of small total radii.

## 3. Initial coordinates and lines

Use the generic enlargement $\ell'=\ell+O(m^{-4})$, saturation, projections to the mirrors and reflections of [ReflectedFans §1](ReflectedFans.md). We work in a bounded system of periods large enough for all segments and buffers below. All line lengths, counts and radii for exceptional disks are in lattice units unless specified otherwise. For center clearance use normalized coordinates as in §2. The distortion of these coordinates relative to a uniform scaling by $1/m$ is $1+o(1)$.

On the exterior at center clearance at least $.504\Delta_0$ use labels
$$
 Z_{ij}=(i/2,\alpha j),\qquad i+j\equiv e\pmod2,\qquad
               Z_{ij}+u_{ij},\qquad u=(U,V) .
$$
The axis order and parity are supplied by the weighted estimate and lattice matching. Write $\nu=\theta/3$. Off exceptional disks of total radii at most $m^{1-\nu/3}$ we may take
$$
        \sup |u|\le m^\nu d/m,\qquad
        \sum|\Delta u|\le m^{\nu/2}d,\qquad
        E:=\sum|\Delta u|^2\le 2m^{1+3\nu/2}(d/m)^2.                \tag{7}
$$
Here the sums use adjacent labels with both endpoints retained. In particular $E/G\le 2m^{1-3\nu/2}$. For the ordinary steps with unit reference direction $v$ the projection estimate is
$$
                        v\cdot\Delta u\ge-|\Delta u|^2/2.           \tag{8}
$$
This includes all diagonals and horizontal steps on rows $j\equiv e\bmod2$ off horizontal mirrors. For rows of the other parity it also holds on horizontal edges not crossing a vertical mirror.

Here are the adjustments to [TurningPaths §1](TurningPaths.md) giving (7). The lower bound on the weight is needed only on a slightly larger exterior, for example down to $.5035\Delta_0$ by (1). Use covering squares so small that their 40-fold enlargements there have this clearance. The estimates for $D=d\log^A(2+m)$, including period, reflection and rotation comparisons, apply since $D=o(m)$ and both side differences are $o(1)$. The periods are fixed by discreteness. The final dyadic comparison gives total angular error and total absolute changes of order $D\log m$ off the exclusions. At each scale discard tiles whose root mean square bound $e_S$ exceeds $m^{\nu/2}d/m$ and apply the same threshold to the enlarged unit neighborhoods. The sum of the radii of the enlargements is $O(m^{1-\nu/2}\log^{A+1}(2+m))$ by $\sum_S s_S e_S\le C D$ per scale for tile radii $s_S$. Include neighborhoods of the $O(d)$ exceptional stars, wall errors of fixed size and corners as there. All radii may be taken at least one. On retained chains the value discrepancies sum to $O(m^{\nu/2}(d/m)\log m)$, and the correction to align the axes and periods costs $O(D/m)$. These estimates give (7) for large $m$, using the same enlarged unit tile and winding argument as in TurningPaths. The last bound is the product of the absolute sum and twice the supremum. The signs of the two period errors did not enter. Reflection and translation of the exclusions are included. In particular, on moving to other periods the displacements transform by the corresponding reflections and shifts, whose offsets are $O(g)$.

Call a line of the unit lattice in one of the three directions bad if it meets an exceptional disk or if the sum of $|\Delta u|^2$ over its retained edges exceeds $G$. Use only the fixed buffered region and take the union of the resulting bad lists under the finitely many reflections and translations needed; equivalently mark in advance in a larger buffered region. In this line test a center disk does not count as exceptional. By (7) and the line spacing, each direction has at most
$$
                             O(m^{1-\nu/3})                         \tag{9}
$$
bad lines. Include horizontal mirrors in their list. We use a direction and its opposite as one line family. Every segment used on a good line will have the center clearance of (7).


## 4. Good lines and the full-width rows

We prove a pointwise bound first at a vertex for which all three lines are good and the row has parity $j\equiv e\bmod2$. At any center clearance at least $1.012\Delta_0$ such a vertex satisfies
$$
                                |u|\le C G .                       \tag{10}
$$
The need to avoid a logarithmic factor on $g$ in this estimate is the reason for using lines and a bounded number of turns.

### 4.1 Two bands

First take normalized heights in the two bands
$$
                 [.32,.36]\quad\hbox{and}\quad[.64,.68]            \tag{11}
$$
or their reflected copies. On a good full-width row there, $|U|\le C G$ at all sites by (8), since the endpoint values on consecutive vertical mirrors are $0,\ell'-m$ in a fundamental cell. The same is true on the good full-width rows at signed heights of absolute value between $.005$ and $.03$ from a horizontal mirror.

To bound $V$ at a vertex with the three good lines, reflect to the first band. Use a path to its reflection in each horizontal mirror of the cell, heights $j_*=0,k$. Let $\xi$ be the vertical sign of travel and $T=|j_*-j|$. Choose two independent integers $a_1,a_2$ of the parity of $T$ uniformly in $[.010k,.012k]$, and put $\delta=T\bmod2$. Take four diagonal blocks with vertical sign $\xi$ and the following horizontal signs and lengths in row steps:
$$
\begin{array}{c|rrrr}
 \text{sign}&b&-b&b&-b\\
 \text{length}&T-a_1&a_1+a_2&a_1+\delta&T-a_1-a_2-\delta .
\end{array}
$$
For $\delta=1$ take one horizontal step of sign $-b$ **within** the second block after $t$ of its diagonal steps, where $t$ is independently uniform on the even integers in $[.003k,.004k]$. The step corrects the signed horizontal label increment $2b\delta$. This is the four-block path of ReflectedFans without the short blocks and with the horizontal step moved. All blocks have even positive lengths, all cuts including the optional one have the desired parity and the internal cuts are in the indicated mirror bands. The final endpoint is exactly the reflected vertex.

For the upward path choose $b$ as in ReflectedFans, using the abscissa farther from the center at the intervening half level. Before reflection at the other end the two choices are separated modulo one by $(k-2j)/(2m)$, between $.15$ and $.22$ for large $m$. Thus one sign gives fixed clearance greater than $.05$ in normal distance. The last block lies on its reflected line. All internal blocks remain near the mirror and for the descending path there is no intervening half level. These clearances suffice with $l$ large.

The first and last diagonal lines are good. The line of the second block has offset varying with $a_1$, with bounded multiplicity for any value, for both pieces in case of the horizontal step. The line of the third has the same property by varying $a_2$ for fixed $a_1$. This follows since the preceding and new directions are nonparallel. Every internal cut height has point probabilities $O(1/m)$, by one of the independent choices. Thus (9) allows us to require that all lines and all cut rows be good, at probability cost $o(1)$. The site of the horizontal step has point probabilities $O(1/m^2)$ because the two incoming lengths $T-a_1$ and $t$ have this joint bound and the directions are nonparallel. By (7) its expected absolute vertical change on usable steps is at most
$$
                     C m^{-2+\nu/2}d=o(1/m).
$$
The integer $3k^2-4m^2$ gives $g\gg1/m$. There is therefore a successful choice with that change at most $G$. Telescoping (8) on each block, with $|U|\le C G$ at every cut and the stated contribution of the optional step, gives
$$
               \xi\alpha(V_{\rm end}-V_{\rm start})\ge -C G .
$$
Since $V_{\rm end}=2(j_*/k)(\ell'-\alpha k)-V_{\rm start}$, the two choices of mirror prove (10) in (11). All assertions are uniform in the available initial vertices. We did not assume that most vertices on every good row have good diagonal lines simultaneously over the whole system.

### 4.2 Extending from the bands

From the vertex of (10) try each of the four signed diagonal rays to a band (11) in its forward direction, requiring a length of at least $.01$ in normalized height inside the band to choose the endpoint. More precisely, continue to the first band with a remaining interval of length at least $.01$ in that direction, and use that interval. In the parts between half levels, the bands have distance between $.14$ and $.18$ from the half level.

There is at most one signed diagonal ray for which this continuation approaches a center to within $.504\Delta_0$. Indeed crossing a half level, or even approaching it to within $.01$, before the indicated band ends is possible only from within normalized vertical distance $.18$ of that half level. In such a passage the vertical range is at most $.36$ and the horizontal range less than $.22$. There is at most one possible center for all such approaches from the initial point. When the initial point is near a vertical mirror both neighboring centers are too far. A passage through the complementary gap between bands across a horizontal mirror stays away from all half levels. For the possible center, the angular width of directions hitting the disk of radius $.504\Delta_0$ as seen from distance $1.012\Delta_0$ is strictly less than $60^\circ$, even after the $1+o(1)$ change of aspect ratio. This proves the assertion since all six reference directions differ by multiples of $60^\circ$.

On each clear ray the endpoint can have full row parity and all three lines good. Indeed the incoming line is good, and each line of either other family excludes at most one vertex. By (9) and fixed length there are available choices. The bound at the endpoint and (8) give $v\cdot u\le C G$ for the signed direction $v$ at the start. If one ray fails the clearance test, its direction is the sum of a clear diagonal direction and a signed horizontal direction. The horizontal ray as far as its next vertical mirror also misses the center disk, by the angular width just proved. To see the assertion about centers in this horizontal test, the only possible disk before that mirror is in the initial cell, and if the failed ray approached a center then that center is also in the initial cell. In fact the horizontal distance to it at the start is less than $.23$. Projection on the good horizontal line to the mirror gives the required upper bound on that horizontal component. At a mirror one may use the endpoint value itself. Thus all four diagonal projections have the bound, proving (10).

## 5. Controlling the entire tube

We now remove exceptional disks of total radii $O(m^{1-\gamma})$ for some $\gamma>0$ so that
$$
                |u|\le C G\quad\text{at center clearance }
                                     \ge1.015\Delta_0              \tag{12}
$$
at every remaining vertex. It is important here to pass from (9) to disks. Deleting all bad lines could cut every long path of a different direction.

Use the mass of [TurningPaths §3](TurningPaths.md), with the original exceptional disks of §3 above and masses $|\Delta u|^2/G$ at the midpoints of the originally retained edges. Its total is $O(m^{1-\nu/3})$. Use $\beta=\nu/4$ in the local concentration test of that proof, excluding points $x$ with $\mu(B(x,t))>m^{-\beta/3}t$ for some $1\le t\le20m$. The same greedy disjoint selection covers the rejected vertices by disks of total radii $O(m^{1-2\beta/3})$. Include the original exclusions, with their reflected copies.

For any remaining $x$ at the stated clearance, apply the tree of turns there with $\lambda=G$ and terminal length
$$
                        L_*'=\lfloor10^{-5}\Delta_0 m\rfloor .
$$
All points used have clearance at least $1.012\Delta_0$. Recall that one starts with a diagonal $v$ having $v\cdot u(x)\ge |u(x)|/2$ and length $\lfloor m^{\beta/8}\rfloor$. One turns from a segment of length $L$ in its middle third to both directions at angles $\pm60^\circ$ with lengths $L'\le 2m^{\beta/8}L$. Turn on full-width rows off the mirrors if the new direction can be horizontal. Use a geometric sequence with only its last term shortened to $L_*'$. The probability bound for hitting an original exclusion and the expectation of the two squared costs divided by $G$ sum to at most
$$
                        (C/L)\mu(B(x,12L'))=o(1)
$$
as in TurningPaths. Hence a choice works at each step. The same argument handles the initial segment by the mass bound at four times its length. The lengths sum to at most $3L_*'$ before additional turns.

At the terminal length take one further turn with lengths unchanged. Require both new **lines** to be good. Each possible offending line eliminates at most one turning vertex since the two directions at a turn are nonparallel to the original one. This eliminates $o(m)$ choices by (9) among $\gg m$ choices. For any horizontal terminal child take one more such turn to end with two diagonal directions on good lines. On each final segment we can now stop at a vertex of full row parity whose three lines are all good, as in §4.2. The extra lengths stay within the stated clearance and the mass argument uses only the original exclusions even if an interior vertex belongs to a new exclusion. Formula (10) bounds the terminal values. The projection inequality (8) costs at most $G/2$ on each retained segment. Using the sum of the two new directions at every turn gives (12) because the entire tree has size bounded independently of $m$.


## 6. Squared increments and paired paths

In the finite buffered region set the field to zero on the removed disks, inside center disks of radius $1.015\Delta_0$ and outside the rectangle of periods. For this field,
$$
                       \sum|\Delta u|^2\le C mG^2 .                \tag{13}
$$
Indeed on retained edges the sum of the negative parts in (8) is $O(E)=O(mG)$ by (7). The $O(m)$ edges crossing the boundaries of the removed regions or the rectangle cost $O(G)$ each by (12). Artificial horizontal edges and those along horizontal mirrors have the same bound and count. Thus on all three directions the projected absolute changes sum to $O(mG)$ by telescoping the signed changes from zero to zero. Interpolate affinely as in [RowBending §2](RowBending.md). The symmetric gradient has integral norm $O(mG)$ and the weak gradient inequality gives $\#\{|\Delta u|>a'\}\le C mG/a'$ for each $a'>0$. Integrate up to the bound $C G$ to prove (13).

Use the disk of starting points from §2. The lattice path pair for each start consists of $qk$ diagonal steps with horizontal sign positive and vertical sign $\pm$, followed by $(pM-qk)/2$ rightward horizontal steps, repeated twice. The evenness hypotheses ensure integer lengths. Every segment lies in the required clearance. There are $\gg m^2$ such starts of the chosen parity. A disk of radius $R\ge1$ excludes $O(mR)$ starts by line counting, so $o(m^2)$ starts meet a removed disk. Each edge is used with multiplicity $O(m)$ over all remaining starts. Consequently one pair has total squared displacement changes $O(G^2)$ by (13).

The bridges coincide modulo the periods for the two signs. They avoid mirrors, and all diagonals satisfy (8), including the edges meeting a mirror as in DiagonalChannels §4. On each path take the scalar product with its diagonal direction. On a common bridge the two projections add to the horizontal projection. Using the actual net period displacements, adding and dividing by two gives
$$
           (p+s q)\ell'\ \ge\ 2qk+(pM-qk)/2-O(G^2).
$$
The right side before the error is $(p+s q)L_0$. The change of side $O(m^{-4})$ is $o(G^2)$ since $g\gg1/m$. This proves (2).

For the other direction use exactly the two floor sums of DiagonalChannels §2, omitting the closed center disk of radius $.5005\Delta_0$ in place of $.52\Delta_0$. The entire interval of possible discrepancy between their two formulas has length $\Delta$ at the central line and is centered there. Thus the discrepancy for neighboring steps is inside the smaller disk for large $m$ by the strict margin over $\Delta_0/2$. The endpoints of the rectangle, parity and unit edge calculations are unchanged. Expansion of (3) there gives our (3). The movements, including the mesh change after rescaling to the unit square, are $O(g/m)$ uniformly. The highest-$n$ selection at $a=\alpha n/L_*^2$ misses the omitted disk by (1). Its trapezoidal estimate has error $O(1+mg)$, since both mesh changes are $O(g/m^2)$ and there are $O(m^2)$ sites. Equivalently evaluate at a reference rectangular mesh in the unit square and move sites by $O(g/m)$ in the potential sum. The count discrepancy on convex sublevels is $O(m)$ and the $O(1/m)$ level strip and centered-cell estimates of OuterResonance §4 apply as in [RowBending §6](RowBending.md). This gives $d\le C(1+mg)$, completing Theorem 1.

## 7. Choice for a given population

Take $r$ blocks in the interval of possible $m$ given by $\alpha n/m^2\in I$. Use the translated convergent grids of DiagonalChannels §5, each with denominator comparable to the block length, for the rotation by $1/s$. Take grid points at distances between $(C+1)/b$ and $(C+3)/b$ below one, where $b$ is the grid denominator and $C/b$ bounds the error from the actual rotation. The block lengths tend to infinity. This gives $k=2\lceil m/s\rceil$ even and
$$
                             g\asymp r/m .
$$
Use Theorem 1 with exponent $\epsilon/2$ and $\theta=\eta$. For $d\le m^{-\eta}\sqrt{mr}$ both hypotheses hold for large $m$ and $m^\eta(d/m)^2\le m^{-\eta}r/m\le Cg$. Hence for sufficiently large fixed $C_0$ every competitor at side $L_0-C_0g^2$ has
$$
                            d>m^{-\eta}\sqrt{mr}.
$$
This side is in $[m,m+g]$ and is smaller than $L_*$. The increase of the surface term between the two spacings is at most $O(n\sqrt m g)=O(n r/\sqrt m)$ by OuterResonance §5. The bulk term is nonincreasing. The error at $L_*$ is $O(n(1+r))$, absorbed since $m^{-\eta}\sqrt{m/r}\to\infty$ uniformly in the prescribed range. This proves (4). Each spacing is strictly feasible by translating a slightly dilated triangular grid and taking an average count since $\alpha n/\ell^2$ stays below one. The reciprocals approach distinct integers with positive offsets $o(1)$, so the intervals are disjoint. $\square$

## 8. Checks and scope

From the repository root run

~~~sh
python3 scripts/weighted_flux/channels.py
python3 scripts/weighted_flux/clear_channels.py
~~~

The first checks the basic construction and path indexing at the earlier radii. The second checks the arithmetic margins, the new cuts and the location of the extra horizontal step, including its two independent parameters. These finite tests supplement the analytic estimates.

The error $O(G^2)$ allows an improvement from transverse increments exactly at the order of (3). The theorem permits growth of the deficit without widening this error when $m^\theta(d/m)^2=O(g)$. It gives no estimate on the portion of (4) due to continuous motion.
