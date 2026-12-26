# Turning a diagonal path around small exceptional sets

This note proves a power-scale version of [ReflectedFans](ReflectedFans.md). We use the same $a,\alpha,\ell,X,\mathcal B_n,d$, measuring lengths in the square of side $\ell$ except for the spacing and distance sum. Our notation $O_\epsilon$ allows dependence on a fixed exponent $0<\epsilon<1$. We will choose $1-\delta_\epsilon\le a\le1$ with a sufficiently small constant $\delta_\epsilon>0$.

**Theorem 1.** Let $m,k$ be positive integers and
$$
    0\le m-\ell\le m^{-\epsilon},\qquad
    |g|\le m^{-\epsilon},\qquad g=m-\alpha k .
$$
For every sufficiently large $m$, if $d\le m^{1-\epsilon}$ then
$$
            g\ge-o(1/m),\qquad
            m-\ell\le C_\epsilon(g_++1/m)^2.                      \tag{1}
$$
In particular $g>0$. The conclusion holds for arbitrary sets of separation at least $1/\ell$ in the original square.

**Theorem 2.** For every sufficiently large integer $n$ and every integer $1\le r\le c_\epsilon n^{(1-\epsilon)/2}$ there are $r$ different integers $m\asymp\sqrt n$ satisfying
$$
     F_n(1/m)-F_n\!\left(\frac1{m-C_\epsilon' r^2/m^2}\right)
                                    \ge c_\epsilon' n^{(3-\epsilon)/2}.
                                                                    \tag{2}
$$
The intervals are interior and disjoint, each of width $O_\epsilon(r^2/n^2)$. Thus there can be $n^{1/2-o(1)}$ separate losses each at least $n^{3/2-o(1)}$ for every sufficiently large population, by diagonalization. The sum of the losses has exponent two, and one may use intervals of total width $o(n^{-1/2})$. They can include continuous loss. No estimate for the number of true right drops follows just from these assertions.

### Main observation

A displacement is propagated along a good directed edge by a one-sided projection inequality. A path with direction $v$ can be replaced at any vertex by **two** paths, one turning through $60^\circ$ and the other through $-60^\circ$. The two new unit directions add to $v$. Only a bounded number of successive replacements will be used, depending on $\epsilon$. At each replacement the new paths can be longer than the previous one by a factor growing as a positive power of $m$. The cost is controlled by the total radii of the disks where this procedure fails.

The proof has three stages. First localize the lattice coordinates up to exceptional disks. Next reduce the displacement bound by sending paths to rows on which the reflected estimates work. Finally use the determinant estimate of ReflectedFans.

## 1. Initial coordinates with a bound on the sum of the radii

Use the lattice coordinates, perturbation to $\ell'$, reflection and notation of [ReflectedFans §1](ReflectedFans.md). Keep its indices
$$
     Z_{ij}=(i/2,\alpha j),\qquad i+j\equiv e\pmod2,\qquad
     u=(U,V).
$$
For clearance from the centers $(1/2,1/2)+\mathbb Z^2$ we always use normalized coordinates $(i/(2m),j/k)$. Distances between lattice vertices used in path estimates are in the original triangular lattice. Converting between these two metrics costs a factor $m$ up to absolute multiplicative constants.

Fix a small radius $r_0>0$ to be chosen later. Work on the lifted lattice, outside the open disks of normalized radius $r_0$ about the centers. As usual only a fixed number of periods are needed. All exceptional disks can be repeated by the two periods and the reflections. We give bounds on their radii in any fixed bounded number of periods, using radii at least one in lattice units. Take $\delta_\epsilon$ sufficiently small that the weight is bounded below at distance at least $r_0/10$ from the centers. The only dependence on the continuous hole will be through this lower bound.

Except on disks of total radii at most $m^{1-\epsilon/3}$, for $m$ sufficiently large we can use the projected reflected sites at the labels with
$$
   |u|\le m^{-\epsilon/3},\qquad
   \sum_{\rm usable\ edges}|\Delta u|\le m^{1-3\epsilon/4}.         \tag{3}
$$
An edge is usable in this sum if both endpoints are outside the disks and in the region under consideration. The usual inequalities
$$
                 v\cdot\Delta u\ \ge\ -|\Delta u|^2/2               \tag{4}
$$
hold for every oriented usable diagonal step of unit direction $v$, and for every usable horizontal step on a row of parity $e$ off the dense horizontal mirrors. We may count the other horizontal edges in (3) without using (4) on them.

Here are the details of the change from the area estimate of ReflectedFans. In the construction of its §1 we use a connected covering by squares with fixed clearance, now with radii depending on $r_0$. We have $D=d\log^A(2+m)=o(m)$. The period comparison and mirror corrections still apply since both $m-\ell$ and $|m-\alpha k|$ tend to zero. In particular the integer periods and the parity labels are fixed as there. In the dyadic subdivision in §1.1 discard a tile if its root mean square **bound** $e_S$ exceeds $m^{-\epsilon/2}$. The sum of the radii of disks covering the discarded tiles is
$$
                 O_{r_0}(m^{\epsilon/2}D\log m),
$$
by the estimate $\sum s e_S\le C_{r_0}D$ per scale. This includes fixed unit enlargements. At the unit scale also discard fixed neighborhoods of the exceptional stars and triangles of error larger than $m^{-\epsilon/2}$, costing $O_{r_0}(m^{\epsilon/2}d)$. For remaining points compare successive isometries on the nested tiles as in (3) of LatticePhases. The error in value modulo the lattice at the point, after the rotations are aligned, is at most $C(e_S+e_{\rm parent})$ at each step. It sums to $O_{r_0}(m^{-\epsilon/2}\log m)$ including the top correction $O_{r_0}(D/m)$. At unit scale one may compare the affine map of any triangle meeting a retained unit tile by using a fixed enlargement. More precisely, discard unit tiles on which the sum of triangle errors in a radius-100 neighborhood exceeds $m^{-\epsilon/2}$, at the same cost by bounded overlap. Compare the first-order isometry on a single triangle to all the triangles meeting that tile by the bounded patch argument in [LatticePhases §5](LatticePhases.md). It agrees with the chosen tile isometry to $O(m^{-\epsilon/2})$ by the isometry comparison and the root mean square bound. This controls both values and rotations uniformly there. The same winding number and separation argument as in ReflectedFans §1.2 now identifies the vertices with the desired error. Reflections and period shifts respect the identification, since the discrepancies are $o(1)$. The first estimate in (3) follows.

The integral estimate (5) of ReflectedFans for the angular discrepancy on retained tiles is $O_{r_0}(D\log m)$, by the same sum over scales. The adjacent vertex estimates, integrated on whole incident triangles outside fixed enlargements of discarded tiles, give the same bound for the sum in (3). This proves (3) for large $m$, with room in both exponents. The projection and separation checks of ReflectedFans give (4). We work on fixed bounded systems of periods large enough to include all paths and their endpoint comparisons. Equivalently use the periodic copies, with the displacement translated by the period errors on each copy. All bounds below concern only boundedly many periods. In (3) one can include any such fixed finite enlargement.

## 2. Obtaining good complete rows

Set $G=|g|+1/m$. Suppose, outside normalized center disks of radius $r$ and exceptional disks of total radii at most $m^{1-\gamma}$ with fixed $0<\gamma\le\epsilon/3$, that
$$
                |u|\le H,\qquad H\ge G
$$
and that we retain (3) for the sum of absolute edge changes. Use a bound $H$ tending to zero. We will take $r$ sufficiently small, say below $10^{-6}$. Let
$$
                  \lambda=G+H m^{-\epsilon/2},\qquad
                  E=\sum_{\rm usable\ edges}|\Delta u|^2 .
$$
We have
$$
          E\le 2H m^{1-3\epsilon/4},\qquad
          E/\lambda\le 2m^{1-\epsilon/4}.                         \tag{5}
$$
The issue is that even the first bound for $E$ can be large. It will only be used relative to $\lambda$.

For all rows of parity $e$ at normalized vertical distance at least $10r$ from the half levels, with at most
$$
                   O_r\big((m^{1-\gamma}+E/\lambda+1)\log m\big)
                                                                    \tag{6}
$$
exceptions, the whole row is available and satisfies
$$
         |U|\le C\lambda,\qquad
           -C\lambda\le V\le\ell'-\alpha k+C\lambda.              \tag{7}
$$
The same argument gives errors $o(1/m)$ on all but $o(m)$ of these rows in the basic strip $k/10\le j\le k/8$ once $E\le m^{-\xi}$ for fixed $\xi>0$. For the latter assertion use $m^{-1-\xi'}$ in the exceptional row count in place of $\lambda$, with any $0<\xi'<\xi$.

We prove (7) first between normalized heights $0$ and $1/2-10r$. Use (9) of ReflectedFans for a complete row. The number unavailable in this range, or in any of the regions used for cuts, is $O(m^{1-\gamma}+1)$, since a disk of radius $R\ge1$ meets $O(R)$ rows. The sum of the upper bounds for the absolute horizontal displacement on the available rows is $O(E+m^{-3})$, using (4) and $\ell'-m\le O(m^{-4})$.

Use the paths of ReflectedFans §2 with two changes. Take the initial and final short lengths $h$ to be the largest sum $2+4+\cdots+2^v\le rk/100$. For a starting height $j/k\ge1/10$ the two target mirrors are still $0$ and $k$. If $0\le j/k<1/10$ take the target mirrors to be $-k$ and $k$ instead. Their displacements are $-(\ell'-\alpha k)$ and $\ell'-\alpha k$. Thus for the latter rows the lower bound in (7) can incur $|\ell'-\alpha k|$. We verify below that this additional term is $O(\lambda)$. All lengths $T$ are now bounded below by $k/10$, as required by the switch construction. The three internal cuts are in full-width regions near the target mirror. The dyadic cuts have distance at least $9r$ from half levels. A cut on a mirror counts as unavailable.

For each needed half level, one of the two initial long directions has adequate clearance. For the upward path the two choices at $k/2$ are separated along the abscissa circle by at least $10r$, since the unreduced difference is $(k-2j)/(2m)$ between $11r$ and $.59$ for large $m$. Its better choice has gap at least $5r$, and the first $h$ steps perturb this by less than $r/10$. The normal distance to the line still exceeds $r$ with room. For the downward path reaching $-k$, the analogous difference at $-k/2$ is between $.57$ and $.70$, also sufficient. The path to zero from the original strip has no half level to meet. These checks apply also after reflection.

For a short block path, the effect of a disk of radius $R$ is bounded by
$$
            C\min\left(1,\frac{R}{1+|j-y_c|}\right)
$$
in probability, where $y_c$ is its center in row indices. Indeed at the row nearest its center, clamped to the interval of short blocks, a path hitting the disk must be within $C R$ of its abscissa. Unless the starting row is within $C R$, the depth there is comparable to $|j-y_c|$ if a hit is possible. Use the point probabilities in ReflectedFans §2. The bound sums over starting rows to $O(R\log m)$. Use the reflected centers for the final blocks. In the middle the probability is $O_r(R/m)$ since, conditional on the two random cut heights, the path is translated by the first random offset, and any disk restricts that offset to an interval of length $O(R)$ at the nearest row. The optional extra horizontal step changes the bound by only a fixed factor.

For good edges and cuts, the costs in (11) of ReflectedFans summed in expectation over starting rows are $O_r((E+m^{-3})\log m)$, except for the optional horizontal step. For that step use its probability $O_r(1/m^2)$ per edge and the **first power** sum in (3), giving $O_r(m^{-3\epsilon/4})$ over all starting rows. Since $\lambda\ge1/m$, its exceptional count is $O_r(m^{1-3\epsilon/4})$, absorbed by (6). The bounds are uniform over all vertices of each starting row. Markov's inequality as there proves the estimates relative to the chosen mirrors.

In the basic strip this gives $\ell'-\alpha k\ge-C\lambda$, and $\ell'-\alpha k\le g+O(m^{-4})\le C\lambda$. Thus $|\ell'-\alpha k|\le C\lambda$, which gives $|V|\le C\lambda$ also on the rows using the lower mirror $-k$. The other rows in boundedly many periods follow by reflection and translation. For horizontal translations $|\ell'-m|\le C\lambda$ follows from the endpoint bound on any one good row. Accordingly the version of (7) used throughout the larger system is **$|u|\le C\lambda$**, with the signed bounds in (7) used on the basic strip. The stronger assertion for that strip follows by the same estimates with $m^{-1-\xi'}$ in place of $\lambda$, reducing $\xi'$ below $3\epsilon/4$ if necessary. In this assertion only (6) and the signed bounds for the basic strip are needed.


## 3. Enlarging the displacement estimate from rows to the exterior

We now show that off center disks of radius $1000r$ and a new set of disks of total radii at most $m^{1-\gamma'}$, for some $\gamma'>0$ depending on $\gamma,\epsilon$,
$$
                         |u|\le C_{r,\gamma,\epsilon}\lambda.       \tag{8}
$$
This is the step allowing a repeated improvement of (5).

### 3.1 Points of small local cost

Take a measure $\mu$ with mass $R$ at the center of each exceptional disk of radius $R$ and mass $|\Delta u|^2/\lambda$ at the midpoint of each usable edge. Use boundedly many periods including a buffer for the paths below. With
$\beta=\min(\gamma,\epsilon/4)$
its total mass is at most $C m^{1-\beta}$ by (5). Exclude lattice vertices $x$ for which, in the triangular lattice metric,
$$
            \mu(B(x,t))> m^{-\beta/3} t
                      \qquad\text{for some }1\le t\le 20m .         \tag{9}
$$
For each such vertex take one witnessing ball. Select disjoint balls greedily in decreasing radius. Their triples cover the rejected vertices and have total radii $O(m^{1-2\beta/3})$, since the selected balls are disjoint. We may add the old disks as well, symmetrize in the mirrors, repeat periodically and use $\gamma'=\beta/2$ for large $m$. In doing so one can make the exclusion in one period with all nearby copies included in $\mu$, using the translated or reflected exclusions for any other period. We prove (8) for any vertex $x$ outside these disks with the required clearance.

### 3.2 A finite tree of turns

Set $L_*=\lceil100rm\rceil$. Make an increasing list of integer lengths starting at $\lfloor m^{\beta/8}\rfloor$, growing by a factor $m^{\beta/8}$ up to integer rounding, and ending at $L_*$, shortening only the final factor as necessary. The number of levels is bounded by a constant depending only on $\beta$, and the sum of lengths is at most $3L_*$ for large $m$. For each length after the first the sum of earlier lengths is at most twice its predecessor, by geometric growth before the last factor. All paths below stay within $4L_*$ of $x$, so they have the clearance of §2 since $x$ has clearance $1000r$. A segment is acceptable if it avoids the old exceptional disks, does not use any artificial horizontal step or step on a dense mirror, and has sum of squared displacement changes at most $\lambda$.

Choose a unit diagonal direction $v$ with $v\cdot u(x)\ge |u(x)|/2$, using the four signed diagonal directions. Its segment of the first length is acceptable. In fact by the failure of (9), a ball centered at $x$ of radius four times that length has $\mu$ mass $o(1)$. An old disk of larger radius reaching the segment would itself violate the local estimate, by using a radius at most three times its own radius. The same observation below rules out very large disks not counted inside the indicated balls. All old radii are $o(m)$.

Suppose an acceptable segment in direction $v$ of length $L$ has been found, and let $L'$ be the next length. We will continue from a vertex $z$ between one third and two thirds of the way along the segment. At that vertex take **both** directions $v_1,v_2$ making angles $\pm\pi/3$ with $v$. They obey
$$
                            v_1+v_2=v .                            \tag{10}
$$
If a new direction is horizontal, require the turning vertex to be on a row of parity $e$ off horizontal mirrors. This is possible at a positive fraction of the choices since the incoming direction is diagonal. If the incoming direction is horizontal, both new directions are diagonal and no parity restriction is needed.

Choose uniformly from these $\gg L$ vertices. In each new direction the segments of length $L'$ lie on distinct parallel lines with spacing bounded below. A disk of radius $R\ge1$ can therefore be encountered with probability at most $C R/L$, and any particular edge with probability at most $C/L$. The segments lie within $4L'$ of $x$. Every disk meeting them has center within $10L'$ of $x$, since otherwise its radius is comparable to or larger than the distance to $x$, contradicting the small local cost at that scale. Consequently the sum of the two failure probabilities for hitting disks and the two expected squared costs divided by $\lambda$ on usable edges is at most
$$
              \frac C L\mu(B(x,12L'))\le C m^{-\beta/3} L'/L=o(1).
$$
There is thus a choice for which both outgoing segments are acceptable. Only individual acceptability is required, even for paths meeting each other. Continue at both children. The same argument allows one further turn with $L=L'=L_*$ at any horizontal terminal segment.

All terminal segments now point diagonally. Each passes through a good row of §2, since it meets $L_*+1$ consecutive row levels, the required parity holds at half of them, and the omitted regions at half levels have at most $20rk+O(1)$ rows in any interval this short. The additional exceptional count (6) is $o(m)$, while $L_*\ge100rm$ and $k/m\to2/\sqrt3$. Stop at such a row. At its terminal vertex $z$ we have $|u(z)|\le C\lambda$.

Along each retained initial part of a segment with direction $v$, (4) gives
$$
               v\cdot u(\text{start})\le v\cdot u(\text{end})+
                                             \lambda/2.
$$
At a turn use (10) at the common vertex. Adding over the finite tree gives $v\cdot u(x)\le C_{r,\beta}\lambda$ at the root. The number of summands can grow with $1/\beta$ but is independent of $m$. This proves (8), including points on incomplete rows. There is no assumption on the relative positions of the defects or on how the paths fragment the exterior.

## 4. Iteration and bending

Set $N=\lceil 3/\epsilon\rceil+3$, and choose $r_0$ so small that $1000^N r_0<10^{-6}$. The constants in §1 and the permissible $\delta_\epsilon$ can now be fixed. Apply §§2–3 at most $N$ times, multiplying the exclusion radius for the center by $1000$ each time, and changing $\gamma$ as in §3.1. The radii bound remains a strict power saving at every one of these finitely many stages. If needed take a fixed number of extra periods initially and shrink this number at each stage to supply the paths for the next. Reflection about an integer vertical or horizontal mirror uses index positions that are multiples of $2m$ or $k$, respectively.

Starting from $H_0=m^{-\epsilon/3}+G$, take
$$
             H_{j+1}=C_\epsilon (G+H_j m^{-\epsilon/2})
$$
with a constant large enough for all these finitely many steps. Since $G\ge1/m$ this gives $H_N=O_\epsilon(G)$. The absolute sum in (3) applies at every stage since we remove vertices and keep their original displacements elsewhere. At the last stage we therefore have
$$
              \sup |u|\le C_\epsilon G,\qquad
              E\le C_\epsilon G m^{1-3\epsilon/4}=o(mG).           \tag{11}
$$
By (11) and the reflected paths in the basic strip, the error relative to **each** mirror on most rows is $o(G)$. Indeed repeat the proof of (6)–(7) with tolerance $Gm^{-\epsilon/4}$, so that $E$ divided by the tolerance is $O_\epsilon(m^{1-\epsilon/2})$, and the optional step costs $O(m^{1-\epsilon/4})$ exceptions or fewer. It follows that $g\ge-o(G)$. For $g<0$ this implies $|g|=o(1/m)$, excluded by the integer norm $|4m^2-3k^2|\ge1$. This proves the sign assertion.

Use §3 of ReflectedFans with (11) in place of the smaller energy bound (7) there. Here are the details concerning larger exceptional disks. In $k/10\le j\le k/8$ each disk of radius $R$ affects $O(R)$ rows and $O(R)$ entire diagonal lines per direction. Keep the slabs of consecutive available rows of parity $e$ with no disk meeting the intervening rows. We may discard all rows whose levels meet a disk at all, in a period, and lose $o(m)$ rows. There are still $\gg m$ complete rows with neighboring triangles. Bound (12) there follows from the supremum in (11). For the signed telescoping on diagonals it is necessary to count **gaps met along a path**, since using the number of bad vertices can cost too much. Mark the whole interval of row indices of every disk (rounding outward) as unavailable before making the slabs. A disk then belongs to a single gap between slabs, or to the discarded end regions. Remove singleton slabs and keep gaps as the complementary intervals between retained slabs. Hence at most $O(R)$ replacements per disk are needed on all the diagonal paths, by the line count. This gives a total of $o(m)$ replacements, each costing $O_\epsilon(G)$. On remaining edges the sum of negative projected changes is bounded by $E/2=o(mG)$, except on artificial horizontal edges where it is $O_\epsilon(mG)$ in all by (11). The signed changes telescope as in ReflectedFans, and the total absolute projected change is $O_\epsilon(mG)$. The horizontal signed sum per period is bounded above by $O(m^{-4})$.

The determinant identity and the boundary estimate of ReflectedFans §3.2 now apply unchanged, using $|\ell'-m|\le C_\epsilon G$ from the endpoints of complete rows. They give $\int V_x^2\le C_\epsilon mG^2$ over all retained slabs in one horizontal period. Some complete row has squared vertical increments summing to $O_\epsilon(G^2)$. Its physical steps are of length at least one, so $m-\ell\le C_\epsilon G^2$. Since $g>0$, this proves (1). $\square$

## 5. The loss estimate

Restrict $m$ to $1-3\delta_\epsilon/4\le\alpha n/m^2\le 1-\delta_\epsilon/4$, and use the $r$ consecutive blocks as in [OuterResonance §5](OuterResonance.md). This gives distinct integers $m$ with $0<m-\alpha k\le C_0 r/m$ where $k=\lfloor m/\alpha\rfloor$. The grid estimate there requires only that each block length tend to infinity, which holds here. Use $c_\epsilon$ sufficiently small to ensure $C_0r/m\le m^{-\epsilon}$. The high-potential lattice selection gives
$$
                    F_n(1/m)\ge\mathcal B_n(m)-C_2 n(1+r)
$$
as in OuterResonance §4. That calculation extends from $R\le\sqrt m$ to $R=o(m)$ since the row mesh is exact, the top missing height in the unit square is $O(R/m^2)$ and costs $O(R)$ in the trapezoidal sum. The count discrepancy on convex sublevels remains $O(m)$ and the spread density error is $O(1/m)$.

Take $\ell=m-C_\epsilon' r^2/m^2$ with $C_\epsilon'>C_\epsilon(1+C_0)^2$. Then $m-\ell\le m^{-\epsilon}$ for all sufficiently large $m$. By (1) every competitor has $d>m^{1-\epsilon}$. The bulk energy is monotone in the required direction. The possible increase in the surface term is at most
$$
        C n m\left(\frac{m-\ell}m\right)^{1/2}
                               =O_\epsilon(n r/\sqrt m)
$$
by the square-root continuity from OuterResonance §5. Choose $c_\epsilon$ sufficiently small to absorb $C_2(1+r)$ in $m^{1-\epsilon}-1$. This proves (2). Interior feasibility and disjointness follow as before since $a$ is bounded away from one and $C_\epsilon' r^2/m^2=o(1)$. $\square$

For the version with exponents tending to their limits, use a sequence of fixed positive $\epsilon$ decreasing to zero, and increase the population threshold at each stage so that fixed constants in the estimates cost at most another $\epsilon$ in the exponents. The total width with $r=\lfloor c_\epsilon n^{(1-\epsilon)/2}\rfloor$ is $O_\epsilon(n^{-(1+3\epsilon)/2})$. The sum of the losses is bounded above by $O(n^2)$ by monotonicity and the square diameter.

## 6. Consequences for continuous motion

With the pressure $p=-tF_n'(t)/n^2$ of [ContactRotation](../square/ContactRotation.md), the contribution of $p\le P$ on one interval in (2) is at most $C_\epsilon P n^{1/2} r^2$, by its logarithmic width. Consequently at least half its stated loss is due to genuine drops or to regular points with
$$
                    p\ge c_\epsilon'' n^{1-\epsilon/2}/r^2 .
$$
For fixed $r$ the necessary pressure on the continuous part in the absence of jumps must therefore reach $n^{1-o(1)}$ in each of the selected intervals after diagonalization. Equation (3) of ContactRotation and the boundedness of its $q(X)$ then require some contact angle with absolute derivative in $\log t$ at least a constant times the square root of that pressure. These conclusions still permit a very rapid continuous change of a small part of a maximizing configuration. In particular none of the spatial summations above justifies setting that contribution to zero.
