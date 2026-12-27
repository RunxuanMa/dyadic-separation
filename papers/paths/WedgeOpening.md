# Opening the two passages where the corner regions first meet

Use $s=\sqrt3$, $\alpha=s/2$, $a=\alpha nt^2$, and the value $a_*$ of [MidpointTransition](../square/MidpointTransition.md). Define
$$
    r=(a-a_*)_++t\log n,\qquad j_n(t)=(F_n(t)-F_n(t+))/n^2.
$$

**Theorem 1.** Uniformly for all sufficiently large $n$ and $0<t<T_n$ with $a\le a_*+c$ for a sufficiently small absolute $c>0$,
$$
              0\le j_n(t)\le C\big(t^2 r+t r^{5/2}\big).           \tag{1}
$$
In particular the *unnormalized* jump at $|a-a_*|=O(t\log n)$ is $O(\sqrt n\log n)$. If $a\to a_*$ from above with $a-a_*\gg t\log n$ in the sense of a ratio tending to infinity, then $j_n(t)=o(t(a-a_*)^2)$.

The comparison uses the original number of points, moving only points in two wedges. After the moves there are no contacts from either wedge to its exterior, and the entire configuration belongs to the closure of the strictly feasible set. Small upper bounds on jumps alone give no lower bound on their number.

## 1. A geometric cut

In physical units with separation one write $(x,y)$ for tangential coordinate along the top of the square and depth below it. In one passage consider the wedge
$$
                          |x-b|<y+4 .                              \tag{2}
$$
We use (2) only in the top half of a central strip free of points at intermediate depths. Let $w(y)>0$ be nondecreasing, $w\le3$, and move every point of (2) in the passage to $(x,y+w(y))$. Distances between moved points do not decrease.

For a point inside at depth $y$ and one outside at depth $y'$ let $d_x$ be their absolute horizontal difference. If $d_x\le1$, then
$$
                          d=y'-y\le d_x\le1 .                      \tag{3}
$$
Thus $w(y)=3$ makes the new separation strictly greater than one for every such pair. If instead $w(y)\le1/20$, it is enough that
$$
 w(y)>2d\qquad\text{whenever }0<d\le d_x\le1,\quad
                       \sqrt{d^2+d_x^2}\le 1+1/20 .               \tag{4}
$$
Indeed the change in the squared distance is $w(y)(w(y)-2d)$ and pairs longer than $1+1/20$ retain strict clearance. These tests concern all pairs across the cut, even noncontacts. They allow an upward jump of the function $w$ from a small value to three.

## 2. Choosing a cut and a depth profile

We show that (2) can be opened with total physical displacement at most
$$
                             C H G                                \tag{5}
$$
where the notation is that of [MidpointStrip (1)](MidpointStrip.md). That note is applied to the top wall. Use its rectangle $B$, saturated completion, empirical potential $U$, local threshold $\lambda$ and wall interval $I$. For each $b\in I$ write $h=h(b)$ for the unique depth such that $U(b,h)=\lambda$. Thus $cH\le h\le C_BH/2$. For $|x-b|\le 2C_B H+50$, (3) of that note implies
$$
 \begin{array}{ll}
 f(x,y)\ge c(h-y)-C G,&0\le y\le h,\\
 (\lambda-U(x,y))_+\ge c(y-h)-C G,&h\le y\le C_B H .
 \end{array}                                                      \tag{6}
$$
Here the loss $O(RH)$ from tangential variation is covered by $G$. The entire range of $x$ in (6) is strictly inside $(-L,L)$ on taking $c_0$ small and $n$ large.

Use two tubes
$$
           \big|x-b\pm(y+4)\big|\le 30,\qquad -1\le y\le C_B H .
$$
Record a charge $\eta_T$ at each $z_T$ in their union and $b_e$ at each midpoint of an outer wall switch there, as in MidpointStrip. Write $m_j$ for these charges and $y_j$ for their depths. We may select $b$ so that
$$
 \begin{split}
       \sum_j m_j f(x_j,y_j)&\le CG,\\
       \sum_{\substack{p\in X\cap B\\ |x_p-b|\le 2C_B H+50}}
                                      (\lambda-U(p))_+ &\le C H G . \tag{7}
 \end{split}
$$
Indeed each item in the first sum occurs for a set of $b$ of length at most $120$, and each in the second for length $O(H)$. Average the two nonnegative sums, the second divided by $H$, using MidpointStrip (4) and $|I|\ge cL$.

### Direction control on the two sides

For a crossing pair as in (4) at inside depth $y$, one has
$$
                   d\le C_1\sum_{y_j\le y+10} m_j .               \tag{8}
$$
Here is a justification covering also sites very near the wall. The midpoint of the pair is strictly closer to these two sites than to any other site of the completed packing. Indeed the squared distance to another site is at least $1-(1+1/20)^2/4$ by the parallelogram identity. In the enlarged rectangle the pair is therefore dual to a Voronoi edge. Its midpoint in physical space lies within three in horizontal coordinate of a side line of (2), by (3) and the crossing.

From this midpoint follow the side line towards the outer wall, first joining it by a horizontal segment and extending to the slightly perturbed wall. A connected path of clipped Voronoi edges from the initial edge to an outer switch stays in the union of the cells met by this path. To see this, traverse the boundaries of the successive cells, starting at the midpoint and stopping at first arrival at the wall. Each boundary is connected, successive cells meet, and the first wall arrival along a nonwall edge is a switch. A cell meeting the path has diameter at most two by saturation. No other wall can enter. We may take the edge path simple. At an interior Voronoi vertex the successive dual sides are linked through the triangulated cyclic face. There are boundedly many incident sites, all within one of that vertex. Across a triangle the directions of any two sides differ modulo $\pi/3$ by at most $C\eta_T$, by smoothness near an equilateral triangle and a fixed bound elsewhere. Thus the direction error at the initial edge is bounded by that at the last switch plus the sum of these triangle errors. All the relevant barycenters and the terminal switch midpoint are in the indicated tubes at depths at most $y+10$. Each face can be used with bounded multiplicity since the path is simple. The terminal error is bounded by the switch charge by MidpointStrip §2. This bounds the initial angular error modulo $\pi/3$. By (3) the actual absolute angle to horizontal is at most $\pi/4$, hence at most three times the modular error. This proves (8).

### Integrating the displacements

Choose a large constant $A$ and on $0\le y\le h-AG$ use
$$
              w(y)=\frac1H+3C_1\sum_{y_j\le y+10}m_j.
$$
If this range is empty use no small shifts. On all larger depths use $w(y)=3$. By (6)–(7), for $A$ sufficiently large every small shift is at most $1/20$ and every charge used there satisfies $f(x_j,y_j)\ge c'(h-y_j)$ with $h-y_j\ge 20$. Thus (4) follows from (8). In every unit depth interval the wedge contains $O(H)$ sites by packing. Interchanging the sum over small shifts with the charges gives total displacement bounded by
$$
        C H\left(1+\sum_{y_j\le h-AG+10}(h-y_j+12)m_j\right)
                               \le CHG .                           \tag{9}
$$
In particular one retains the distance-to-level weight when integrating the angular estimate. Using only the worst error at each depth separately would introduce a logarithm.

For the large shifts, the band $h-AG\le y\le h+A'G$ contains $O(HG)$ wedge sites by separation. Each deeper site has $(\lambda-U)_+\ge1$ by (6) for large $A'$, so again there are at most $CHG$ such sites by (7). This proves (5). All sites in the wedge in the top half of $|x|\le L$ have depth at most $C_BH/2$, and the wedge at these depths has ample room horizontally in the strip. Hence shifting by up to three is possible and a site interacting with any such shift can only be in this same passage.

## 3. Strict competitors in the whole square

Apply the same construction independently at the bottom, allowing a different $b$. All pairs across the two cuts are strictly separated. No contact component of the new configuration joins the left wall to the right wall. In detail, each moved subset is isolated from its complement and misses both walls. Outside these subsets and in $|x|\le L$, all sites lie either near the top or near the bottom, with no contacts between these two groups. In either group the sites on opposite sides of its wedge differ in $x$ by at least eight. The two left groups can attach only to the region $x<-L$ and the two right groups only to $x>L$, with the same conclusion for paths going out and back into the strip. This proves the component assertion without requiring the two cuts to line up.

For each component, increase horizontal distances by a factor $1+\varepsilon$ about the vertical wall it meets, choosing either if it meets neither. This stays in the square for small enough $\varepsilon>0$, expands all nonvertical contacts and retains strict distances between components. Then make arbitrarily small tangential perturbations inside the square with all horizontal coordinates distinct, retaining every strict inequality. The previously vertical contacts have vertical difference exactly one and now have strictly greater length. This proves membership in the right trace as $\varepsilon\downarrow0$, even for disconnected contact graphs and contacts at corners.

Start with a closed maximizer. A physical displacement of length $u$ costs at most $(n-1)u/\ell$ in the original score by the triangle inequality. Thus
$$
                   j_n(t)\le C\,HG/(n\ell).
$$
By MidpointTransition we may assume $a\ge a_*-C t\log n$ as otherwise there is no jump. Choose $R^2$ a sufficiently large fixed multiple of $r$ and use $n\asymp\ell^2$, $H=\ell R^2$, $G=1+\ell R^3$. This proves (1). $\square$

## 4. Implication for loss accounting

For comparison with [NeckBudget, Theorem 1](https://github.com/RunxuanMa/dyadic-separation/blob/544edbc/papers/bulk-jumps/proofs/NeckBudget.md), use $z=\tfrac12\log a$, $z_*=\tfrac12\log a_*$ and $\delta\to0$ with $\delta n^{1/4}\to\infty$. On $[z_*,z_*+\delta]$ every jump has normalized mass $O(n^{-1/2}\delta^{5/2})$. Thus, if a fixed positive fraction of the cubic total in that theorem comes from jumps, their number in this interval is at least $c\sqrt{n\delta}$. The continuous contribution from forces carried all the way between opposite walls has not been excluded. Theorem 1 here makes no assumption on this contribution and does not use the cubic law.
