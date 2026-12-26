# A weighted four-window inequality

This supplement proves the finite-dimensional inequality used in [the packing argument](MovingPeak.md). The numerical search for weights is separate from their verification. All displayed constants below are exact.

## 1. Windows and tests

Put
$$
 z=(9+\sqrt3)/39,\quad e=4z-1,\quad L=1-3z,\quad
 K=1/e,\quad\theta=39/(4\sqrt3),\quad g=2\theta K,
$$
$$
 t_0=L/2,\quad t_1=t_0+1/10000,\quad t_2=1/4-z/2,\quad
 r=\sqrt2-1,\quad p=1-r,\quad
 D(t)=K-g(L-e+2\min(t-t_0,1/10000)).
$$
Here $p^2=2r^2$. The letter $t$ in this supplement is a **phase**, $t_0\le t\le t_2$.
Use the four sites
$$
 t,\quad t+z,\quad 1-t-z,\quad 1-t .
$$
A window starting at $x$ has length $z$. The open low regions have one site in the window. The high regions have two. For the purpose of grouping indices use the closed set
$$
 H=[t-z,-t]\cup[1-t-2z,t+z]\pmod 1 .
$$
This includes a singleton when $t=t_0$. Window endpoint conventions on finite sets have no effect on integrals.

A test $a$ is a nonnegative step function on the circle, of integral $K$, with
$$
 w(x)=\sum_{i=0}^3 a(x-iz)\le g,\qquad w=0\text{ on the high regions}.
$$
Thus $a$ uses only starts of four consecutive low windows. These cover a full turn with one extra arc of length $e$ containing no site. The weight
$$
 C(x)=\int_{x-e}^x a(s)\,ds
$$
has mean one, vanishes at all four sites and is Lipschitz. We use only tests with a uniformly bounded number of intervals. In particular $C'$ has bounded variation uniformly.

Fix any $y$ and let $y_j=y+jz$ modulo one. Put
$$
 c_j=C(y_j)+C(-y_j),\qquad f(u,v)=u^2+v^2-uv-v.
$$
Let $u_j,v_j$ be two nondecreasing sequences in $[0,1]$ going from zero to one, with summable tails at both ends. Assume
$$
 u_{-1}\le1/2\le u_0,\qquad v_{j+1}\ge u_j\quad(y_j\notin H).       \tag{1}
$$

**Path bound.** There is a test with
$$
                   \sum_j c_j f(u_j,v_j)\le D(t)p^2 .             \tag{2}
$$
At $t=t_0$, except for a finite set of $y$, if no test gives strict inequality then the sequences have one of two forms. In the first, $u_j$ is zero for $j<0$, $u_0=p$, $u_j=1$ for $j\ge1$, and $v_j=u_{j-1}$. In the second, $u_j=0$ for $j<-1$, $u_{-1}=r$, $u_j=1$ for $j\ge0$, and again $v_j=u_{j-1}$.

We give two additional details about uniformity, needed when using (2) on a varying grid.

* If the sequences are constant zero and one outside $[-R,R]$ and the second condition of (1) has an additive error $\eta$ on the right, the upper bound increases by at most $O(\eta+R\eta^2)$ for $R\ge 20$.
* On convergence of $t,y$ and pointwise convergence of the sequences to sequences as in (1), with uniformly bounded sums of tails and $\eta+R\eta^2\to0$, the preceding equality restriction holds also when the upper bound cannot be reduced by any fixed positive amount. In this assertion take the limit $t=t_0$ and omit the finite exceptional set of limiting $y$.

## 2. Reduction of the two sequences

Link $j$ to $j+1$ when $y_j\in H$. A block has at most two elements, since $H$ and $H+z$ are disjoint. Its coefficient is the sum of its $c_j$'s. For any block this is at most $2K$, by disjointness of the two length-$e$ arcs for consecutive indices, separately on each reflected side. Any 11 consecutive indices have coefficient sum at least $2K$. Indeed the cyclic gaps of $0,z,\ldots,10z$ are $e$ and $L-e$ (sort the indices in the order $0,4,8,1,5,9,2,6,10,3,7$), and $0<L-e<e$.

For a block let $b$ be the last $u$ of the preceding block and $a_*$ the last $u$ of this block. At each index of this block,
$$
 f(u_j,v_j)\le f(a_*,b)=(a_*-b)^2-b(1-a_*).                    \tag{3}
$$
In fact $v_j\ge b$, and $f(u,v)$ is convex in $v$, with $f(u,1)=f(u,u)\le f(u,b)$ for $b\le u$. The last expression increases with $u\ge b$. With error $\eta$ use $\max(0,b-\eta)$ instead of $b$. In particular, if the negative term is discarded, the upper bound is $(a_*-b+\eta)^2$.

Number the block containing index 0 as the pivot. Write $l,h$ for total increases of the block levels strictly to its left and right. Both are in $[0,1/2]$. The pivot gives coefficient times $(1-l-h)^2-lh$. On either side, let $s$ be the mass remaining before a block, $d$ the mass remaining after it, going outwards. The factor for the block is
$$
                    (s-d)^2-d(1-s).                             \tag{4}
$$
This works on the left as well as the right.

For the finite calculation use indices $-19,\ldots,19$. At any vertex of the phase subdivision below use the **closed** grouping there, which can add links. For the interior of a cell all links required there are still present at each vertex. We explain below how to combine the resulting tests. For a side with remaining mass $s\le 1/2$, after at most two individually treated blocks, list the remaining finite block coefficients as $B_1,\ldots,B_m$. The entire contribution still to be treated is bounded above by
$$
 \max\left(0,\ \max_{1\le i\le m}\left[
          B_i s^2-(B_1+\cdots+B_{i-1})s(1-s)\right]\right).       \tag{5}
$$
Here is a proof that also handles the truncation at the last block. Omit that last block from individual control, since a link may continue past the cutoff. All blocks beyond the individually controlled part, starting with this last block, contribute at most $2K$ times the square of the remaining mass, by (3) and the block coefficient bound. The preceding list, excluding the last block, contains at least 11 indices even after the two possible initial blocks have been treated. This is checked at each vertex. Thus the sum of its coefficients is at least $2K$. Maximize the resulting upper bound over the ordered remaining masses. It is convex, since the quadratic part of (4) is $s^2-sd+d^2$. The vertices put the full mass at a single block or beyond the list. In the latter case the resulting bound is at most $2Ks^2-2Ks(1-s)\le0$. This proves (5). With errors, the fixed finite part costs $O(\eta)$ more. In the discarded tail, summing squares with $\eta$ added costs $O(\eta+R\eta^2)$ more since the increments sum to at most one. One may use the actual grouping beyond the cutoff, breaking the last link from the individually treated part if it was absent at the vertex. If the last block starts at a new index, its preceding break is a genuine break in the cell as well.

## 3. Phase subdivision and path coordinates

Starting from $x\in H$, let $d$ be the first positive return time under addition by $z$. Up to endpoints $d$ is 7, 9 or 11. The possible starts of four consecutive low windows in this column are $x+iz$, $1\le i\le d-4$. The column description covers the circle up to a null set, by recurrence of irrational rotation or by disjointness and the total length check below.

Partition the base $H$ at all its endpoints translated backwards $0,\ldots,11$ times, and at
$$
                      \pm y_j-iz,\qquad |j|\le19,\quad 1\le i\le11.
$$
These cuts fix both the return type and the contributions of every start to every listed coefficient, since $e=4z-1$. On a base piece of length $b$ choose nonnegative integrated weights $a_i$ with every four consecutive weights summing to at most $gb$ (including shorter end segments). The density on the corresponding start interval is $a_i/b$. Consecutive columns along an orbit are separated by a high window, so these are exactly the required upper bounds. One unit of integrated weight at start $s$ contributes to $c_j$ the number of $\{y_j,-y_j\}$ in $[s,s+e]$, counted with multiplicity. All these numbers are constant within one base piece. Pieces with identical lists can be pooled and their weights distributed back in proportion to length.

The cyclic order of the cuts, and membership of $y_j$ in $H$, can change only on lines of the following form with integer $a,b$.
$$
 2t=a+bz\quad (|b|\le14),\qquad 2y=a+bz\quad (|b|\le64),\qquad
 y\pm t=a+bz\quad (|b|\le34).
$$
Indeed the moving endpoints are of types $\pm t+bz$ with $-13\le b\le1$ and $\pm y+bz$ with $-30\le b\le18$. We use a few extra lines. Include the sides $t=t_0,t_1,t_2$ and $y=0,1$, identifying $0$ with $1$. On each cell all corresponding lengths are affine functions, with zero lengths permitted at a face. The return check can alternatively be made by partitioning only with the high endpoints and their translates. The code checks that the lengths multiplied by their return times add to one, and that no open base piece has a different return time. At a vertex use the order from the incident cell with zero intervals omitted. Every positive interval has the same labels as in the cell, apart from splitting or merging identical intervals, and $d$ stays unchanged there. In particular the return calculation extends by affine interpolation. For a direct way to see that an unchecked return cannot intervene, any open interval surviving the first 11 tests would have positive length at some vertex.

**Interpolation.** Fix the original $u,v$. At each vertex choose weights for these same sequences, using the possibly larger grouping there. Interpolate integrated weights by barycentric coordinates in a triangle of the cell. Capacities interpolate, and the finite coefficients are exactly the interpolated coefficients. For clarity about the omitted indices, at a vertex use (3) only up to, but excluding, the last block on each side. Bound the rest by $2K$ times the squared remaining mass using the actual links of the cell. This bound holds for the interpolated test on each such tail, but the cutoff could differ at different vertices. Use the following common cutoff on each side, with indices measured outwards from zero. Omit indices beyond 19, together with index 19 if it links outwards in the cell. For all these omitted indices use the same bound $2K$ times squared remaining mass. In an individual vertex estimate the extra indices of its last block, if present, can be put back into the tail bound using (3) with the negative term discarded. The coefficients for that step are those of the vertex. The sum of squared increments over the extra part and the omitted part is at most the square of their total. If index 19 links outwards it cannot also link to index 18 at any incident vertex. This justifies interpolation including the tail. Equivalently, interpolate the linear expression on the common retained indices plus the common constant tail bound. The same reasoning applies at the left end. The right side of (2) interpolates exactly by the extra cut at $t_1$.

## 4. Certificate at the phase vertices

Use [the integer verifier](../../scripts/peak_paths/check.py), its [geometry](../../scripts/peak_paths/geometry.py) and [weights](../../scripts/peak_paths/paths.json.gz). From the repository root run

```sh
python3 scripts/peak_paths/check.py
```

The optional [generator](../../scripts/peak_paths/generate.py) uses SciPy to propose weights. The verifier imports only the standard library and the geometry module. The data are a tree per phase vertex. Each branch bisects one mass interval, or introduces the next remaining mass on each side with its full possible interval. Ordered bounds are intersected after a cut. There are at most two individually treated blocks per side before applying (5).

For a strict leaf, the integers in the sparse list are integrated weights in units $10^{-10}$. Their sum is at least $K$, so scaling them down proportionally is allowed. The verifier checks capacities, bounds the two maxima (5) at both endpoints of their respective last mass intervals by convexity, then adds the maximum of the individually treated quadratic terms on the box with the order constraints. Every vertex of the latter polytope has each coordinate equal to an endpoint of some interval on that side, as follows by moving any free cluster of equal coordinates. All such ordered possibilities are tested. The resulting upper bound is strictly below $D(t)p^2$. Scaling down a negative upper bound also leaves it below this positive number.

Here are details of exact comparisons in the code. Write $D_0=2^{160}$ and use an odd integer $Z_0$ with $|z-Z_0/D_0|<2/D_0$, checked by squaring. In the length calculation use $W=40000D_0$ for unit length and $40000Z_0$ for $z$. The subdivision coordinates, endpoints and midpoints are integral in this representation. All linear comparisons in the geometry, including the total lengths in the corner check, have the form $(a+bz)/40000$ with integer $|a|,|b|<10^{14}$. For example the original axis and diagonal lines use coefficients at most 64, each coordinate uses at most two such terms and the fixed boundaries, the base list has at most $48+78\cdot11$ entries, and the length sums have multiplicities at most 11. For a nonzero form the product of $39a+9b+b\sqrt3$ and its conjugate is a nonzero integer. Thus the indicated substitution preserves signs and detects equality exactly. The error on any length in physical circle units is less than $10^{15}/W$, which is why $10^{15}$ integer units are subtracted in testing capacities. The constants $K,g,D(t)p^2$ are bounded outwards by integer square roots and integer divisions with scale $10^{12}$, allowing extra last units for the substitution. The mass units $2^{-26}$ are exact.

## 5. The analytic corner check

Only vertices with $t\le t_1$ use this check. Write $h$ for the larger side, $l$ for the other and $d$ for the remaining mass after the first block on the larger side. In these leaves
$$
             0\le l,d\le .01,\qquad .40\le h\le .43 .
$$
The verifier constructs two possible tests by checking the following packing of starts in each column. In one test forbid positive cost for the first block on the larger side and allow cost at most one for the pivot. In the other forbid positive cost for the pivot and allow cost at most two for that first block. List all sets of allowed starts separated by at least four, including the empty set. There are at most two starts in any such set. Choose lexicographically the largest number of zero-cost starts, then the largest total. In each test the total available length on free starts is at least $L-e+2(t-t_0)$ and the full length is at least $.09>K/g$. Fill free starts first with density at most $g$, then the others, to integral $K$. Thus the two pairs of coefficients are bounded respectively by $(D(t),0)$ and $(0,2D(t))$.

Bounding all other increases by the sum of squares as before gives, writing $D=D(t)$,
$$
 D\min\{(1-l-h)^2-lh,\ 2[(h-d)^2-d(1-h)]\}+2K(l^2+d^2).
$$
The two entries are at most $(1-h)^2-1.5l$ and $2h^2-2.7d$, respectively. If $h\ge r$, the first is at most $p^2-1.1(h-r)-1.5l$, and the second at most $p^2+1.72(h-r)-2.7d$. Take weights $2/3,1/3$. If $h\le r$ they are at most $p^2+1.2(r-h)-1.5l$ and $p^2-1.6(r-h)-2.7d$. Take equal weights. Since $2K<20$ and $D>1.6$, the claimed bound follows, strictly unless $l=d=0$ and $h=r$.

The verifier gives **1890 vertices, 9941 strict leaves and 60 corner leaves**. For $t=t_0$ it allows the latter only if, with the larger side to the right,
$$
                z-t_0\le y\le 1/2-z\quad\text{or}\quad y=1-t_0
$$
and with the larger side to the left only for the reflected set. These alternatives are disjoint. On the open interval $z-t_0<y<1/2-z$ the pivot and the next block are isolated indices (no incident link). The same holds in reverse on its reflection. An open edge at $t_0$ whose endpoints both permit equality therefore has, except at subdivision vertices, the indicated isolated indices in at least one endpoint calculation because the interval has further interior subdivision vertices. At equality the ordered block increases then force the indicated $u$. To see that $v$ is forced too, use each of the two corner tests. The only two potentially positive factors are $p^2,r^2$, and all other factors are nonpositive. If either positive factor is strictly smaller, the test using only that factor gives strict inequality. Hence both must be attained. In the right case the pivot needs $v_0=0$ and the next index needs $v_1=p$. Then (1) and monotonicity give the remaining values, since $y_1$ is outside $H$. For the left case the required values are $v_{-1}=0,v_0=r$ and $v_1=1$. This proves the equality assertion. The same finite argument applies to limits. A positive barycentric coefficient on a strict vertex calculation gives strict improvement, and any loss at an active isolated index also persists under convergence. The estimates use finitely many individual coordinates, with the rest controlled by (5). This proves the two uniformity statements.

## 6. A uniform deficit and the two profiles

Here are quantitative versions of the preceding facts. They will let us control the size of **each** jump. We use the same tests and certificate. Put
$$
 \mathcal T=u_{-6}+1-u_6+v_{-6}+1-v_6,\qquad
 \mathcal E=\eta+R\eta^2 .
$$
For sequences constant zero and one outside $[-R,R]$, $R\ge20$, allow $v_{j+1}\ge u_j-\eta$ on the required links. Keep the median condition exact. One can choose the test so that, for some absolute $c>0$,
$$
              \sum_j c_j f(u_j,v_j)
                   \le D(t)p^2-c\mathcal T+O(\mathcal E).          \tag{6}
$$
Let $\mathcal Y$ consist of the $y$ coordinates of the subdivision vertices on $t=t_0$. Suppose the sum is at least $D(t)p^2-\lambda$ for **every** test in the finite construction, including the interpolated ones. If $t-t_0$ is small and $d_y$ denotes the circle distance to $\mathcal Y$, then, for $d_y>C(t-t_0)$, the sup norm distance to one of the two profiles in §1 is
$$
                          O((\lambda+\mathcal E)/d_y) .            \tag{7}
$$
The constants are uniform, and $\lambda$ here is nonnegative.

To prove (6), strict leaves have a uniform margin by finiteness and compactness. In a corner leaf the proof in §5 gives a loss at least a fixed multiple of
$$
                         \sigma=l+d+|h-r|.
$$
This holds with error $O(\mathcal E)$, by the same sum-of-squares estimates. In indices $-3,\ldots,3$ there are two consecutive blocks, the pivot and its neighbor on the larger side, carrying all but $l+d$ of the increase of $u$. This bounds $u_{-6},1-u_6$ by $l+d$. At least one of 4 and 5 is unlinked to its successor so $1-v_6\le l+d+\eta$. To bound $v_{-6}$ use the corner test charging only the earlier of the two blocks among these two. Its last level $a_*$ is in $[.4,.6]$, and the preceding level is at most $l+d$. For $0\le u\le a_*$ and $v\in[0,1]$,
$$
                        f(u,v)\le a_*^2-.15v.
$$
Indeed maximize in $u$ at 0 or $a_*$. The right side remains positive. Thus the same test bounds the whole sum by $D(t)p^2-c' v_{-6}+O(\sigma+\mathcal E)$, using that the coefficient bound is $D$ if the earlier block is the pivot, $2D$ otherwise. Taking the better of this estimate and the preceding loss estimate proves (6) at that vertex. It interpolates since $\mathcal T$ is independent of grouping. When using the common cutoff in §3 all tail estimates still apply with the same errors.

For (7), triangulate the fixed subdivision without new vertices. On a triangle meeting $t=t_0$ the sum of the weights of vertices off that edge is $O(t-t_0)$. For $d_y>C(t-t_0)$ with sufficiently large fixed $C$, the triangle must therefore have two vertices on $t=t_0$, each with weight at least $c' d_y$. Lift $y$ near the seam if necessary. An improvement at either such vertex by $\delta$ would improve the interpolated estimate by at least $c' d_y\delta-O(\mathcal E)$, keeping the common scalar tail bound from §3. We may assume $(\lambda+\mathcal E)/d_y$ is smaller than a fixed constant, since otherwise (7) is immediate. Thus both vertices use corner leaves. By the allowed sets in §5 there is a vertex where the two active blocks are isolated indices. More explicitly, consecutive vertices in the allowed sets for either side can only be in the same closed interval described there, and that interval contains subdivision vertices in its interior. The verifier checks this last finite assertion.

At the isolated vertex put $\xi=(\lambda+\mathcal E)/d_y$. We have $\sigma=O(\xi)$. The first active index has $u=a_0+O(\xi)$, the second has $u=1+O(\xi)$, with $a_0=p$ or $r$. Using each of the two corner tests as the vertex test gives individually
$$
                 f_{\rm first}\ge a_0^2-O(\xi),\qquad
                 f_{\rm second}\ge (1-a_0)^2-O(\xi).
$$
Indeed all other blocks together contribute at most $2K(l^2+d^2)+O(\mathcal E)$. The two target factors times the respective coefficient caps are both $D(t_0)p^2$. Thus the first $v$ is $O(\xi)$ by the preceding elementary bound. The second is at least $a_0-O(\xi)$ by the link constraint and at most $a_0+O(\xi)$ by $f(1,v)=(1-v)^2$. The break after that index forces the next $v$ to be $1-O(\xi)$. A break at the vertex is a break in the incident cell. Monotonicity gives (7) on the entire sequence.


## 7. A common interval for two kernel values

This refinement is used only to remove a logarithm from the lower bound for $J$. At a corner vertex choose the maximizing subset in §5 with lexicographically last increasing tuple in case of ties. Use the same rule before pooling. Give free starts full density and the other selected starts a common smaller density to reach integral $K$ whenever the free length alone does not suffice.

The test giving (6) can be chosen at each corner leaf as a mixture of the two tests of §5, with both proportions bounded below. In fact the weighted estimates there use either $(1/2,1/2)$ or $(2/3,1/3)$. Take a further sufficiently small fixed proportion of the earlier-block test in §6 to retain the $\sigma$ loss and gain the $v_{-6}$ loss. These choices depend only on the levels. The common cutoff comparison of §3 is linear in the retained coefficients, so mixtures are legitimate.

Put $x_0=.55$. At **every allowed corner vertex on $t=t_0$**, the following inequalities hold.

* Both tests have density between $g/20$ and $3g/4$ on the selected paid starts. No free start contributes to $w(x)$ within $.012$ of $x_0$. Thus $w\le 3g/4$ there, since the selected starts are separated by at least four levels.
* For the test charging the pivot, selected starts in $[x_0+z-e+.012,x_0+z-.012]$ have length at least $.001$. For the test charging its neighbor, the same holds in $[x_0-e+.012,x_0-.012]$.

These assertions are checked in [anchor.py](../../scripts/peak_paths/anchor.py), called by the verifier. It reconstructs the individual intervals and checks all 48 cases. It also verifies that the maximum gap on the subdivided $t=t_0$ edge is less than $.007$.

Consider points in one fixed closed triangle with $t\to t_0$ and convergent barycentric coordinates. Suppose every vertex with positive limiting weight uses the indicated corner mixture for (6). For the interpolated test there is an interval of uniformly positive length in $|x-x_0|<.003$ where
$$
                   g-w(x),\qquad C(x),\qquad C(x+z)                \tag{8}
$$
are all bounded below by a uniform positive constant.

Indeed all limiting weight is on $t=t_0$, on one or two consecutive vertices. At the limit on the edge the difference in $y$ from each contributing vertex is less than $.007$. Lift each base interval and all its translates along the cell. Endpoints vary with slopes at most one in the moving coordinate, so a point transported at fixed relative position moves by less than $.007$ in circle distance. Integrated weights interpolate on every subinterval at fixed relative positions. Therefore both kernel values are bounded below throughout $|x-x_0|<.003$ by the second check and the mixture proportions. On each tower level the integrated deficit $g-w$ also interpolates, since it is $g$ times length minus the sum of the covering weights. At an interpolated point within $.003$ of $x_0$, the corresponding points at both contributing vertices lie within $.010$ of $x_0$. Both source pieces satisfy the first check, with a zero-length piece contributing zero integrated weight and zero deficit. Thus the limiting deficit there is at least $g/4$ times length. Endpoint values are immaterial.

In passing to that limit, the interpolated tests and coverages converge in $L^1$ along extracted subsequences. Indeed the number of pieces is bounded, endpoints and integrated weights converge, and shrinking pieces have bounded densities. The kernel convergence is uniform. The interval assertion follows by the bounded number of constant pieces of $w$. All lower bounds may be taken uniform by the same subsequence argument.
