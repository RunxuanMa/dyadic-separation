# Two through five sites in the unit square

This appendix gives direct proofs for two through four sites and a detailed English account of the five-site argument. The original common reductions are in [five-original.md](five-original.md). We include the equality cases and the precise connection with [verify.py](verify.py) and [five_strict.py](five_strict.py).

Write $F_n(t)$ for the largest sum of the $\binom n2$ unordered distances in $[0,1]^2$ subject to pairwise distances at least $t>0$. Sets related by square symmetries are identified. Every maximizer described in this appendix is unique in this sense. Write $\mathcal C$ for the four corners.

## 1. The answers

| Sites | Spacing range | An optimal set | Maximum sum |
|---|---|---|---|
| 2 | $0<t\le\sqrt2$ | Opposite corners | $\sqrt2$ |
| 3 | $0<t\le1$ | Three corners | $2+\sqrt2$ |
| 3 | $1<t\le\sqrt6-\sqrt2$ | $(0,0),(1,a),(a,1)$ | $2t+\sqrt2(1-a)$ |
| 4 | $0<t\le1$ | $\mathcal C$ | $4+2\sqrt2$ |
| 5 | $0<t\le1/2$ | $\mathcal C\cup\{(t,0)\}$ | $5+2\sqrt2+\sqrt{1+t^2}+\sqrt{1+(1-t)^2}$ |
| 5 | $1/2<t\le1/\sqrt2$ | $\mathcal C\cup\{(1/2,h)\}$ | $4+2\sqrt2+2t+2\sqrt{1/4+(1-h)^2}$ |

In these rows $a=\sqrt{t^2-1}$ and $h=\sqrt{t^2-1/4}$ on their respective domains. The largest right endpoint for each site count is its exact feasibility limit. Allowing repeated sites at $t=0$ gives the continuous extension of the value. If distinctness is required there, the five-site value at zero is a supremum.

### A convexity and equality observation

For labelled configurations $X=(x_i)$ the function $S(X)=\sum_{i<j}\|x_i-x_j\|$ is jointly convex. Suppose that $X$ is a convex combination of configurations all scoring at most $M$, and $S(X)=M$. Every constituent of positive weight scores $M$, and equality holds in each triangle inequality used to average a pair difference. If one such constituent $Y$ has distinct sites and contains a noncollinear triangle, all pair differences of each other constituent are nonnegative multiples of the corresponding differences of $Y$. On the triangle the three multipliers agree by linear independence. Every further point belongs to a noncollinear triangle with two of the original three. Consequently the entire constituent is a positive homothety followed by translation, the scale being one by the equal score. Whenever $Y$ spans the whole width and height of the square, no translation is possible. Then $X=Y$. This argument remains valid if the convex decomposition uses infeasible intermediate configurations.

## 2. The small site counts

Two sites give the diameter. For three and four sites without a binding separation, independently decompose each site into the four corners. If $k$ sites lie on one diagonal and $n-k$ on the other, the score of a corner multiset is at most

$$
 k(n-k)+\sqrt2\left(\left\lfloor k^2/4\right\rfloor+
 \left\lfloor(n-k)^2/4\right\rfloor\right).
$$

Indeed the diagonal products are maximized by balanced integer splits. Checking $0\le k\le n$ gives three distinct corners for $n=3$ and four for $n=4$, with equality in the original relaxation characterized above. These sets are feasible through $t=1$.

If $t>1$, all abscissas and all ordinates are distinct. In any three-site subset the same site cannot be middle in both orders. Otherwise the extreme-to-extreme squared distance would be at least $2t^2>2$, because the two successive displacement vectors have nonnegative scalar product. To see directly why the threshold $1$ is impossible to exceed for four points, partition the square into the four equal subsquares. Their diameters are less than one, so each contains one site. Order these sites cyclically by subsquare. The two horizontal edges have absolute vertical differences at most $1/2$ and the two vertical edges have absolute horizontal differences at most $1/2$. We give the sharper cyclic estimate next.

For each site let $u,v$ be the horizontal and vertical distances to its assigned outer corner, both in $[0,1/2]$. Across a horizontal edge the squared length is
$(1-u_i-u_j)^2+(v_i-v_j)^2$. If it exceeds one then
$u_i+u_j< (v_i-v_j)^2\le v_i+v_j$ since $0\le u_i+u_j\le1$. A vertical edge similarly requires $v_i+v_j<u_i+u_j$. Adding the two horizontal inequalities conflicts with the sum of the two vertical ones.

For three sites, reflections place a point extreme in both orders at the lower left. Move it to $(0,0)$, move the rightmost point horizontally to $(1,u)$, and move the highest point vertically to $(v,1)$. The other two extrema occur at distinct sites by the middle-point observation. Every move weakly increases every distance, with at least one strict gain for a nonzero move. Thus $u,v\ge a$ and

$$
 (1-u)^2+(1-v)^2\ge 1+a^2.
$$

It follows that $u,v\le U=1-\sqrt{2a}$ and $a\le 2-\sqrt3$. The perimeter is convex on the enclosing square $[a,U]^2$. On its diagonal it equals $2\sqrt{1+u^2}+\sqrt2(1-u)$, strictly decreasing for $u<1$. At either mixed corner it is $2t+\sqrt{1+U^2}$, at most $2t+\sqrt2(1-a)$. Squaring the last comparison reduces it to $a(3-a)^2\le2$, strict below $2-\sqrt3$ by monotonicity. Thus $(a,a)$ is optimal and uniquely so, including at $a=U$, where the box is a singleton. The corresponding set is feasible throughout the stated range.

## 3. Five sites up to half a side

For $0<t\le1/2$, cut each corner at Manhattan distance $t$. The four open caps are disjoint. Each contains at most two sites because the diagonal splits it into two pieces of diameter strictly below $t$ for every actual pair in a piece. The diameter of a closed piece is $t$ and requires a removed endpoint. A singleton in a cap is a convex combination of its corner and two cut marks. For a pair in one cap write $s_i$ for its two Manhattan radii. At fixed radii decompose the two sites independently onto the coordinate axes based at the corner. Since $s_1+s_2\ge t$ and $0\le s_i\le t$, the pair of radii is a convex combination of $(0,t),(t,0),(t,t)$. All remaining sites lie in the convex hull of the eight cut marks. The resulting relaxation uses each actual corner at most once and permits repeated marks.

With four corners present every choice of a fifth mark gives the value in the table, denoted $G(t)$, a convex function. If at most three corners occur, a fixed choice of corners and marks gives a convex score $V(t)$, since all coordinates are affine in $t$. There are

$$
 \sum_{j=0}^3 \binom4j\binom{8+5-j-1}{5-j}=2976
$$

such multisets. At zero the diagonal-product bound gives $V(0)\le G(0)=6+3\sqrt2$. At $q=1/4$, the first two programs check $V(q)<G(0)-q/\sqrt2$ and $V(q)<G(1/2)$. They also check $V(1/2)<G(1/2)$. The first chord, from zero to $q$, lies below the tangent to $G$ at zero for every positive argument. The second chord lies below $G(1/2)$, a lower bound for $G$ on $[q,1/2]$. The four-corner configurations therefore give the exact answer. The equality observation in §1 applies, and feasibility follows directly from the coordinates.

For reproducibility, verify.py enumerates all the multisets in small() using integer distances rounded outwards at scale $10^{10}$. The displayed decimals are for inspection. All comparisons use integers. The supplementary five_strict.py also compares the upper bound at $q$ to the lower tangent value using rational arithmetic. The same two programs include the independent small-spacing comparisons for six, seven and eight sites.

## 4. Five sites beyond half a side

Put $H=1/2$. Five sites force two in one of the four half-side subsquares, so $t\le1/\sqrt2$. Consequently $0<h\le H$. The candidate value is

$$
 T(h)=4+2\sqrt2+2\sqrt{H^2+h^2}+2\sqrt{H^2+(1-h)^2}.
$$

This is convex and decreasing on $[0,H]$, as is seen by differentiating. Four corners and $(H,h)$ are feasible.

### 4.1. A site in the central diamond

Suppose one site lies in $|x-H|+|y-H|\le H-h$. Decompose it into the diamond vertices and the other four into square corners. By symmetry take $(H,h)$ for the first site. Its two possible distances to the corners differ by strictly less than one. If the remaining four sites occupy three corners, moving the duplicate to the empty corner gains at least one internally. If there are two opposite doubletons, the contribution of the diamond site is unchanged from using the four corners, and the internal score is smaller. All other repeated-corner patterns have internal sum at most $3\sqrt2$ and external contribution at most $4\sqrt{5/4}$. Their total is strictly below $T(H)=4+4\sqrt2$. Thus four distinct corners are necessary in every maximizing constituent. The equality argument in §1 gives precisely the claimed configurations.

### 4.2. Covering all remaining positions

Take the crowded subsquare to be the lower left. Arrange the absolute coordinate differences as $H\ge x\ge y\ge0$. The inequality $x^2+y^2\ge H^2+h^2$ implies $x+y\ge H+h$ by maximizing the sum of squares at fixed sum. If the coordinates have the same order, the northeast member lies in the diamond. In opposite order the pair is

$$
 P=(u,v+y),\quad Q=(u+x,v),\quad
 0\le u\le H-x,\quad 0\le v\le H-y.
$$

The following four relaxations correspond to the case numbers in vertices(). In each one the ordering $x\ge y$ may be dropped. The other three sites are free in the square unless a cut is specified.

* **Case 0.** For $h\in[1/5,H]$ retain $x,y\le H$ and $x+y\ge H+h$.
* **Case 1.** For $h\le1/5$ and $x\le H-h^2/2$, impose $1/4\le x\le H$, $y\le H$ and $x+y\ge H+11h/10$. Indeed $x\ge t/\sqrt2>1/4$ and $x+\sqrt{t^2-x^2}$ decreases for $x\ge t/\sqrt2$. Its lower bound at $H-h^2/2$ is $H-h^2/2+h\sqrt{3/2-h^2/4}\ge H+11h/10$.
* **Case 2.** For $h\le1/5$ and $v\ge h/4$, impose $1/4\le x\le H$, $y\le H-h/4$, $x+y\ge H+h$ and $v\ge h/4$.
* **Case 3.** For $h\le1/5$, $x>H-h^2/2$ and $v<h/4$, retain $1/4\le x\le H$, $y\le H$ and $x+y\ge H+h$. Cut the lower right corner at Manhattan radius $h/2$ for the other three sites. Every point of that cap has squared distance from $Q$ at most $(H+h^2/2)^2+(h/2)^2<H^2+h^2$, so this cut is valid.

At fixed $x,y$, decompose $u,v$ into their endpoints. After that choice the coordinates are affine in $x,y$, so use the vertices of their polygon. In case 0 these are $(H,h),(h,H),(H,H)$. In the other three cases take $x=1/4,H$ and the corresponding upper or lower value of $y$. The three free sites are decomposed independently into square or pentagon vertices. Repetitions are permitted. Every resulting vertex configuration is affine in $h$ on the whole case interval.

### 4.3. Certifying strictness between consecutive endpoints

Each vertex score $V(h)$ is convex. The programs split each case interval into cells $[l,r]$ of width $1/500$. At both endpoints $s$ they compare the upper bound for $V(s)$ to a lower bound for the tangent

$$
 T(l)+(s-l)T'(l)=4+2\sqrt2+
 \frac{2(H^2+ls)}{\sqrt{H^2+l^2}}+
 \frac{2(H^2+(1-l)(1-s))}{\sqrt{H^2+(1-l)^2}}.
$$

The numerators are positive, so rounding the denominators up and the quotients down is valid. Positions at the mesh endpoints are integer multiples of $1/10000$. The squared norms scale exactly to integers at distance scale $Q=10^{10}$. The routine check5() in [verify.py](verify.py) tests the weak comparisons needed for the bound. The companion [five_strict.py](five_strict.py) uses those same vertex sets and tests strict inequality at every positive endpoint. At zero it verifies all unresolved equalities by comparing the ten squared distances as exact multisets. The 312,000 endpoint comparisons include eight zero-end ties counted with multiplicity. The smallest certified positive-end margin is $1698092/Q$. See [the complete record](expected/five_strict.txt).

The chord joining the two upper endpoint values lies below the tangent for every positive argument of that cell. This proves strict inequality throughout all the cases of §4.2. Every maximizer must therefore be of the form in §4.1. At $h=H$ the diamond consists of the square centre, giving the endpoint case as well.
