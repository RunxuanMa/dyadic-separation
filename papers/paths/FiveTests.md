# Three charges on five circles

We prove the extremal inequality for [parameter 50](FiveGrid.md). In this case the weight can move between five layers. It is important to optimize the weights **together** at a sample and its negative. Minimizing one coefficient at a time would lose the sharp constant. The analytic part of the equality proof will also estimate the motion near a fixed corner.

## 1. The paths and tests

Use $s=\sqrt3$ and
$$
 e=(s-1)/2,\quad U=e/5,\quad L=1-e,\quad J=s/5,\quad a=L-J,\quad
 D(t)=e-a-2\min(t,10^{-4}).
$$
Thus $e=.3660254\ldots$, $a=.2875644\ldots$ and $D(t)>.0782$. Here $t\in[0,e/2]$ is an offset. Write
$$
 T=(1,U),\qquad (s_0,\ldots,s_4)=(t,0,e-2t,0,t),\qquad
 S_0=0,\quad S_{i+1}=S_i+s_i,\qquad X_i=iT-(0,S_i).
$$
The $s_i$ are extended periodically and $X_i$ belongs to $\mathbb Z/5\times\mathbb T$. We have $S_{i+5}=S_i+e$, $S_{-i}=-S_i$ and $X_{-i}=-X_i$. The high intervals on the five circles are $[X_i-s_i,X_i]$, suppressing the zero layer coordinate of real translations.

Use nondecreasing, piecewise linear, 1-Lipschitz functions $W_i$ on the line, zero up to 0 and equal to $J$ from $1-s_i$ on, subject to
$$
                  W_{i+1}(x+s_i)\ge W_i(x).                       \tag{1}
$$
The tests used here have a uniformly bounded number of pieces. Set
$$
 \begin{split}
 w(X_i+x)&=W_i'(x),\\
 C(X_i+x)&=W_i(x)-W_{i-1}(x-s_{i-1})\qquad (0\le x\le1).
 \end{split}                                                       \tag{2}
$$
Use almost-everywhere values for the derivatives. Then $0\le C\le J$, $C$ is 1-Lipschitz on each layer and vanishes at the sites, $w$ lies between zero and one and vanishes on high, and $C'=w-w(\cdot-T)$. The previous ramp contributes zero derivative on the part wrapping around into high. Integrating (2) and summing over the layers gives $Je$, so the mean of $C$ is $Je/5$.

Take $y_j=y+jT$. Partition the indices into consecutive blocks by joining $j,j+1$ when $y_j$ is high. We use generic phases here. At an endpoint use a limit of the labels from a common open region. No two consecutive links occur since $s_i+s_{i+1}<1$ and the next offset after a link is at most $s_i$. For nondecreasing $u_j,v_j\in[0,1]$ let
$$
 u_{-1}\le 1/2\le u_0,\qquad v_{j+1}\ge u_j-\eta
                         \quad\text{at every block break},\qquad \eta\ge0 .
$$
A finite range $[-R,R]$ with $R\ge50$ suffices. At its ends one may include a complete last block on either side or truncate that block. Put
$$
 \begin{gathered}
  F(u,v)=u^2+v^2-uv-v,\qquad c_j=C(y_j)+C(-y_j),\\
  p=\frac1{1+1/\sqrt2+\sqrt{1+1/\sqrt2}},\qquad r=p/\sqrt2,\qquad
  p^2=2r^2=(1-p-r)^2-pr,\quad p=.331821362\ldots .
 \end{gathered}
$$
The small tolerance $\eta$ is typically of order $1/N$.

**Proposition.** There is a test giving
$$
 \sum_{|j|\le R} c_j F(u_j,v_j)
 \ \le\ D(t)p^2-c\big(\mathcal T+\mathfrak d\big)+O(\eta+R\eta^2),\qquad
 \mathcal T=u_{-8}+1-u_8+v_{-8}+1-v_8,                            \tag{3}
$$
where $c>0$ is absolute. Here $\mathfrak d$ is the distance from $(t,y)$ to the following closed set, taking distance one on the other layers. Require $0\le t\le10^{-4}$. On layer 4 write $R'=y-X_4$ in $[0,1)$ and require
$$
                     d=e-2t\le R'\le 1/2-t.                       \tag{4}
$$
On layer 1 require (4) for $-y$ in place of $y$. Use the sum of ordinary and circle distances within a layer.

On this set suppose the blocks of $-1,0,1$ are singletons and all tests give at least $D(t)p^2-\lambda$, $\lambda\ge0$. Up to $O(\lambda+\eta+R\eta^2)$ in the sup norm, the levels on the whole list are
$$
 u_j=\begin{cases}0& j<-1,\\ l&j=-1,\\ 1-h&j=0,\\ 1&j>0,\end{cases}
 \qquad v_j=u_{j-1},\qquad
 (l,h)=\begin{cases}(p,r)&\text{layer 4},\\ (r,p)&\text{layer 1}.\end{cases} \tag{5}
$$
In the regime of sufficiently small errors, just three explicit tests in §2 suffice for the local estimates once the side masses are in the boxes specified there. Each has $C(T)=\min(t,R'-d)$, and contains a low interval of fixed length with both $C$ and $1-w$ bounded below by a positive constant.

## 2. An analytic part of the bound

For a block let $b$ be the last $u$ of the preceding block and $b'$ the last $u$ of the current one. Use $b=0$ at the start of the list. By [PathBound §2](PathBound.md), every factor in the block is bounded above by
$$
               (b'-b)^2-b(1-b')+O(\eta) .
$$
This follows by convexity in $v$, using $\max(0,b-\eta)\le v\le1$, and then monotonicity in $u\ge b$. If discarding the negative part one can use $(b'-b+\eta)^2$. Thus discarding negative terms on any tail costs at most $O(\eta+R\eta^2)$ beyond the sum of squares bound. Block coefficients are nonnegative and at most $2e$. Indeed a singleton costs at most $2J$, and in a double block the arguments on each side of the reflection are within distances $z,s_i-z$ of sites for some $0\le z\le s_i$. Use the Lipschitz bound in (2).

The pivot is the block containing 0. Write $l,h$ for the last $u$ before the pivot and one minus the last $u$ of the pivot. Both lie in $[0,1/2]$. These are the amounts available on the left and right. Going outwards on either side, if the remaining amount goes from $x$ to $z$ on a block, its factor bound is
$$
               (x-z)^2-z(1-x),                                    \tag{6}
$$
apart from the errors above. Write $u',v'$ for the remaining amounts after the first block on the left and right. All bounds include the endpoint levels of the original list. A missing part of a tail does not increase the bound by its available amount squared.

First take layer 4 and (4). The three arguments $y_{-1},y_0,y_1$ have offsets $R',R',R'+t$ on layers $3,4,0$. Let $v_*=R'-d$, $D=d-a$. For each of three choices use
$$
  W_i(x)=\max\{\min(v_*,x_+),\ \min(J,(x-b_i)_+)\},\qquad
  (b_0,b_1,b_2)=(a+t,a+2t,a+2t),
$$
$$
                     (b_3,b_4)=(a,a),\ (d,a),\ (d,d).
$$
Here $b_i\le1-s_i-J$ and $b_{i+1}\le b_i+s_i$ so the tests are admissible. Substitution gives the coefficient triples at $-1,0,1$ respectively
$$
                    (D,0,0),\qquad(0,D,0),\qquad(0,0,2D).         \tag{7}
$$
For example with $z=1-2R'-2t\ge0$, $W_2(R'-d)=v_*$ and $W_2(1-R')=v_*+D+z\le J$. The values at $R'$ on layers 3 and 4 are $v_*+d-b_i$, and $W_4(R'+z)=W_4(R')+z$. On layers 0 and 1 the values at $R'+t,R'+2t$ are both $v_*+D$, increasing by $z$ at the translated arguments. These give (7). If $R'=d$ and $-2$ is linked to $-1$ then $y_{-2}=X_2$ with coefficient zero, so (7) still holds for these three blocks. The tests have $C(T)=W_1(t)=\min(t,v_*)$. On the intervals with offsets $.67$ to $.68$ in layers $3,4,0$ respectively, (2) has $w=0$ and $C>.02$ in each corresponding test. On layer 1 reverse the indices in (7) since $c_j(y)=c_{-j}(-y)$.

Suppose the pivot and its two neighbors have these coefficients, and take
$$
 .31\le l\le .35,\quad .21\le h\le .25,\qquad 0\le u',v'\le .01.
$$
For the reversed case interchange the two sides. The best of the three upper bounds is at most
$$
 D\min\{(1-l-h)^2-lh,\ l^2-1.30u',\ 2h^2-2.4v'\}
                      +2e((u')^2+(v')^2)+O(\eta+R\eta^2).
$$
There is a uniform linear loss in
$$
                    |l-p|+|h-r|+u'+v'.                            \tag{8}
$$
To see this, subtract $p^2$ from the three entries of the minimum. With $x=l-p$, $y'=h-r$ the results are
$$
   -a_1 x-a_2 y',\quad a_3 x-1.30u',\quad a_4 y'-2.4v'
$$
where, by the derivative bounds or the difference of squares,
$$
 1.05\le a_1\le1.17,\quad 1.15\le a_2\le1.27,\quad
 .64\le a_3\le .69,\quad .88\le a_4\le .98.
$$
Use weights $1,(a_1-.1\operatorname{sgn}x)/a_3,(a_2-.1\operatorname{sgn}y')/a_4$ and divide by their sum, which is below $4.55$. The losses in $u',v'$ before multiplying by $D$ are both greater than $.35$ per unit. This absorbs $2e((u')^2+(v')^2)$.

These bounds also give a uniform loss in $\mathcal T$. The $u$ tails are covered by $u',v'$ and the last $v$ tail by a break before index 8. For $v_{-8}$ take the test charging the first block on the left. Its final level $l$ is in $[.21,.35]$ in either orientation, and for $0\le u\le l$, $v\in[0,1]$,
$$
                             F(u,v)\le l^2-.04v .
$$
Indeed maximize in $u$ at 0 or $l$. This test gives the desired loss in $v_{-8}$ with error at most a constant times (8) and the stated tolerance. Combine a sufficiently small fixed fraction of this estimate with the bound using (8). For the singleton case with small (8), each of the three actual factors must be within $O(\lambda+\eta+R\eta^2)$ of its block bound if all three costs are at least $Dp^2-\lambda$. Here (8) is already of this order. The additional loss for $v\ge b$ is $(v-b)(1+u-v-b)\ge(v-b)(u-b)$ and $u-b$ is bounded below on the three blocks. This yields (5) by monotonicity and the break after 1.

## 3. The exact finite problem

For prescribed values $w_\alpha=W_i(x)$ at a finite list of points $\alpha=(i,x)$, $0\le x\le1$, the following are necessary and sufficient:
$$
 \begin{split}
 \min(J,(x-1+s_i+J)_+)&\le w_\alpha\le\min(J,x),\\
 w_\alpha-w_\beta&\le d_{\alpha\beta}
       =(x-y''+S_{i+(j-i\bmod5)}-S_i)_+,\qquad \beta=(j,y'').
 \end{split}                                                       \tag{9}
$$
In the second line take the residue in $\{0,\ldots,4\}$. Necessity follows from iterating (1) and the slope bound. The distances satisfy the triangle inequality since another full turn adds $e>0$. The upper and lower bounding families are admissible. For an extension take the maximum of the lower family and all $w_\alpha-d_{\alpha\beta}$ as a function of $\beta$. This preserves the upper bounds by admissibility of that family, and the triangle inequality gives the pair inequalities everywhere, hence monotonicity, the slope bounds and (1). Extend by constants outside $[0,1]$. This also proves the uniform piece bound at a fixed list size.

On pivot layer $i_0$ use phase coordinate $Y=y-i_0U\bmod1$, identifying the real coordinate with its representative in $[0,1]$. For an index $j$ write
$$
 i=i_0+j,\qquad m_j=\lfloor Y+S_i\rfloor,\qquad x_j=Y+S_i-m_j.
$$
On open regions link $j$ to $j+1$ precisely for $m_{j+1}-m_j=1$. List the pivot and 18 complete blocks on each side. Write $p_j=W_i(x_j)$, $r_j=W_{-i}(1-x_j)$, including one extra index at either end. The coefficient of block $[u,v]$ is
$$
       p_v-p_{u-1}+r_u-r_{v+1}+2J(v-u).                           \tag{10}
$$
In fact at each forward wrap the preceding argument in (2) contributes a correction of $J$, and for the reflected terms the wrap occurs on the opposite end of the link. Summing telescopes and there are no links across the two breaks.

For an ordered list of remaining block coefficients $B_1,\ldots,B_m$ on one side with remaining amount $x$, an upper bound including the unlisted tail is
$$
    \max\left(0,\ \max_{1\le j\le m+1}
       \{ B_j x^2-(B_1+\cdots+B_{j-1})x(1-x)\}\right),\qquad B_{m+1}=2e .
                                                                    \tag{11}
$$
Use $2e$ times the squared remainder after the list, then convexity of (6) over the ordered remaining amounts. Its quadratic part is $x^2-xz+z^2$. At a vertex the full amount goes at one block or survives beyond the list. The error is $O(\eta+R\eta^2)$ as above. In particular no bound on how far in the tail a movement occurs is assumed.

### Subdivision

Use the sides of the rectangle $0\le t\le e/2$, $0\le Y\le1$, the extra cut $t=10^{-4}$ and the lines
$$
 2Y=n+b e\quad(|b|\le12),\qquad Y\pm t=n+b e\quad(|b|\le6)
$$
with $|n|\le9$, omitting those missing the rectangle. For the horizontal lines use all interior levels. This fixes the order data and all sign choices needed in (9). Here are details of the index bounds. Among 22 successive transitions the sum of their $s_i$ is at most $5e<2$, so there are at most two wraps. Thus the 18 blocks on each side, the pivot and the extra arguments fit within $|j|\le 23$, and we record the floor labels out to 24. In $S_i$ the multiples of $e$ are then between $-5$ and 6. For a sample of either sign its offset has form $\pm Y+S_{\pm i}$ plus an integer. The lower bound in (9) involves also the next lifted $S$. For the clippings in the bounds we must include the shifts by $J=(1+2e)/5$. **One need not subdivide at these clippings.** The first line of (9) is equivalently the affine bounds $0\le w_\alpha\le J$, $w_\alpha\le x$, $w_\alpha\ge x-1+s_i+J$, with the additional equality $w_\alpha=J$ if $x\ge1-s_i$. Use the last equality **in place of** $w_\alpha\ge x-1+s_i+J$ on this part. The changes at $x=1-s_i$ are exactly the floor changes. In the distance of (9) the nonconstant $S$ terms cancel up to full turns, leaving either a constant or $\pm2Y+n+b e$, $|b|\le12$. The indicated bounds on the integer terms suffice by the ranges of $Y,t,e$.

List each vertex with the floor labels of each incident open region. For enumeration perturb toward each of the eight sectors cut by the coordinate axes and the two diagonals. Along a face use the labels from the chosen region. The resulting affine constraints are closed, with $W_i(0)=0$, $W_i(1)=J$. At fixed paths, tests giving the required bounds at the vertices can now be interpolated in their sampled values. In detail interpolate on a triangle in any one polygon, extend the interpolated samples by (9) and use (10) on the common list. On the two tails keep the common constants $2e$ times the squared amounts remaining after the whole list. Each vertex argument bounds the linear sum on the list **plus these constants**, including in §2 since the tail bound on a whole side after its first block absorbs them. Thus only the finite linear functional needs interpolation. The target $D(t)$ is affine on each triangle.

### The certificate

Run from the root

```sh
python3 scripts/peak_paths/five_check.py
```

The [checker](../../scripts/peak_paths/five_check.py) uses [integer geometry](../../scripts/peak_paths/five_geometry.py) and [proposed sample values](../../scripts/peak_paths/five_paths.json.xz). The optional [search](../../scripts/peak_paths/five_generate.py) uses SciPy. It is not needed for the proof.

There is a tree per labeled phase vertex. Begin with $l,h\in[0,1/2]$. A branch bisects an interval with propagation of the order constraints, or introduces the next pair of remainders in their full allowed ranges. At a strict leaf clip the proposed values in units $10^{-11}$ into the bounds of (9) and take the maximum extension of these suggestions as in §3, even if the original suggestions violate pair inequalities. Check all required bounds. A pair inequality implied by the box bounds may be omitted. Evaluate the pivot $(1-l-h)^2-lh$ and the individually retained terms (6) at all ordered endpoint choices. These include every vertex of the box with the order constraints, since otherwise a maximal string of equal free entries could be moved in both directions. The maximum suffices by joint convexity. For each remaining side bound (11) at the two endpoints of the last interval, again by convexity. The sum of these three maxima is strictly less than $D(t)p^2$.

At a corner leaf the checker requires the exact layer, phase, block and mass hypotheses of §2, including the possible extra link with coefficient zero. This gives a uniform loss in $\mathcal T$ and (8). At strict leaves finiteness gives a uniform positive margin. To see the distance term of (3), in a triangle with at least one corner evaluation divide the barycentric combination into the strict and the corner groups. On the triangle use a lift of the layer coordinate. The corner vertices of a given layer belong to the strip (4) in the same lift. For layer 4 the coordinate is $(Y+e-t)\bmod1$, and for layer 1 it is $(-Y-t)\bmod1$. On layer 4 a change of lift inside the rectangle could put vertices at both ends $Y=0,1$ in the strip, but no polygon spans them because of the horizontal cuts. More explicitly the admissible lifts on layer 4 require $-t\le Y\bmod1\le1/2-e$ with the lift near zero. On layer 1 use $1/2\le Y\le 1-e+t$. The convex combination of the corner group therefore belongs to (4). Its distance from the actual point is bounded by a constant times the strict weight. This proves (3) also if one of the groups is empty.

If the hypotheses of the refinement hold with small $\lambda+\eta+R\eta^2$, at least one vertex must use a corner evaluation since otherwise the strict margin is uniform. The block labels are common, with the orientation determined by the actual layer. The masses therefore belong to the boxes of §2. At the actual point use the three tests (7) directly to obtain (5). This use of a common grouping avoids any exceptional points from the artificial subdivisions.

### Integer margins

In units $W=10000\cdot2^{160}$ use $E=5000(\lfloor\sqrt{3\cdot 2^{320}}\rfloor-2^{160})$ for $eW$, with error less than 5000. All indicated intersection coordinates, $JW$ in this embedding, and the cut at $10^{-4}$ are integers. Order comparisons in the phase geometry and corner classification involve forms $(a'+b'e)/40000$ with integer coefficients of magnitude below $10^8$. Indeed each intersection uses at most two lines with coefficients bounded by 12, and each subsequent comparison uses at most ten such terms or shifts by at most 12 turns. The norm of $2a'-b'+b'\sqrt3$ is a nonzero integer for a nonzero form. Thus the embedding preserves signs and equalities, with one or two integer units enough for the infinitesimal sector perturbations. The clipped suggestions are interpreted as exact rationals before the extension (9). The integer evaluation floors them with error at most one unit. Each bound and each distance before the maximum has error below $10^9$ units, including the line intersections, and maxima or minima preserve uniform errors. Consequently each extended value has error below $10^{10}$ units and each coefficient below $10^{11}$. The cost bound with (11) uses fewer than 200 such terms counted with multiplicity and factors at most one. All mass computations are exact in units $2^{-26}$. The checker uses the lower bound $p>33182136/10^8$ (by squaring) and subtracts $10^{35}/10^{16}$ integer length units from the comparison target, more than the accumulated errors.

The result is **3,356 labeled phase vertices, 17,880 strict leaves and 60 corner leaves**. This proves the proposition. $\square$
