# A finite rigidity threshold on the square torus of norm minus two

Set
$$
 s=\sqrt3,\qquad \alpha=s/2,\qquad M^2=3k^2-2,\qquad
 M,k\in\mathbb N,\quad k\ge11,\qquad
 N=2Mk,\qquad P=\frac{2Mk}{\sqrt{M^2+k^2}}.
$$
In particular $(M,k)=(19,11)$ gives $N=418$ on the torus and $n=120$ in the original square. All distances here are in units of the minimum allowed separation.

**Theorem 1.** In the square flat torus of side $P$, a unit-separated set has at most $N$ sites. At equality choose any periodic Delaunay triangulation. One of the following holds.

1. Every degree is six. Up to translation and a symmetry of the square, the set is exactly
   $$
   (iv,jh),\qquad i+j\equiv0\bmod2,\qquad
   v=\frac{k}{\sqrt{M^2+k^2}},\quad h=\frac{M}{\sqrt{M^2+k^2}},
   \tag{1}
   $$
   taken modulo $P$. In particular $v^2+h^2=1$.
2. The total positive degree defect $\sum_z(6-\deg z)_+$ is two or three. The positive and negative defects, counted with multiplicity, admit a pairing by paths of **total** length at most three edges.

The first assertion about equality requires no reflection symmetry, prescribed lattice periods, or initial proximity estimate. The subsequent [one-flip theorem](OneFlip.md) eliminates the second alternative by analyzing the *original* faces at a defect. Section 6 gives a necessary condition on competitors in the square and explains the remaining issue for $J(120)$. Compare the asymptotic [reflected capacity theorem](../square/ReflectedCapacity.md).

## 1. Two Delaunay estimates

We use a sharp version of the accounting in [VacancyDegrees](../square/VacancyDegrees.md). For a triangle $T$ of circumradius at most one with all side lengths at least one, put
$$
 D_T=|T|-\alpha/2,\quad
 \beta_T=\max_i|3\theta_i/\pi-1|,\quad
 \kappa=(1-\alpha)/2,\quad
 \sigma(x)=\min(x-1,1),\quad \tau(x)=\min((x-2)_+,1).
$$
Here $|T|$ is area, $x_i$ are **squared** side lengths and $\theta_i$ their opposite angles. Let $H_T=\sum_i\varepsilon_i\tau(x_i)$ with $\varepsilon_i=1$ for $\theta_i\le\pi/2$, $-1$ otherwise.

**Lemma 2.** One has
$$
 D_T\ge\kappa\left(\sum_i\sigma(x_i)+H_T\right),\qquad
 D_T\ge2\kappa(\beta_T+H_T).                                     \tag{2}
$$
In a periodic Delaunay triangulation $\sum_T H_T\ge0$, since the two angles opposite a given edge sum to at most $\pi$.

*Proof.* Order the angles $A\le B\le C$ and their squared sides $x\le y\le z$. The sine rule gives $A\ge\pi/6$, $C\le2\pi/3$.

Suppose first that $C\le\pi/2$. The area
$$
 \tfrac14\sqrt{2xy+2yz+2zx-x^2-y^2-z^2}
$$
is concave on the cone where the expression under the root is nonnegative and $x+y+z\ge0$. Indeed the quadratic form has eigenvalues $1,-2,-2$, and the reverse triangle inequality on the positive Lorentz cone follows from Cauchy–Schwarz. Subdivide each of the three coordinates independently into $[1,2],[2,3],[3,4]$ and impose all three nonobtuse inequalities such as $z\le x+y$, without imposing an ordering. At most one of the three can be an equality. Hence all vertices have integer coordinates, since at least two coordinates are at box endpoints.

The first inequality of (2) now follows by checking $D_T\ge\kappa\sum_i\min(x_i-1,2)$ at these vertices. If any squared side is at least two, use a box with one such lower endpoint. The same check gives
$$
                  D_T\ge\kappa+2\kappa\sum_i\tau(x_i),
$$
which suffices since $\beta_T\le1/2$. For both checks one can simply loop over $1\le x\le y\le z\le\min(4,x+y)$ in integers and square the nonnegative area bound. [The accompanying check](../../scripts/peak_paths/square_torus.py) includes these comparisons.

For the remaining angular bound it suffices to prove $D_T\ge2\kappa\beta_T$. For the positive deviation $C-\pi/3$, use $|T|\ge\sin C/2$ and the chord of sine on $[\pi/3,\pi/2]$. For the negative deviation $\pi/3-A$ use
$$
 |T|\ge\frac{\sin B\sin C}{2\sin A}.
$$
If $A\le\pi/4$ the numerator is at least $\cos A$, so $|T|\ge1/2$. Otherwise $\sin B\sin C\ge\sin A\sin(2A)$ by minimizing with $B+C$ fixed and $A\le B\le C$. The chord bound on $[\pi/2,2\pi/3]$ for $\sin(2A)$ even gives twice the required slope.

Finally let $C=\pi/2+u$, $0<u\le\pi/6$. Here $A<\pi/4$, so $x<2$. If $y\ge2$, the circumradius bound forces $B\ge\pi/4$ and hence $C\le7\pi/12$. Then $H_T=\tau(y)-\tau(z)\le0$ and
$$
 D_T\ge\tfrac{\sqrt2}2\sin(7\pi/12)-\alpha/2=1/4.
$$
This suffices for both inequalities since $3\kappa<1/4$ and $\beta_T\le1$. In the remaining case $y<2$ we have
$$
 z=x+y+2\sqrt{xy}\sin u\ge2+2\sin u,\quad H_T\le-2\sin u,\quad
 |T|=\tfrac12\sqrt{xy}\cos u.
$$
The derivatives of this area in the variables $x,y$ at fixed $u$ are at least $\alpha/(4\sqrt2)>\kappa$. The first bound therefore follows from the case $x=y=1$ with $\tau(z)$ replaced by $2\sin u$. For the second simply use $|T|\ge\cos u/2$ and $\beta_T=1/2+3u/\pi$. The two required inequalities reduce respectively to nonnegativity of
$$
 \tfrac12(\cos u-1)+2\kappa\sin u,\qquad
 \tfrac12(\cos u-1)+4\kappa\sin u-6\kappa u/\pi .
$$
Both functions are concave on $[0,\pi/6]$ and zero at its ends. $\square$

## 2. Three edges of transport

Write $X=M^2+1$ and $D=\alpha N=\sqrt{X^2-1}$. The available excess is
$$
             0<E_0=P^2-D=X+\tfrac12-\frac{3}{2(2X-1)}-D<\tfrac12 .
 \tag{3}
$$
Indeed $X-D=1/(X+D)$ and $X\ge362$. Complete any packing to a saturated one on the torus. A periodic Delaunay triangulation of the completed set has circumradii at most one and twice as many triangles as sites. These statements follow by lifting to the plane and summing angles around sites. The side $P>19$ excludes vertex identifications in each triangle and multiple edges. Each area is at least $\alpha/2$, by the largest angle and the two sides adjoining it. This proves the population bound, since $E_0<\alpha$. At equality no additions are possible and $\sum_T D_T=E_0$.

By (2), summing edges once,
$$
             \sum_e\sigma(|e|^2),\ \sum_T\beta_T
                \ \le\ \frac{E_0}{2\kappa}<3.74 .                   \tag{4}
$$
In each triangle transfer the positive deviations $3\theta_i/\pi-1$ to the negative ones along the edges. Their total positive mass is $\beta_T$. The net outflow at a site is $6-\deg z$. Cancel directed circuits and decompose into paths, then use integrality of the transportation problem with integer marginals and graph distances. For example, split the sources and sinks into unit copies and decompose the resulting doubly stochastic matrix into permutation matrices. Thus there is an integral pairing with total cost at most three. Total positive defect one is excluded by the [theorem of Izmestiev, Kusner, Rote, Springborn and Sullivan](https://doi.org/10.1007/s10711-012-9782-5) on torus triangulations with just one vertex of degree five and one of degree seven. This proves the claimed restriction on nonzero defects.

## 3. Determination of the two periods

Suppose every degree is six. Replace each face by an equilateral unit triangle, preserving the gluing. There is no cone angle defect. This compact flat torus has the Euclidean plane as its universal cover, tiled by the triangular lattice. Indeed one can continue a local chart across edges and vertices in the simply connected cover, and completeness makes the resulting local isometry a covering of the plane. Deck transformations preserve orientation and act freely, so they are translations. Let $A,B$ be the lattice periods corresponding to the two positive coordinate periods of the physical torus, with orientation chosen so that $\det(A,B)=D$.

Use the continuous piecewise affine map $F$ from ideal to physical triangles. The average of its derivative is $G=P[A\ B]^{-1}$, since $F(z)-Gz$ is periodic. On a triangle, for the three unoriented unit edge directions $e_i$ of the reference lattice and any unit vector $w$,
$$
 |DF\,w|^2-1
 =\sum_i\frac{4(w\cdot e_i)^2-1}{3}(|DF\,e_i|^2-1).
$$
This is interpolation of a quadratic form from its values on those three directions. Each coefficient is at most one, and each factor it multiplies is nonnegative. Since $x-1\le3\sigma(x)$ for $1\le x\le4$, averaging over the $2N$ equal reference areas and using Jensen gives
$$
                   \|G\|^2\le1+t,\qquad t=3\cdot3.74/N.
$$
Consequently the smaller eigenvalue of the period Gram matrix is at least $P^2/(1+t)\ge D/(1+t)$. The eigenvalue product is $D^2$, so
$$
 2X-1<2D\le |A|^2+|B|^2
             \le2D+\frac{Dt^2}{1+t}<2X+1,
$$
where $Dt^2\le(3\cdot3.74)^2/N<1$. The middle sum is an integer and hence equals $2X$. It follows that
$$
       (|A|^2-|B|^2)^2+4(A\cdot B)^2=4.
$$
Both lengths squared and twice the scalar product are integers. Equal lengths would give the lattice norm $X\equiv2\bmod3$, impossible since $i^2+ij+j^2\equiv(i-j)^2\bmod3$. Thus after symmetry the periods are perpendicular with lengths $M$ and $sk$. Rotation by $90^\circ$ followed by multiplication by $s$ is integral on the triangular lattice with determinant three. It takes $kA$ to $MB$. Since $\gcd(M,3k)=1$, both lattice coordinates of $A$ are divisible by $M$. Hence $A/M$ is a unit lattice direction.

We may now take the ideal periods to be $(M,0),(0,sk)$ and label the sites by
$$
  \mathcal T=\{(i,j)\bmod(2M,2k):i+j\equiv0\bmod2\}.
$$
The three step vectors in these labels are $+=(1,1)$, $-=(1,-1)$ and $x=(2,0)$. All are edges in the chosen triangulation and their lifted reference positions in (1) have exactly the physical periods. Write the actual lifted positions as $(iv,jh)+u_{ij}$ with $u=(U,V)$ periodic, and use $D_\bullet$ for the corresponding forward differences on $\mathcal T$. Put
$$
 E_\pm=\sum_{\mathcal T}|D_\pm u|^2,\qquad
 E=(E_++E_-)/2,\qquad E_x=\sum_{\mathcal T}|D_xu|^2 .
$$
Since both diagonal reference steps have unit length, periodic summation gives
$$
                  \sum_{\text{diagonal edges}}(|e|^2-1)=2E.          \tag{5}
$$

## 4. An upper bound from the horizontal rows

Let $a=2v=P/M$, $d=P-M$, and
$$
          f(t)=\tfrac14t\sqrt{4-t^2}-\alpha/2 \qquad (1\le t\le\sqrt2).
$$
This is increasing and concave. The following scalar bounds will be used:
$$
 d<.04,\qquad f(1+d)<.012,\qquad
 0\le E_0-4k f(1+d)<.0164.                                         \tag{6}
$$
Indeed $a=(1-1/(2k^2))^{-1/2}$ gives
$kd=(M/k)/(2r(1+r))<.435$ with $r=1/a>.9979$. The tangent at one bounds $f(1+d)$ from above. Since (1) gives triangles of area $ah/2$, we have $E_0=4Mk f(a)$. On $[1,1.04]$,
$$
              -f''(t)=\frac{t(6-t^2)}{2(4-t^2)^{3/2}}\le .52 .
$$
Consequently the difference in (6) is at most $1.04kd^2<1.04(.435)^2/12$ for $k\ge12$. At $k=11$ use $M=19$ and direct substitution, giving a difference below $.01590$.

Call an edge long if its length is at least $\sqrt2$. Associate each triangle to its unique horizontal edge, hence to one of the $2k$ rows. In any row free of triangles with long edges, a triangle with horizontal edge length $b$ has $D_T\ge f(b)$. This follows by decreasing the other squared sides to one in the area formula, whose partial derivatives are nonnegative throughout $[1,2]^3$. The $M$ horizontal edges have total length at least $P$, so the sum of $b-1$ is at least $d$. Monotonicity and concavity, with $f(1)=0$, give a contribution at least $2f(1+d)$ from that row, using both triangles on each edge.

If there are $m$ long edges, at most $2m$ rows contain triangles with long edges. On all such rows together the first inequality in (2) gives at least $2\kappa m$, since all incident triangles of every long edge are included and the other edges have $\tau=0$. Thus
$$
 E_0\ge4k f(1+d)+m(2\kappa-4f(1+d)).
$$
By (6) we must have $m=0$.

With no long edges, the excess over $f(b)$ in a triangle is at least $\kappa$ times the sum of $|e|^2-1$ on its two diagonal edges. To check this, fix the squared horizontal side $x\in[1,2]$ and use concavity in the other two squared sides. At $(1,2)$ or $(2,1)$ the area gain over $(1,1)$ is
$$
 \frac{\sqrt{4x-(x-1)^2}-\sqrt{4x-x^2}}4\ \ge\ \kappa,
$$
and at $(2,2)$ the gain is $(\sqrt{8x-x^2}-\sqrt{4x-x^2})/4\ge2\kappa$. Both differences are increasing, as follows by differentiation. Hence $4\kappa E<.0164$ by (5) and (6). Each diagonal squared length is at most $1+2E<1.123$.

This improves the partial derivative in either diagonal squared length $y$ to
$$
 \frac{x+z-y}{4\sqrt{4xz-(x+z-y)^2}}>.12
   \qquad(1\le x\le2,\ 1\le y,z\le1.123).
$$
Indeed $(x+z-y)/\sqrt{xz}$ increases in $x,z$ in this box and is at least $.877$. Integrating from $(1,1)$ on the two diagonal sides and again summing the rows yields
$$
                       .48 E<.0164,\qquad E<.0342.                 \tag{7}
$$

## 5. A lower bound from the two diagonal cycles

This step only needs the edge inequalities on the periodic labels. Put
$$
 p=vU+hV,\qquad q=vU-hV,\qquad b=(a^2-1)/2.
$$
Thus $p+q=aU$. Since $M,k$ are coprime, each diagonal step alone runs through all $N$ labels, having order $\mathrm{lcm}(2M,2k)=N$. The diagonal edge inequalities say
$$
              D_+p\ge-|D_+u|^2/2,\qquad D_-q\ge-|D_-u|^2/2.
$$
The sum of either sign of $D_+p$ in absolute value is at most $E_+/2$. Following the cycle gives $\operatorname{osc}p\le E_+/2$. Likewise $\operatorname{osc}q\le E_-/2$. Between any two labels the displacement components therefore change by at most $E/a$ and $E/(2h)$ respectively. Half the squared change of $u$ is at most $.67E^2$, using $a\ge1,\ h^2>.748$. This bounds each negative part above. For the positive parts use the bounds on their sums. The combined estimate is
$$
 \begin{aligned}
 \sum_{\mathcal T}\big((D_+p)^2+(D_-q)^2\big)
   &\le (E_+^2+E_-^2)/4+.67 E^3\\
   &\le E^2+.67 E^3.
 \end{aligned}                                                      \tag{8}
$$
Write $w=D_x(p+q)$. We have $|w|\le E$, $\sum w=0$ and the horizontal edge condition
$w+b+|D_xu|^2/2\ge0$. Multiplication by $w\le E$ and summation give
$$
 \sum w^2\le E(Nb+E_x)\le E(.868+4E).                              \tag{9}
$$
Here $Nb=2Mk/(4k^2-2)<.868$ (the ratio increases with $1/k^2$ for $k\ge11$) and $E_x\le 2E_++2E_-$ by the two-step path. For the bound on $Nb$, write it as $\sqrt{3-2/k^2}/(2-1/k^2)$.

For any periodic field one has
$$
 \sum w^2+6\sum\big((D_+p)^2+(D_-q)^2\big)\ \ge\ .61(E_++E_-).
 \tag{10}
$$
To verify this by Parseval, let $\rho,\eta$ be the absolute values of the two diagonal difference multipliers at a character. The absolute value of the horizontal multiplier is at least $|\rho-\eta|$ by the reverse triangle inequality applied to the two steps. For $\rho^2+\eta^2>0$ divide by this sum and put $t=2\rho\eta/(\rho^2+\eta^2)$. In coordinates $(a\widehat U,h\widehat V)$ the resulting lower estimate for the difference in (10) has diagonal entries
$$
             2.5-t-.61/a^2,\qquad 6-.61/h^2
$$
and off-diagonal entry $3(\rho^2-\eta^2)/(\rho^2+\eta^2)$. These diagonals are at least $1.89-t$ and $5.18$. The determinant is at least
$$
                (1.89-t)5.18-9(1-t^2)>0
$$
by completing the square. The zero multiplier case is immediate.

If $E>0$, combining (8)–(10) gives
$$
             1.22\le .868+10E+4.02E^2.
$$
At $E=.0342$ the right side is strictly less than $1.22$, contradicting (7). Consequently the displacement is constant. This proves Theorem 1.

## 6. Application to the original square

Take $n=(M+1)(k+1)/2$ sites in a square of side $\ell=P/2$. If the set is reflectable, meaning that every distance of a site from each wall is zero or at least $1/2$, reflecting it in the four walls gives a unit-separated periodic set after merging coincidences. More generally use the [projection test](../square/ReflectedCapacity.md#L127). Project every coordinate strictly less than $1/2$ from an end onto that end. Keep the $n-b$ unchanged sites, where $b$ counts all sites in the open wall bands including the walls. Among the $b$ projected sites retain a separated subset with $w$ noncorner wall points and $c$ corner points, maximizing $2w+c$. All distances to unchanged sites can only increase. The reflected population is
$$
                    N'=4(n-b)+2w+c\le N.                            \tag{11}
$$

**Corollary 3.** If $N'=N$ and any such maximizing projection has a periodic Delaunay triangulation of degree six everywhere, the original sites are exactly the staggered grid (1) in the square, up to symmetry. In particular at $n=120$ every other packing at this spacing satisfies at least one of the following.

* $4b-2w-c\ge63$.
* $4b-2w-c=62$, and every maximizing projection and every periodic Delaunay triangulation of its reflection satisfy alternative 2 of Theorem 1.

*Proof.* At equality in the regular case the projected periodic set is (1) up to translation and symmetry. Choose the axes so that its horizontal primitive period is $2v$. The horizontal reflection axis has height in the row set $y_0+h\mathbb Z$, because a reflection swapping two consecutive rows would change their horizontal parity. A vertical reflection axis has abscissa in $x_0+v\mathbb Z$ by reflecting one row. The opposite walls are $k$ row spacings and $M$ column spacings away. Thus the closed square contains all grid sites of one parity within $0\le i\le M$, $0\le j\le k$. Since the original projected set is exactly the part of its reflection in the closed square, it has $n$ sites, as $M,k$ are odd. No site was discarded. Since $4n-N=2(M+k+1)$, the two numerical alternatives follow at $(19,11)$.

Every boundary grid site has a diagonal neighbor strictly inside the square at distance one. To find one, choose the signs of the index increments to keep both indices strictly interior. Such neighbors were unchanged, since they are interior in the projected grid. Undoing any nonzero projection strictly shortens this particular distance, as the corresponding normal steps $v,h$ are both greater than $1/2$. This contradicts unit separation, proving the corollary. $\square$

For the grid itself, a sufficiently small one-sided neighborhood on the larger-square side has no rigid packing converging to this grid. Here is the precise local argument for fixed $M,k$. In the square of side $\ell$ consider an infinitesimal motion at the grid preserving diagonal lengths to first order or increasing them, with the walls respected. Zero the normal velocity on every wall and reflect to the torus. This only increases the first-order diagonal extensions, since a diagonal step from a wall points strictly into the square. The two projected diagonal fields are nondecreasing on their respective cycles and thus constant. Their corresponding vector field is constant and the two reflection laws make it zero. Every zeroed nonzero normal velocity would have given a strict increase on some diagonal, so all the original velocities were zero too.

Return to unit-square coordinates and let $t_0=1/\ell$. For $t<t_0$ near $t_0$, any labeled feasible configuration $Y$ sufficiently close to the grid $X$ satisfies $\|Y-X\|=O_{M,k}(t_0-t)$. Otherwise a sequence of normalized displacements would have a nonzero limiting infinitesimal motion at $X$. For an active pair at $Y$, writing $d_X,d_Y$ for the two difference vectors, we have
$$
  2d_Y\cdot(d_X-d_Y)=|d_X|^2-t^2-|d_X-d_Y|^2>0
$$
for $t$ close enough. A short segment toward $X$ therefore strictly increases separation, with the walls respected by convexity. By compactness, any sequence of genuine global jumps tending to $t_0$ from below must have limiting optimizers outside this grid class. For $120$ sites the alternatives in Corollary 3 still require analysis. In particular we have not used $T_{120}=t_0$ as a premise, or proved that equality.

The rational checks of the constants, including the tight $k=11$ case, can be repeated from the repository root with `python3 -S -B scripts/peak_paths/square_torus.py`.
