# Degree defects at area excess below one half on a flat torus

Throughout, the unit is the minimum separation of centers. Write $\alpha=\sqrt3/2$. Use a flat torus with shortest nonzero period greater than six. For $N$ sites set
$$
                 E_0=\operatorname{area}(\text{torus})-\alpha N.
$$

**Theorem 1 (one flip).** If $E_0<1/2$, every periodic Delaunay triangulation of a unit-separated set is either six-regular or becomes six-regular after one **combinatorial** diagonal flip. In the second case exactly two sites have degree seven. They are adjacent, and the two vertices opposite their common edge both have degree five. There are no other degree defects. The flip need not be a geometric Delaunay flip.

**Theorem 2 (square periods).** For
$$
 M^2=3k^2-2,\quad M,k>0\text{ integers},\quad k\ge11,\quad
 N=2Mk,\quad P=\frac{2Mk}{\sqrt{M^2+k^2}},
$$
the smallest side of a square torus carrying $N$ unit-separated sites is $P$. At equality there is just one set up to translation and square symmetry, namely
$$
  (iv,jh)\pmod P,\quad i+j\equiv0\bmod2,\quad
  v=\frac{k}{\sqrt{M^2+k^2}},\quad h=\frac{M}{\sqrt{M^2+k^2}} .
$$
This theorem includes $N=418$ without an asymptotic threshold. See §6 for the consequence and the remaining gap for 120 sites in a square.

## 1. A charge for the smallest angle

We use [SquareTorus §§1–2](SquareTorus.md). Their population argument works on any torus as above. Completing to a saturated packing would require at least $\alpha$ more area than $\alpha N$ for a single additional site. Thus the covering radius is strictly below one. Each Delaunay triangle has circumradius less than one, its angles are strictly between $30^\circ$ and $120^\circ$, and its side lengths are below two. Lifting any 3-cycle gives a closed triangle, since its length is less than the shortest period. The faces yield a simplicial triangulation because every edge has length less than two and each relative displacement of this size is unique. Cocircular polygons may be triangulated arbitrarily and periodically.

On a face $T$ let $x\le y\le z$ be the squared side lengths in increasing order and $A\le B\le C$ the opposite angles. Write
$$
 d_i=1-\frac{3\theta_i}{\pi},\qquad n_T=\max_i d_i,\qquad
 g(q)=.035\min(q-1,2).
$$
Here $d_i$ is local to this face. Its sum over all faces at a vertex of degree $b$ is $b-6$. Put
$$
 H_T=\sum_i \varepsilon_i \min((x_i-2)_+,1),\quad
 W_T=|T|-\alpha/2-H_T/8,
$$
where $x_i$ is the squared side opposite $\theta_i$ and $\varepsilon_i$ is $-1$ at obtuse angles, $+1$ otherwise. Opposite angles at each edge sum to at most $\pi$, so $\sum_T W_T\le E_0$.

**Lemma 3.** For every such triangle,
$$
 \begin{split}
 W_T&\ge n_T/4,\\
 W_T&\ge1/16\quad\text{if }z\ge2,\qquad
 W_T\ge1/8\quad\text{if }y\ge2,\\
 W_T&\ge -d_r/8+g(|r-p|^2)+g(|r-q|^2)
               \qquad(T=pqr).
 \end{split}                                                      \tag{1}
$$
The last inequality applies with any choice of $r$.

*Nonobtuse triangles.* If $z\ge2$, we have
$$
 \begin{aligned}
 |T|&\ge1/2,\\
 W_T&\ge 1/16+.24(|T|-1/2),\\
 W_T&\ge\max\{1/8\cdot\mathbf1_{\{y\ge2\}},\
          1/16+g(x)+g(y),\ 1/32+g(x)+g(z),\ g(y)+g(z)\}.
 \end{aligned}                                                     \tag{2}
$$
Here is a finite check. Intersect the unit subboxes of $[1,4]^3$ with $x\le y\le z\le x+y$, selecting the lower bound $z\ge2$, and $y\ge2$ when needed. All bounds compare a positive multiple of the concave area with a function affine on each box. In this region the vertices have integer coordinates except possibly $(3/2,3/2,3)$. Indeed, without the equality $z=x+y$ the ordering gives only equal-coordinate blocks pinned at integers. With it, $y=z$ is impossible and $x=y$ can give the half-integer case. If neither order constraint binds, two box endpoints fix the third coordinate. At the resulting triples the bounds follow by substituting $16|T|^2=4xy-(x+y-z)^2$. The [rational check](../../scripts/peak_paths/one_flip.py) includes all vertices.

For the last line of (1), note that $C\le90^\circ$, $B\le75^\circ$ and $A\le60^\circ$. For the first line, if $A\ge45^\circ$ then $n_T\le1/4$. If $A<45^\circ$, then
$$
               |T|\ge\tfrac12\cot A\ge 1/2+(\pi/4-A).
$$
The first bound follows from the sine rule and $\sin B\sin C\ge\cos A$, the second from the derivative of cotangent. Now $3/(4\pi)<.24$ suffices in (2).

If $z<2$, then $H_T=0$. For $A\le45^\circ$ use the same cotangent bound. For $A>45^\circ$ the sine chord estimate in [SquareTorus §1](SquareTorus.md) gives $W_T\ge 2(1-\alpha)n_T> n_T/4$ when $n_T>0$. For the last inequality in (1), if $d_r\ge0$, the edge estimate there gives $W_T\ge (1-\alpha)\sum_i(x_i-1)/2$. If $d_r<0$, write the two incident squared sides as $a,b$. At fixed angle $\theta_r$ the area is $\sqrt{ab}\sin\theta_r/2$. At $a=b=1$ the sine chord on $[60^\circ,90^\circ]$ bounds the excess below by $-(1-\alpha)d_r\ge-d_r/8$. Its partial derivatives in $a,b\in[1,2]$ are at least $\alpha/(4\sqrt2)>.15$, more than sufficient to pay the two $g$ terms.

*Obtuse triangles.* If $y\ge2$, then $B\ge45^\circ$, $C\le105^\circ$, $H_T\le0$ and $W_T\ge1/4$ as in [SquareTorus §1](SquareTorus.md). This suffices since $-d_r/8\le3/32$ and $g\le.07$.

Otherwise put $C=\pi/2+u$ and $q_C=3C/\pi-1$. We have $H_T=-\min(z-2,1)$ and $z\ge 2+2\sin u$. With $W_0=\cos u/2-\alpha/2+\sin u/4$,
$$
 \begin{aligned}
 W_T&\ge W_0+\tfrac12(\sqrt{xy}-1)\cos u,\\
 W_0&\ge q_C/8\ge1/16 .
 \end{aligned}
$$
Indeed $W_0-q_C/8$ is concave with nonnegative endpoint values for $0\le u\le\pi/6$. By the sine rule,
$$
 \tan((B-A)/2)=
 \frac{\sqrt y-\sqrt x}{\sqrt y+\sqrt x}\cot(C/2),
 \qquad B-A\le \sqrt{xy}-1 .
$$
Hence $n_T/4=q_C/8+3(B-A)/(8\pi)\le W_T$. The extra area term above $W_0$ is at least $.15(x+y-2)$ by its two partial derivatives, proving the last line of (1) at the largest angle. At the other angles $d_r\ge0$ and it remains to pay for $g(z)$ and one short side. If $z\le2.75$ then $g(z)\le.06125<1/16$. Otherwise $-H_T/8\ge.75/8>.07$ and $|T|-\alpha/2\ge.15(x+y-2)$. This proves (1). $\square$

## 2. Where degree seven can occur

Every 3-cycle is a face. Indeed it lifts to a triangle of area strictly less than $\sqrt3$ by its side lengths. With $j$ sites inside, the disk would be triangulated by $2j+1$ faces of area at least $\alpha/2$. Thus $j\le1$. A single interior site would have degree three, impossible since each angle is less than $120^\circ$.

The total positive and negative degree defects are equal and each at most three by the first two sections of [SquareTorus](SquareTorus.md). These estimates only use $E_0<1/2$ and the size of the shortest period. A single unit of each sign is impossible by the [torus triangulation theorem of Izmestiev et al.](https://doi.org/10.1007/s10711-012-9782-5).

No vertex has degree at least eight. Otherwise the sum of $n_T$ on its incident triangles would be at least two, costing $1/2$ by (1). Any two degree-seven vertices are adjacent, since otherwise their stars share no triangles and would likewise cost at least $1/2$.

Suppose there are three degree-seven vertices. They span a face $T_0$. Sum the $d_i$ at these three vertices over all faces. The result is three. The central face contributes zero. On each of the three other triangles sharing an edge with $T_0$, the sum at the two selected vertices exceeds $n_T$ by at most $1/2$. Indeed their sum equals $3\theta/\pi-1$ at the opposite angle $\theta$, and $n_T$ dominates the average of the two numbers. The possible excess is at most $1/4$ for an opposite angle at most $90^\circ$.

If at most one of the three opposite angles is obtuse, the sum of the excesses is at most one and $\sum n_T\ge2$, which is impossible. Otherwise two sides of $T_0$ have squared length at least two, so $W_{T_0}\ge1/8$. On all the other faces the sum of $n_T$ is at least $3-3/2=3/2$, hence their total cost is at least $3/8$. Again the available area is exceeded.

## 3. The two opposite sites

Only the case of two adjacent degree-seven vertices $p,q$ needs further analysis. Call the two incident faces $pqr,pqs$. We first show that at least one of $r,s$ has degree less than six.

Suppose instead that both have degree six. Assign weight one to each of $p,q$, weight $1/2$ to each of $r,s$, and zero elsewhere. Charge a face one quarter of the weighted sum of its three $d_i$. The total charge is $1/2$. We claim it is paid by the $W_T$.

For the two faces on $pq$, their charges are respectively $-d_r/8$ and $-d_s/8$. By (1) we can also reserve $g(|e|^2)$ for the other face at each of the four edges $pr,qr,ps,qs$.

For any remaining face its charge is at most $n_T/4$ unless the weights are $(1,1/2,0)$ in some order. Indeed for $(1,1/2,1/2)$ use $\sum_i d_i=0$, and in the other ordinary cases the total weight is at most one. In the exceptional case the charge exceeds $n_T/4$ by at most
$$
                 \frac18\max(0,\min(d_i,d_j)),
$$
where $i,j$ are the two positively weighted sites. If these deviations are both positive, the angle $\theta$ opposite their common edge exceeds $\pi/3$. The excess charge is then bounded by
$$
 \frac1{16}\left(\frac{3\theta}{\pi}-1\right)\le g(|e|^2).
$$
To check this, $|e|^2\ge2-2\cos\theta$ from the other two side lengths, so $|e|^2-1\ge\sqrt3(\theta-\pi/3)$ by integrating $2\sin\theta$. Also $\sqrt3/(16\pi)<.035$ and the left side is at most $1/16$. The edge is one of the four edges with reserves. Each reserve can be used only once. This proves the claim about the total charge, contradicting $\sum W_T<1/2$.

## 4. The flip

The two opposite sites $r,s$ are distinct and not adjacent. Otherwise the four vertices would span the four faces of a tetrahedron, since all 3-cycles are faces. This would be a closed component of a torus triangulation. We may flip the edge $pq$ to $rs$ in the abstract triangulated surface. This lowers both degrees seven to six and adds one to the degrees at $r,s$. At least one of these two started below six. If they were not both of degree five, the new triangulation would have just one degree five, one degree seven and all other degrees six, again impossible by the cited torus theorem. This proves Theorem 1.

## 5. Why a flip is impossible on the square orbit

For Theorem 2 use the notation and estimates of [SquareTorus](SquareTorus.md), in particular $D=\alpha N$, $X=M^2+1$ and $E_0=P^2-D<1/2$. The displayed grid in Theorem 2 is feasible. It suffices to prove uniqueness on the torus of side $P$, since any smaller side would, after scaling, give a set with strictly larger separation on that torus.

If no flip is needed, [SquareTorus Theorem 1](SquareTorus.md) applies. Otherwise use the new abstract six-regular triangulation and the original physical positions. The new diagonal is assigned the displacement in the same lift as the two old triangles. This has length at least one by separation. There is a continuous piecewise affine map from the new equilateral development to the old physical torus with the same periods as before. Indeed, keep the old map on the edges outside the open quadrilateral, and map the new diagonal and the two new triangles affinely in that lift. This replacement is homotopic relative to the boundary to the original filling, by linear interpolation in the plane. Local injectivity of the replacement is unnecessary.

To check that the period determination still works, let $B$ be the sum of $|e|^2-1$ on the old edges. By [SquareTorus (4)](SquareTorus.md), at most three old edges have squared length at least two. Hence $B<3.74+2\cdot3=9.74$. The sum of the squared diagonals of the quadrilateral is bounded by the sum of the squares of its four sides, by the parallelogram identity with the correction for the diagonal midpoints. The new sum of $|e|^2-1$ is therefore at most $2+2B<21.48$. In the average derivative bound of [SquareTorus §3](SquareTorus.md) we may take $t=21.48/N$. The trace argument uses only
$$
                     Dt^2\le\alpha (21.48)^2/418<1.
$$
Thus the periods in the equilateral development again have lengths $M,\sqrt3k$ along the indicated axes. Each of the $2k$ horizontal rows consists of $M$ edges and has physical period of length $P$.

Mark every row to which one of the two new triangles belongs, and every row containing an unchanged triangle that was incident to $p$. A triangle belongs to the row of its horizontal edge. At most seven rows are marked, since five of the old triangles at $p$ remain. On each unmarked row all triangles are original faces. If one has a squared side at least two then already $W_T\ge1/16$. Otherwise all the $H_T$ on this row vanish and the original horizontal-edge argument of [SquareTorus §4](SquareTorus.md) applies. Either way the row contributes at least $2f(1+d)$, since $f(1+d)<.012$ there.

The seven **original** faces incident to $p$ are disjoint as a list from all the unmarked rows, and together cost at least $1/4$ by the degree at $p$ and (1). All other original faces have $W_T\ge0$. But [SquareTorus (6)](SquareTorus.md) gives
$$
       E_0-(2k-7)\,2f(1+d)<.0164+14\cdot.012<1/4.
$$
This contradicts the area budget. Thus every original Delaunay triangulation is six-regular and Theorem 2 follows.

## 6. A second torus and the square of centers

There is also a square torus of side $P/\sqrt2$ with exactly $Mk$ sites, obtained by taking the extra period $(P/2,P/2)$ of the grid. This is a period because $M,k$ are odd. Conversely the period lattice generated by $(P/2,P/2)$ and $(P/2,-P/2)$ contains $P\mathbb Z^2$ with index two. The lift of any competing set to the square torus of side $P$ is unit-separated with $2Mk$ sites. Theorem 2 and the fact that each square symmetry preserves the extra period modulo $P\mathbb Z^2$ give optimality and uniqueness on the smaller torus as well. The two populations start at $418,5822,\ldots$ and $209,2911,\ldots$ for $k\ge11$.

For context, these are the directions of Type I with $(a,b)=(M,k)$, and after a $45^\circ$ rotation of Type II with $(a,b)=((M+k)/2,(M-k)/2)$, in [Connelly, Funkhouser, Kuperberg and Solomonides](https://doi.org/10.1007/s00454-016-9843-x) ([preprint](https://arxiv.org/abs/1512.08762), §§2–3 and Conjecture 3). Their continued-fraction families motivate a maximal-density question. The proof here is for the displayed parameters, with the number of sites determined by the formulas.

Now return to an ordinary closed square of side $\ell=P/2$ with $n=(M+1)(k+1)/2$ sites. Use $b,w,c$ from the [projection test in SquareTorus §6](SquareTorus.md). Theorem 2 and the proof of Corollary 3 there show that
$$
        4b-2w-c\ge 2(M+k+1)+1
        \quad\text{for every packing other than the staggered grid
        and its square images}.                                   \tag{3}
$$
Indeed equality in the reflected population bound now forces the staggered grid without any degree assumption. The grid on the torus has a six-regular Delaunay triangulation, since its two unit steps and horizontal step form acute triangles with opposite angles across each edge summing to less than $\pi$. In the square, undoing the projection is excluded by the fixed interior neighbors as before.

For $n=120$ a nongrid competitor must therefore have $4b-2w-c\ge63$ at $\ell=209/\sqrt{482}$. The same test applies to a feasible limit at this spacing of global optimizers at genuine jumps tending to it from below, because of the local rigidity argument in [SquareTorus §6](SquareTorus.md). Packings satisfying the inequality can lose sites under projection and reflection. They remain to be controlled. Neither the unrestricted packing endpoint in the square nor the value of $J(120)$ is determined here.

To reproduce all finite comparisons from the repository root, run

~~~sh
python3 -S -B scripts/peak_paths/square_torus.py
python3 -S -B scripts/peak_paths/one_flip.py
~~~
