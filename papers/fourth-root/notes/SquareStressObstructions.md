# Two obstructions to a fourth root in the square

## Scope

Let $X$ be a configuration of $n$ distinct points in $[0,1]^2$, with $n\ge2$, at minimum separation $s>0$. For a contact $ij$ at distance $s$, write

$$
A_{ij}v=(X_i-X_j)\cdot(v_i-v_j).
$$

Each active wall gives the corresponding inward normal linear form $B_wv$ on the velocity of the incident point. The first cone $C$ consists of velocities with $Av\ge0$ and $Bv\ge0$. Retain a contact if $v_i=v_j$ for every $v\in C$, and retain a wall if $B_wv=0$ for every $v\in C$. This is the first deletion in [Paper II](https://github.com/RunxuanMa/dyadic-separation/blob/main/papers/polytopes/SeparationPolytopes.tex).

A stress is a nonzero, nonnegative linear dependence among active rows. The maximal stress support $G$ is the union of their supports, including wall rows. Choose a single stress strictly positive on $G$ by adding finitely many stresses. A residual stress $H$ is a stress on the retained rows. Its support is contained in $G$. The right trace is the closure of the configurations whose separation strictly exceeds $s$. A rigid core is a nonempty subsystem of points with zero velocity cone under its own contacts and walls. Such a subsystem is isolated at separation $s$, by taking normalized secants, and excludes $X$ from the right trace.

**Theorem.**

1. If $H$ has a connected component supported on one pair of opposite walls, $X$ contains a rigid core. This holds without an optimality assumption or a restriction on the directions of the other contacts.
2. Suppose $X$ is a local maximum of the sum of pairwise Euclidean distances at separation $s$ and belongs to the right trace. If a residual stress exists, then the component of $G$ containing any chosen connected component of $H$ has a contact whose direction is not a multiple of $45^\circ$ relative to the square.

In particular a finite deletion depth of at least two at a right-trace maximizer requires oblique contacts outside this direction set in the maximal stress support. The proof does not exclude such contacts. Paper II's opening and selection theorems give the implication for the leading exponent of the global optimum.

## 1. Three basic facts

**Linear span.** The span of $C$ is the common kernel of the rows in $G$. Each supported row vanishes on $C$ by positivity. Conversely, if an active row vanishes on $C$, its negative lies in the nonnegative span of the active rows by Farkas' lemma, so that row belongs to $G$. Summing witnesses gives a velocity in $C$ strictly positive on every unsupported active row. Small perturbations of this velocity in the kernel of $G$ stay in $C$. In particular, a kernel vector, even if it violates an unsupported inequality, suffices to disprove retention of a pair.

**Coordinate flows.** Direct all supported edges with nonzero horizontal projection from left to right. Their horizontal forces, equal to the stress weights times the positive horizontal projections, are conserved away from the left and right walls. Every such edge lies on a directed path from the left wall to the right wall, by following positive flows backwards and forwards. The increasing coordinate precludes cycles. The same holds vertically. These statements apply independently to each stressed component, for $G$ or $H$. Every component has an edge, since active wall normals alone at one site are independent. A component using one opposite pair of walls is therefore a straight chain across the square. If a component of $H$ uses both axes, all its velocities in $\ker G$ are zero. Indeed the retained edges force one common velocity by the linear span fact, and the two wall directions kill its two coordinates.

**Rank at a local maximum.** All active rows together have full column rank. Otherwise take a nonzero common kernel velocity $v$. The straight segment $X+\tau v$ is feasible for both signs of small $\tau$, by the squared contact identity. Convexity of every pair distance and local maximality of the sum force equality in the midpoint inequality for each pair. Thus every relative velocity is parallel to the corresponding difference vector, and is zero on each contact by orthogonality. For a noncollinear configuration, any noncollinear triple forces a common dilation factor by the linear independence of two sides. Comparing every further site to two vertices forming a noncollinear triple with it shows $v_i=b+\lambda X_i$ throughout. A contact forces $\lambda=0$. For a collinear configuration, moving an individual site transversely in a feasible direction strictly increases all its distances to the other sites. Such a direction is available at any noncorner point, possibly after choosing its sign. If all points are corners and collinear, there are two points and the wall rows alone have full rank. Finally, any nonzero common translation $b$ tangent to the active walls would permit moving a single vertex maximizing $X_i\cdot b$ by a small positive multiple of $b$. All its pairwise squared distances strictly increase. This proves the rank claim.

## 2. Real embeddings and a spanning row

Let $F=\mathbb Q(s^2)$ and let $K$ be the field obtained by adjoining the coordinates of all supported pair vectors to $F$. Both fields are number fields. To see this, fix the supported pairs and wall incidences, and consider realizations of this support with equal positive edge length and a strictly positive stress. For two such realizations $X,Y$ with lengths $s,t$, respectively, and positive weights $\lambda_e$ from $X$, put $D_eX=X_i-X_j$. Stress equilibrium tested on $Y-X$ gives

$$
(t^2-s^2)\sum_e\lambda_e
=\sum_e\lambda_e\|D_eY-D_eX\|^2.
\tag{1}
$$

Indeed all supported wall equalities are fixed. Here and below the sums run over the supported pairs. Interchanging the realizations proves uniqueness of the squared length and the supported vectors. Their joint value is therefore a singleton definable over the rationals by real polynomial equalities and inequalities, so all its entries are algebraic.

There is exactly one real embedding of $K$ extending the given inclusion of $F$ into the reals. For such an embedding $\sigma$, the conjugated edge vectors realize the same wall equalities. To verify this, first reconstruct one placement with coordinates in $K$. In each connected component, fix the translation of each axis by any supported wall on that axis, or put a chosen root coordinate at zero when there is no supported wall on that axis. Path sums give all remaining coordinates. These linear incidences persist under $\sigma$, as do the squared lengths. Identity (1) uses the positive stress of the original realization alone, so it applies with $t^2=s^2$ even if the image violates other square inequalities. It forces all vectors to be fixed.

Consequently $[K:F]$ is odd, since the remaining embeddings over the specified copy of $F$ come in nonreal conjugate pairs. An equilateral triangle of supported edges would give $\sqrt3\in K$ by taking twice the absolute determinant of two sides divided by $s^2$. By the tower law this requires $\sqrt3\in F$.

Now assume $H$ has a horizontal component spanning the square. Rescale all distances by $1/s$. The box is $[0,m]^2$ with $m=1/s$ a positive integer. In particular $F=\mathbb Q$, so a supported equilateral triangle is impossible. The retained row is $(i,y)$ for $0\le i\le m$ integral. Every site of this row has a supported nonhorizontal edge in $G$. Otherwise vertical force balance also excludes any supported horizontal wall there, and moving just this site vertically in $\ker G$ contradicts retention. Vertical balance then supplies a supported neighbor on every available side of the row.

If $y<m$, choose one such upper neighbor of each site and write it as

$$
(i,y)+(\sin\theta_i,\cos\theta_i), \qquad |\theta_i|\le\pi/6 .
$$

The angle bound follows from clearance against the adjacent row sites and the side walls at the ends. Also $\theta_0\ge0$ and $\theta_m\le0$. Consecutive upper neighbors are distinct, since coincidence would give a supported equilateral triangle. If $\theta_{i+1}<\theta_i$, put $d=(\theta_i-\theta_{i+1})/2$ and $b=(\theta_i+\theta_{i+1})/2$. The squared distance of the neighbors is

$$
1+4\sin d\,(\sin d-\cos b)<1,
$$

since $0<\sin d\le 1/2$ and $\cos b\ge\sqrt3/2$. Thus all $\theta_i$ are zero. This gives a complete next row with supported vertical edges. Its horizontal edges belong to $G$ because a complete row carries a stress of its own. Vertical balance now repeats the argument until the top wall is reached. The same holds below. The complete grid has zero cone by monotonicity of horizontal velocities in each row and vertical velocities in each column, bounded by opposite walls. This proves part 1.

## 3. Horizontal, vertical and diagonal contacts

For part 2 choose a component of $H$ and its containing component of $G$, henceforth denoted by $H_0$ and $G_0$. Both use both axes by part 1. Suppose all directions of $G_0$ are multiples of $45^\circ$. Use unit contact length and set $a=1/\sqrt2$. The square side has the form

$$
L=m+ra,\qquad m,r\in\mathbb Z_{\ge0}.
$$

Indeed each directed horizontal path across the square contains exactly $m$ horizontal and $r$ diagonal steps, by irrationality, and the same count holds vertically. There is a diagonal in $H_0$, since otherwise a whole retained horizontal row would itself give a one-axis residual stress. Thus $r\ge1$.

Each vertex has coordinates $(i+a u,j+a v)$ with $0\le i,j\le m$, $0\le u,v\le r$, all integers. This follows by counting steps along the corresponding coordinate paths. If a vertex has no horizontal projection on any incident edge, follow vertical edges to a vertex with such a projection, using connectedness. The horizontal coordinate is unchanged. The other coordinate is similar. Along axis edges $(u,v)$ is constant, while diagonal steps change both indices by one in absolute value.

### 3.1. Three or more diagonal steps

Write $f(k)=\sin(\pi k/r)$. On $G_0$ define a velocity $w$ by

$$
w_x+w_y=f(u-v),\qquad w_x-w_y=f(u+v)
$$

and take zero elsewhere. It belongs to $\ker G$. Axial edges see equal velocities, diagonals preserve the required projection, and $u=0,r$ or $v=0,r$ on the respective walls gives zero normal velocity. Since $H_0$ is fixed, every one of its vertices has $u-v$ and $u+v$ divisible by $r$. Hence $r$ divides $2u$. A horizontal path of $H_0$ visits $u=1$, excluding $r\ge3$. When $r=2$, $u+v$ is even on $H_0$ and therefore throughout $G_0$ by connectedness.

### 3.2. One diagonal step

For $r=1$, reflection if needed makes the index classes $(0,0)$ and $(1,1)$, since $u+v$ has constant parity. Each diagonal joins $(i,j)$ to $(i+a,j+a)$. Its two coordinate paths force complete chains from the first endpoint leftwards and downwards to the walls, and from the second endpoint rightwards and upwards. A zero-length chain denotes an endpoint on its wall with the corresponding wall reaction.

The index pairs $(i,j)$ of diagonals form a strict antichain. Indeed, if $i<k$ and $j\le l$, the upward chain from the former contains $(i+a,l+a)$ and the leftward chain of the latter contains $(i+1,l)$. Their squared distance is $(1-a)^2+a^2<1$. Interchanging axes handles equality of the first coordinates.

Choose one diagonal of $H_0$. The two horizontal chains just described belong to $H_0$. At each site $(x,j)$ for $x<i$ and $(x+a,j+a)$ for $x>i$ on these chains, no diagonal is possible by the antichain property. A supported vertical edge is necessary, since otherwise the site could move vertically in $\ker G$. Its vertical path requires a diagonal of first index $x$. Thus the antichain has every first index $0,\ldots,m$, so its elements are exactly $(i,m-i)$. This fills the two triangular grids $i+j\le m$ and $i+j\ge m$ in their respective classes. Every site has its two axial coordinates pinned by chains to the walls, since all chain rows vanish on the cone by stress. This is a rigid core.

### 3.3. Two diagonal steps

For $r=2$ there are four outer index classes $(0,0),(2,0),(0,2),(2,2)$ and a central class $(1,1)$. Denote the corners by BL, BR, TL, TR, in the order just given. Each diagonal joins an outer site to the central site $(i+a,j+a)$ of the same integer indices. A BL diagonal at $(i,j)$ forces the entire horizontal and vertical chains from $(i,j)$ to its left and bottom walls, by coordinate flow. The other three corners have the reflected property. We call the diagonal together with its two outer chains a corner assembly. At each outer vertex there is at most one possible diagonal direction, by its index class.

**Ordering the assemblies.** Write $\mathrm{BL}(i,j)$ for the assembly with outer vertex $(i,j)$ and $\mathrm{BR}(k,l)$ for that with outer vertex $(k+2a,l)$, and likewise at the top. Then $i\le k$. Otherwise, if $j\le l$, the horizontal chain from BL contains $(k+1,j)$ too near $(k+2a,j)$ on the BR vertical chain. If $j>l$, the BR horizontal chain contains $(i-1+2a,l)$ too near $(i,l)$ on the BL vertical chain. Apply the reflected versions of this order along the other sides.

Within each corner the indices form a strict antichain in coordinates measured from that corner. For BL suppose $i<k$ and $j\le l$ for two assemblies. If $j=l$, the central site $(i+a,j+a)$ is too near $(i+1,j)$ on the second assembly. If $j<l$, follow the horizontal flow from the first diagonal to its exit through a BR or TR diagonal at $(h,j)$ in integer indices. This path has a full central segment from index $i$ to $h$. It cannot reach $k-1$, since $(k-1+a,j+a)$ would be too near the second BL vertical chain at $(k,j+1)$. Hence $h<k$. A BR exit contradicts the order just proved. A TR exit is also impossible, since the second BL horizontal chain contains $(h+1,l)$ and the TR vertical chain contains $(h+2a,l-1+2a)$, at distance $\sqrt2(2a-1)<1$. Transposing axes handles equal first indices.

**All indices occur.** Fix a horizontal path in $H_0$. It consists of a left outer chain, an entering diagonal, a possibly length-zero central segment, an exiting diagonal, and a right outer chain. Let the two diagonal indices in the horizontal coordinate be $i\le k$. For each index $x<i$ on the left chain or $x>k$ on the right chain, an incident diagonal is impossible by the same-corner antichain property. The site needs a supported vertical edge since it is fixed on $\ker G$ and vertical force balance excludes a wall reaction in the absence of a vertical force. For $i<x<k$, a diagonal is impossible because the two horizontal neighbors leave an angle of $45^\circ$ to any diagonal, violating unit clearance. Again there must be a vertical edge. These vertical edges give vertical flow paths in $G_0$, with both their diagonals at the same integer index $x$. The entering and exiting diagonals themselves also lie on vertical paths. Hence every index $x=0,\ldots,m$ occurs in both a bottom and a top assembly. Vertical paths in $H_0$ give the analogous claim for all left and right indices.

Put $N=m+1$ and let $p,q,b,c$ count the BL, BR, TL, TR assemblies respectively. Along the bottom the BL first indices form a prefix and the BR first indices a suffix, with possible overlap at a single index, by the order and coverage. The same is true on every side. Thus

$$
p+q,\quad b+c,\quad p+b,\quad q+c\ \in\{N,N+1\}.
$$

By the strict antichain property and the two prefixes at BL, its indices are exactly $(i,p-1-i)$ for $0\le i<p$, and the corresponding formulas hold in reflected coordinates for the other three corners.

If $p=0$ then $q=b=N$ and $c\in\{0,1\}$. If $c=1$, the central site of indices $(m,m)$ has two opposite supported diagonals and a third, no axial contact by the angle constraint, and no fourth supported diagonal. This precludes positive equilibrium. If $c=0$, each central diagonal endpoint has just two opposite supported diagonals. It admits a transverse velocity on its own in $\ker G$, precluding retention of either diagonal. By symmetry we may therefore assume all four counts are positive.

**The forced grid.** The outer sites fill four triangular grids by their chains, for example $i+j\le p-1$ at BL with $i,j\ge0$. Each of these sites is on a horizontal and a vertical supported chain to its two walls. For each central row $j$ there is a unique entering location and a unique exiting location, in integer indices

$$
\ell_j=\max\{p-1-j,\ b-1-(m-j)\},\qquad
r_j=\min\{m-q+1+j,\ 2m-c+1-j\}.
$$

For example at the left either BL or TL supplies a nonnegative index. When both occur, they coincide at index zero. The formula on the right is its reflection. Horizontal flow forces $\ell_j\le r_j$ and every site and horizontal edge in that segment. The vertical version forces all column segments. They describe the same grid, namely the integral sites of the polygon

$$
\begin{split}
P=\{(x,y)\in[0,m]^2:\quad
&x+y\ge p-1,\quad (m-x)+y\ge q-1,\\
&x+(m-y)\ge b-1,\quad (m-x)+(m-y)\ge c-1\}.
\end{split}
$$

Shift this central grid physically by $(a,a)$. All contacts among the listed sites are supported. Within each grid the unit edges are exactly the horizontal and vertical ones supplied by the chains. For adjacent outer grids the side counts give a coordinate gap of at least $2a$. For opposite grids, the sums of the coordinates at TR exceed those at BL by at least $4a$ since $p,c\le m+1$, and reflection treats the other pair. A central site at unit distance from a BL site must have the same integer indices, because $(k+a)^2+(l+a)^2=1$ for integers $k,l$ implies $k=l=0$. The common indices lie on the BL cut and hence give exactly a listed diagonal. Reflection handles the other corners. The only wall incidences are at outer chain ends and carry positive reactions, by force balance.

**Coverage and rank.** No further point fits. Here is a decomposition giving strict coverage by open unit disks centered at the listed sites.

* The four outer triangles and the shifted polygon $P+(a,a)$ have grid covering radius at most $1/\sqrt2$. The cuts remove triangular corners with disjoint interiors by the side count conditions. Their boundaries follow unit-cell diagonals, so the polygons split into unit squares and half-squares with listed vertices. In degenerate cases a listed singleton or a unit segment has the same bound.
* Between each outer sloping side and its translated central cut the width is $1$. This strip splits into rectangles of sides $1,\sqrt2$ with listed corners and covering radius $\sqrt3/2$. When the side is a single point the connecting segment has listed endpoints.
* Along the bottom the remaining gap has base from $(p-1,0)$ to $(m-q+1+2a,0)$ and opposite side from $(p-1+a,a)$ to $(m-q+1+a,a)$. Its upper length is $m+2-p-q\in\{0,1\}$. It splits into two right triangles of legs $a,a$ and possibly a rectangle of sides $1,a$. Every point is at distance strictly less than one from a listed vertex. For the triangular pieces use the two endpoints on the sloping edge, which are a distance $1$ apart. The triangular piece lies in the square of side $a$ with these two sites at opposite corners, so its covering radius is at most $a$. For the rectangle its two upper corners suffice, with covering radius at most $\sqrt{1/4+a^2}=\sqrt3/2$. The other three gaps are reflections with the appropriate counts.

For clarity, the listed regions tile the square. In the inset box $[a,m+a]^2$ the four removed corner triangles in the definition of $P$ are disjoint in their interiors. Within each such triangle the outer grid triangle and its connecting strip fill up to the cut. For example a point with $x,y\ge a$ and $x+y\le p-1+2a$ lies in the BL triangle if $x+y\le p-1$, and otherwise subtracting $(d,d)$ with $d=(x+y-p+1)/2\le a$ places it on the BL sloping side. In the lower band $0\le y\le a$, the interval $y\le x\le L-y$ splits at $x=p-1+y$ and $x=m-q+1+2a-y$. The part between the splits is exactly the bottom gap. The left part is filled by the BL triangle and strip, since $x\ge y$ and $x-y\le p-1$ let us subtract $(d,d)$ as above whenever $x+y>p-1$. The right part follows by reflection. The other three bands, each restricted to points closest to its own outer side, follow by reflection.

Now every point, every contact, and every active wall belongs to the supported arrangement. The rank fact for local maxima forces the common kernel to vanish. Positivity of the stress forces the cone to equal this kernel. The entire configuration is therefore rigid, contradicting membership in the right trace. This proves part 2.

## Consequence and boundary of the result

For unrestricted square configurations the first part rules out any surviving straight stress across opposite sides. For local maxima on the right trace the second part also rules out every residual component whose containing stress component uses only the four unoriented directions $0^\circ,45^\circ,90^\circ,135^\circ$. Neither claim bounds the number of sites. The unrestricted question of a fourth-root leading loss for the global maximum requires controlling the other directions and comparing the right-trace maximizers.
