# The endpoint of the high peak

Use the parameter 39 sequence and the notation of [MovingPeak](MovingPeak.md) and [PathBound](PathBound.md). In particular $N=2Mk$, $T=Z-1$, $K=1/e$, $g=2\theta K$, $Q=2\theta K^2$ and
$$
 \Gamma(s)=\frac{N^2}{2BQ}((\ell s)^2-u^2),\quad
 D_0=K-g(L-e)=\frac{21\sqrt3-33}{2},\quad
 \Gamma_{\rm end}=\frac{D_0}{2}.
$$
Here $s$ is unit-square separation. Let $a=u/\ell$ and let $b$ be the maximum separation of the $r_k\ge7$ class of [TwoPeaks](../square/TwoPeaks.md). We distinguish the maximum separation in this class from a maximum of the distance sum.

**Theorem.** Along this sequence,
$$
 \Gamma(b)\longrightarrow\Gamma_{\rm end},\qquad
 b-a\sim\frac{39Q D_0}{192\sqrt3}\,k^{-7}.                         \tag{1}
$$
Every high-class maximizer of separation has the four-site chain described in §§3–4 below, up to symmetry and bounded steps. Its four physical centers tend to corners. Its score gain over $X$ tends to $-4Kc_*\Phi(0,0)<0$. In particular the high class supplies **no** global score maximizer at $b$ for large $k$, and
$$
                   F_n(b)\le S(X)+1.4 .                           \tag{2}
$$
The right trace question at $b$ then concerns only the low class. [LowPeak](LowPeak.md) proves $F_n(b)=F_n(b+)$. The many jumps of MovingPeak lie strictly below $b$ since $\Gamma_*=D_0(2-\sqrt2)^2<D_0/2$. In this note $D_0$ is a number, not a set of cuts.

The upper bound uses the fixed-grid concentration theorem of [PeakLocalization](../square/PeakLocalization.md) for **all** strictly improving competitors in the high class. The new finite checks are listed in §6. The construction giving the lower bound does not assert score optimality.

## 1. A signed test for the limiting chain profiles

Consider any such sequence of competitors. Pass to subsequences as necessary. Write $x_i,H_i,Y_i,G,d_i',\theta_k'$ as in MovingPeak §1. We have (3) there. On every horizontal start except those crossing a vertical wall with mirror-image endpoints,
$$
                         Y_i+Y_{Ti}\ge -O(1/N).                   \tag{3}
$$
Indeed even when an endpoint is on a wall, restoring its horizontal normal increases the absolute horizontal component of the edge. The omitted vertical component of the actual horizontal edge is $O(B)$, and the restored horizontal component is $u+B(Y_i+Y_{Ti})/(2v)$ up to the sign of the reflected copy. This gives (3) since $B=O(1/N)$. A crossing start has horizontal residue $-1\bmod M$.

Of the four consecutive center gaps, call a gap active if it differs from $T$ by boundedly many steps. After extraction all other gaps are shorter by a number of steps tending to infinity. At least one gap is active, by PeakLocalization. There are at most three. A **chain** is a maximal string of sites joined by active gaps, including a single site if appropriate. Choose reference indices at bounded distance from the actual centers with exact step $T$ within each chain. Let $\mathcal A$ denote the limiting phases, and use the low and high sets of starts of length $z$ windows with one and two sites. Endpoints may be omitted.

For a chain of length $r$ with reference indices $m+iT$, $0\le i<r$, let $u_i(j)$ be the limit of the fraction of positive mass in its $i$-th cluster strictly before $m+iT+j$ on the corresponding nearest-center arc. Extract for all fixed integers $j$. The $u_i$ increase weakly from zero to one, with summable tails by the first moment bound. Put
$$
 f_r(u)=\sum_{i=0}^{r-1}u_i^2-\sum_{i=0}^{r-2}u_i u_{i+1}-u_{r-1},
 \qquad y_j=\lim Tm/N+jz\pmod1 .
$$
For $r=2$ this is $f$ in PathBound. The $r+1$ short windows at $m+iT+j$, $-1\le i\le r-1$, have limiting excesses
$$
       K(u_0,\ u_1-u_0,\ldots,u_{r-1}-u_{r-2},\ 1-u_{r-1}).       \tag{4}
$$
The outer windows use the preceding or following whole cluster. The diverging gap margins suffice for this statement, even if two limiting cuts coincide. The sum of their penalties $G$ tends to $-2K^2 f_r(u(j))$. Their conjugate starts all have phase limit $y_j$ by $T^2\equiv1$. At an internal edge the limiting long excess is $K(u_{i+1}(j+1)-u_i(j))$. Consequently when the conjugate window has limiting excess zero and the start does not cross a wall,
$$
                           u_{i+1}(j+1)\ge u_i(j).                 \tag{5}
$$

We will use any bounded step function $w$ satisfying
$$
 w=0\ \text{on high},\qquad w\le g\ \text{on low},\qquad
 \int w=4K,\qquad C(x)=\int_{x-z}^x w(s)\,ds-K\ge0.               \tag{6}
$$
The mean of $C$ is one and $C$ vanishes at the sites, since the sum of the four values is zero. Every PathBound test gives such a $w$ with exactly the same $C$, by combining the four translates. We allow $w$ to be negative. We claim
$$
          \lim\Gamma\ \le\
                \sum_{\rm chains}\sum_{j\in\mathbb Z}
                    C(y_j) f_r(u(j)).                            \tag{7}
$$
An isolated site contributes a nonpositive summand.

Here are details of passage to this limit. Let $x^*$ have mass $A$ at the reference indices. The total negative mass is $O(1/N)$, the four cluster totals are $A+O(1/N)$ and the first absolute moment about those indices is bounded, by PeakLocalization. These estimates also hold after changing the references by bounded steps and using nearest-center arcs. A primitive $b_{i+1}-b_i=x_i-x_i^*$ set to zero at one intervening midpoint has size $O(1/N)$ at all such midpoints and $\sum |b_i|=O(1)$ by summing tails. The function $Nb_i$ is locally bounded in supremum and variation off $\mathcal A$. Pass to a local $L^1$ limit $b_\infty\in L^1$ on the circle. Away from $\mathcal D=\mathcal A\cup(\mathcal A-z)$, both window errors relative to their reference labels, multiplied by $N$, converge locally in $L^1$ to
$$
                V(x)=b_\infty(x+z)-b_\infty(x),\qquad \int V=0.
$$
On the low set $V\ge0$ almost everywhere. Indeed use the sharper ordinary horizontal inequality (4) of MovingPeak on pairs of compact low intervals avoiding the cuts. After multiplication by $N$ the quadratic error vanishes, and the excluded wall proportion tends to zero. By equidistribution of $(i/N,Ti/N)$ and local $L^1$ convergence, the negative part of $V(x)+V(x')$ has integral zero on their product. To justify the use of varying grid functions one can first approximate the limits in $L^1$ by continuous functions, since both index projections are permutations. This is the argument of [PeakSeparation §3](../square/PeakSeparation.md).

Test the diagonal inequality with $C$ cut off within distance $\delta$ of the sites, using a piecewise linear cutoff from zero at distance $\delta$ to one at $2\delta$. Write $C_\delta$ for the product. On the left, summing by parts in $N\sum C_\delta(i/N)x_i$ gives in the limit $-\int C_\delta' b_\infty$. The factors $d_i'$ can be removed by division in the diagonal inequality, with vanishing total error since $\Gamma=O(1)$ and $\sum |G(H_i)|=O(1)$ by localization. The derivative of $C_\delta$ is uniformly bounded since $C$ is Lipschitz and zero on the sites. Letting $\delta\downarrow0$ gives
$$
                    -\int C' b_\infty=\int wV .
$$
On the right the cutoff costs $O(\delta)$ and the constant term tends to $Q\lim\Gamma$. Away from $\mathcal D$, linearizing the penalty and using equidistribution gives, on exhausting that complement, the contribution
$$
             \theta K\int(2\mathbf1_{\rm low}-1)V
                        =g\int_{\rm low}V\ge\int wV .
$$
For the singular contribution use (4) on $|j|\le J$. These lists for different chains are disjoint for large $k$. In the remaining $\epsilon$-neighborhood of $\mathcal D$ the sum of negative parts of $G$ is $O(\epsilon+1/J)+o(1)$. Indeed $H_i\le A+O(1/N)$ since a window meets at most two small fixed center neighborhoods. For $H_i^-$ use [PeakLocalization (5)](../square/PeakLocalization.md), whose error parameter is $O(1/N)$. All the neighboring endpoint masses in that estimate are at least $J-O(1)$ steps from the references, so their sum is $O(1/J)$. The kernel is nonnegative. This proves (7) by taking the limits and then $J\to\infty$, $\epsilon\downarrow0$.

## 2. Reflection types and two-site chains

Reflection of mass indices is $x\mapsto -1-x$ and permutes the four reference indices to bounded error. It reverses cyclic order. A fixed vertex is within bounded distance of $0$ or $N/2$. In the two-fixed-vertex case the other vertices are interchanged and an active edge forces a three-site chain about one fixed vertex. A shift by $N/2$ puts its first index at $-Z$ to bounded error. The other fixed vertex is isolated. In the absence of fixed vertices, reflection fixes two opposite edges. If the exchanged edges are active we have two exchanged pairs, or a four-site chain if a fixed edge is also active. If they are inactive there are one or two internally reflected pairs. This exhausts the possibilities.

### 2.1 Two pairs exchanged by reflection

Choose the references as in MovingPeak (1), to bounded steps, with the first reference one past the median. The endpoint phase interval is closed here. Indeed one can choose the pair and translate by $N/2$ as in [InfiniteJumps §5](../square/InfiniteJumps.md), allowing a bounded discrepancy. Write $t$ for the limiting first phase. For fixed $j$, (5) applies whenever $y_j$ is outside the closed high set $H$ of PathBound, with a possible additional exception at
$$
                             y_j=1-t-z .
$$
To verify this, the low-to-low junctions are $t,1-t-z$. At $t$ the limiting conjugate excess is zero unless the conjugate index stays within bounded distance of the first reference. This follows from the diverging margins and the coincident reference cuts of this exact $T$ pair. In the bounded-distance case let $i=m+j$. Since $Ti-i$ is a multiple of $2M$, we have $Ti=i$ exactly, so (3) gives (5). A wall crossing would have $Ti=-i-Z$ and hence the exceptional phase. This also handles the case of a horizontal row on a wall.

The reflected contribution has the same factors with opposite conjugate phases. Thus the right side of (7) is the PathBound sum. Without the new exception it is at most $D(t)p^2\le\Gamma_*$. With it, link that index to the next as well. The resulting block contains the exceptional index and the next, of coefficient zero since they are sites, and the immediately preceding and following indices. Indeed $1-t-2z$ and $1-t$ are in $H$. There is no further link because $H$ has no consecutive visits. The two remaining length-$e$ arcs are disjoint on each reflected side since $\|3z\|=L>e$. Thus the block coefficient is still at most $2K$. The block proof of PathBound applies unchanged with this grouping and target $.83$.

For the finite check it suffices to use the lines $y+jz=1-t-z$, $-19\le j<19$, already present in the subdivision. Use the closed grouping there. The verifier checks 342 vertices and 642 strict leaves, including the 11-index condition before the terminal block. To specify the truncation, retain whole blocks in the cell until the last block meeting index 19 on each side, omitting that block. Its inward boundary can move at an incident vertex only by the addition of links. The terms between the vertex and cell boundaries can be combined with the common omitted-tail bound by (3) of PathBound, using the square of the total remaining mass. The entire four-index block has coefficient at most $2K$, even if truncated. If the extra link is outside the finite list, the ordinary finite calculation suffices. In particular an extra link out of $19$ or into $-19$ has its adjacent inward link already in $H$, hence the truncated part is already in the last block. The omitted tail may use the exceptional grouping. We obtain $\lim\Gamma\le .83<\Gamma_{\rm end}$.

### 2.2 An internally reflected pair

After a half-period shift choose its first reference $m=(N-Z)/2$. Write $\beta_0=(1-z)/2$. The four limiting sites are $t,\beta_0,1-\beta_0,1-t$ for $t_0\le t\le z/2$. If both pairs are active, $t=z/2$ and the second reference pair is a half-period translate. For this pair $Tm=m$, and with $U=u_0$ the other cumulative is $u_1(j)=1-U(1-j)$. Indeed reflection sends a mass at offset $i$ to offset $-i$ in the other cluster. In (7) pair $j$ with $1-j$. The coefficients add to $C(y_j)+C(-y_j)$, where $y_j=\beta_0+jz$, and the two factors agree. At $j=0,1$ the coefficients vanish.

One has $s=U(-2)\le1/2$ since (3) at $m-2$ gives $U(-2)+U(2)\le1$. Here the conjugate has phase $\beta_0-2z=t_0-z$, a low start for $t>t_0$. If $t=t_0$ the adjacent exchanged gaps are inactive, so their margins diverge. The conjugate's right endpoint is then still before the first site by a diverging number of steps. No mass is lost from the preceding site, which is strictly inside that window. The start $m-2$ is not a crossing.

Put $B_0=C(y_{-1})+C(-y_{-1})$. At $j=-1$ we have $s\le U(-1)\le U(2)\le1-s$ and $u_1(-1)\ge s$. Thus this term is at most
$$
                   B_0((1-2s)^2-s^2).
$$
For $j\le-2$ use (5) unless the corresponding phase is in the closed high set
$$
  [t_0,t]\ \cup\ [1-t-z,1-\beta_0]\ \cup\ [1+t-z,1-t].
$$
The only possible horizontal crossing was $j=0$. The only low-to-low junction of the designated pair has phase $\beta_0$, never met here. Use the left tail of PathBound (5), in descending order of $j$ from $-2$ and without any initially treated blocks. Write $B_i$ for these block coefficients. The resulting bound is convex in $0\le s\le1/2$. At the endpoints it is bounded by the maximum of
$$
                B_0,\quad 0,\quad
                \tfrac14(B_i-B_0-\cdots-B_{i-1}) .
$$
Blocks have at most three members, since two successive visits to the closed high set must meet a shared site endpoint. There is no third visit along this orbit segment. Their length-$e$ arcs are disjoint on each side. The terminal estimate thus still uses $2K$.

The certificate bounds this maximum by $.83$ for a single pair and by $.83/2$ for each of two pairs simultaneously. It uses $-1,\ldots,-19$, and the same return-column construction as PathBound, now with return times between 7 and 11. For two pairs add the half-period translates to the coefficient and cut lists. For one pair all changes are on $2t=a+bz$ with $|b|\le72$, by comparing the high endpoints and their first 11 backward translates with the fixed evaluation cuts $\pm(\beta_0-jz)-iz$ for $1\le j\le19$, $1\le i\le11$. Interpolation and the last block estimate follow as in PathBound. The verifier checks 16 single-pair positions and the double-pair case. Thus none of the two-site chain cases can reach $\Gamma_{\rm end}$.


## 3. Three and four successive sites

For three sites take $m=-Z$, and for four take
$$
                              m=(N-3Z)/2 .
$$
In the second case the middle edge is fixed by reflection, with first index $(N-Z)/2$ up to bounded steps after the half-period choice. In both cases $Tm=m$, so $y_j=m/N+jz$ in the limit, with $m/N\to -z$ modulo one or $t_0$ respectively. Denote the cumulative columns by $(U,V,W)$ or $(U,V,W,D)$, with the final column temporarily denoted by $d$. Reflection of a mass at offset $l$ in column $i$ has offset $r-2-l$ in column $r-1-i$. Consequently
$$
             u_{r-1-i}(j)=1-u_i(r-1-j).
$$
The factor $f_r$ is unchanged by reversing the order and complementing all entries. All $y_j$ with $0\le j<r$ are sites. The nontrivial contribution in (7) therefore reduces to
$$
                \sum_{j\le-1}c_j f_r(u(j)),\qquad
                      c_j=C(y_j)+C(-y_j).                        \tag{8}
$$

On the negative half we impose (5) except at visits to the closed high intervals or to a site or a site translated by $-z$. No negative $j$ yields a wall crossing, since the horizontal residue at internal edge $i$ is $-(r-1)+i+j$ modulo $M$ and $i\le r-2$. The exceptions have no consecutive negative indices. Indeed the additional site and translated-site hits can only be at $j=-1$. For the four-chain the only high interval is $[1+t_0-z,1-t_0]$. For the three-chain the two high intervals are $[1/2-z,z]$ and $[1-2z,1/2]$. In the latter case the limiting sites are $0,z,1/2,1-z$. Direct translation by $z$ shows these two intervals are disjoint from their translates apart from shared endpoints, with any consecutive endpoint hits excluded on the negative orbit. The extra hit at $-1$ has predecessor outside these sets.

There are additional constraints from the starts on the chain itself.

* With three sites, (3) at $m$ gives $U(0)\le V(1)=1/2$. Thus $U,V\le1/2$ on the negative half.
* With four sites, (3) at $m$ gives $U(0)\le V(1)$. At $m+1$ the conjugate is $m+T$ and their two limiting long excesses add to $K(V(2)-U(1)+W(1)-V(0))$. Hence $U(1)+V(0)\le1$. Both starts have no wall crossing. By monotonicity and reflection these two bounds give
$$
                 U+V\le1,\qquad U+W\le1,\qquad V+W\le1           \tag{9}
$$
at every negative index. For instance $W(-1)=1-V(4)\le1-U(0)$.

We may replace the last coordinate $d_j$ by the most recent penultimate level at a strictly earlier required link, hence by the level one or two steps back. In fact this is a lower bound for $d_j$, is nondecreasing and is at most the current penultimate level $w_j$. On $d\in[d_{\min},1]$, $d^2-(1+w_j)d$ attains its maximum at $d_{\min}$ because $(1-d_{\min})(w_j-d_{\min})\ge0$. This replacement increases the upper estimate. In the finite checks we only require $d_j\le w_j$ in addition to the original order constraints.

### 3.1 The tail and the case of a large penultimate level

For the signed tests used below we also check
$$
                             C(x)+C(x+z)\le K .                   \tag{10}
$$
This holds already for PathBound tests by disjointness. Thus a block of consecutive indices linked across exceptions to (5) has total coefficient at most $2K$. On a block with previous level $b$ and last level $a'$ of coordinate $i<r-1$, one has $u_i(u_i-u_{i+1})\le a'(a'-b)$ throughout. Since $d_j(d_j-1)\le0$, summing over the omitted tail gives
$$
                 \sum_{j<-n} c_j f_r(u(j))
                             \le 2K\sum_{i<r-1}u_i(-n)^2 .      \tag{11}
$$
Here $n$ denotes a cutoff only in this section. Use $a'(a'-b)\le (a')^2-b^2$, with a partial last block if needed.

In the four-chain let $\alpha=W(-1)$. If $\alpha\ge .91$, bound the contributions of $U(U-V)$ and $V(V-W)$ on the entire negative half as above by $4K(1-\alpha)^2$ using (9). For $f_2(W,D)$ use the pair $W/\alpha,D/\alpha$ on the negative indices, setting both levels equal to one on the nonnegative indices. This is a PathBound problem at $t_0$ after shifting the median to zero, including the corresponding shift in $y$. At negative indices its high exceptions are covered by $H$ since $y_{-1}=t_0-z$ and there are no other site-endpoint exceptions. Since
$$
              f_2(\alpha u,\alpha v)
                          =\alpha^2 f_2(u,v)-\alpha(1-\alpha)v,
$$
the total is bounded by
$$
              4K(1-\alpha)^2+\alpha^2\Gamma_*<.83 .
$$
The strict numerical bound follows by convexity from the two endpoints of $[.91,1]$.

### 3.2 Finite order constraints and their exact vertices

Take $-n\le j\le-1$. In addition to the order and pair-sum constraints above, allow coordinate interval bounds. Every vertex has each level equal to 0, 1, $1/2$, a bound endpoint, or the complement of a bound endpoint. Indeed tight order constraints identify coordinates and tight pair-sum constraints identify them after complementation. A connected component not fixed by a bound or by an odd cycle of complementations could be moved slightly in both directions. The quadratic $f_r$ is convex, as is seen from half the sum of the squares of the $r+1$ differences in (4) minus $1/2$. The tail bound (11) is convex as well. It suffices to maximize at the indicated grid values, allowing all feasible combinations there.

For clarity, the dynamic program stores, for a prescribed row $v$ at $j$, the largest partial sum ending there. Its predecessors are ordered coordinatewise below $v$, and where (5) applies from $j-1$ they are also bounded in their first $r-1$ coordinates by $v_1,\ldots,v_{r-1}$. Their maximum is therefore a rectangular prefix maximum on the level grid. At $-n$ include (11). This recursion covers every vertex, without enumeration of contact graphs.

One finite case is treated at equality in §4. The remaining domains are as follows. Bounds on the final coordinate $D$ below refer to its replacement described above.

* For $r=3$ use $n=42$.
* For $r=4$ and $D(-1)\le 1/16$, use $n=38$ if $U(-3)\le1/4$ or if $U(-3)\ge1/4$ and $V(-2)\le1/4$.
* For $D(-1)\ge1/16$, when $W(-1)\le1/2$ use $n=40$ and split $U(-4)$ at $1/4$. When $1/2\le W(-1)\le3/4$ use $n=60$ and split $W(-3)$ at $1/2$, splitting $U(-4)$ at $1/4$ on the lower side. When $3/4\le W(-1)\le .91$ use $n=116$ and split $W(-4)$ at $1/2$.

The ten signed tests in [chain.json](../../scripts/peak_paths/chain.json) give a strict upper bound $.084 K<\Gamma_{\rm end}$ on these domains. Their entries are the integrated weights of $w/K$ in units $10^{-12}$ on low intervals, in increasing cyclic order starting with the least left endpoint. Cut at all sites and their translates by $-z$ and at $y_j$ for $-9\le j\le12$. Each site receives weight one in the corresponding exclusive windows. The verifier checks $w\le g$ and evaluates $C/K$ by interval overlap. For nonnegativity and (10) it suffices to check the breakpoints of both functions, hence the cuts and their translates by $\pm z$. Between them the functions are affine.

[The verifier](../../scripts/peak_paths/chain.py) uses integer arithmetic with the same encoding of lengths as PathBound. For partial overlaps with a cell of length $d$ use the exact quotient of the encoded integers, rounding the integrated contribution down by an extra unit and up by two from the floor. This suffices even for negative weights. All cell lengths exceed $.001$, the integer weights have modulus below $20\cdot10^{12}$ and every endpoint error is below $10^{15}/(40000\cdot2^{160})$. Empty and full overlaps are recognized exactly. The recurrence uses upper coefficient bounds for positive factors and lower bounds for negative ones. The estimates thus hold for the real-valued paths.

## 4. The sharp four-chain bound

It remains to consider
$$
            D(-1)\le1/16,\quad U(-3)\ge1/4,\quad V(-2)\ge1/4 .
$$
Use just the four rows $-4,\ldots,-1$ with (11). There is a PathBound test with
$$
        c_{-4}=2K-4D_0,\qquad
        c_{-3}=c_{-2}=c_{-1}=2D_0/3 .                            \tag{12}
$$
Indeed the return columns of height 11 at $t=t_0$ have total base length $L-e$. For starts 1 through 7 the costs in order $-4,-3,-2,-1$ are
$$
  (0,0,0,1),\ (0,0,1,0),\ (0,1,0,0),\ (2,0,0,0),\
  (0,1,0,0),\ (0,0,1,0),\ (0,0,0,1).
$$
This list and the length follow by the same base partition and are checked directly. Allocate integrated mass $K-2D_0$ to start 4, and $D_0/3$ to each of the six other starts, uniformly on these columns. Every four consecutive starts use at most $K-D_0=g(L-e)$. Use zero on the remaining columns.

The four-row maximum with (12) is $D_0/2$. The unique maximizing rows in increasing order are
$$
 \begin{pmatrix}
 0&0&0&0\\
 1/2&0&0&0\\
 1/2&1/2&0&0\\
 1/2&1/2&1/2&0
 \end{pmatrix}.                                                   \tag{13}
$$
The function is strictly convex in these rows, since the endpoint differences in the square sum fix the constant of integration. For the finite vertex check multiply by $12/K$ and use $D_0/K=(9-5\sqrt3)/2$. The coefficients become $-192+120\sqrt3$ and $36-20\sqrt3$, and the target is $27-15\sqrt3$. The routine named *corner* evaluates the recurrence of §3.2 at the grid endpoints in units $1/400$. It substitutes $\lfloor10^{40}\sqrt3\rfloor$ at scale $10^{40}$, and adds one unscaled unit for every row differing from (13). This tests uniqueness as well. All integer coefficients in a difference of two scaled path values before the square-root substitution have modulus below $10^{11}$ by the four-row formula. The nonzero quadratic norm therefore makes the sign exact even with the tie perturbation. Direct substitution gives equality at (13).

This proves the upper bound in (1). Moreover every subsequential extremal profile must have (13). For the actual last column the equality forces $D(-1)=0$ since $W(-1)=1/2$ makes the comparison with zero strict at any positive value. Earlier last-column entries are then zero too. In particular no other reflection type attains the limiting bound. These are necessary profile conditions, without a claim of uniqueness of the finite maximizing packing.


## 5. A four-chain at the corner attaining the bound to leading order

Use the four-chain reference $m=(N-3Z)/2$ and write
$$
                   [j,i]=m+jT+i\pmod N .
$$
Multiplication by $T$ transposes these two coordinates since $Tm=m$ and $T^2=1$ modulo $N$. Here $(T-1)Z/2$ is a multiple of $N$ by the Bézout identity in TwoPeaks. Mass reflection sends $[j,i]$ to $[3-j,2-i]$. All finitely many different pairs in the lists below give distinct indices for large $k$, since $T/N\to z$ is irrational in the limit.

Use two integer arrays $P^0,O$, with unspecified entries zero.

* Give $P^0$ value one at $[j,j-4]$ and $[j,j+3]$ for $0\le j\le3$.
* Give $O$ value one at $[j,-1]$ and $[j,3]$ for $0\le j\le3$. For $-3\le j\le-1$ give it value one at $[j,-1]$ and $-3$ at $[j,j+3]$. Copy these last six entries by mass reflection.

Both arrays are symmetric, of sums $8$ and $-4$. Put $h^0_l=W_l^T(P^0)-2$. The needed integer inequalities are
$$
 \begin{aligned}
     O_i&\ge h^0_{Ti}(2-h^0_{Ti})&& (P^0_i=0),\\
     W_l^Z(P^0)&\ge2,\qquad W_l^Z(O)\ge-2&&
                         \text{for the second bound when } W_l^Z(P^0)=2 .
 \end{aligned}                                                    \tag{14}
$$
For completeness [corner_windows.py](../../scripts/peak_paths/corner_windows.py) verifies them for all large grids. For a mass at $x$ the window of length $h$ changes at $x+1$ and $x+1-h$. Sweep these cuts in the order of $jz$ modulo one relative to $m$, with equal $j$ ordered by the second coordinate, splitting at $m$ when necessary. The fixed comparisons use $0.27518078<z<0.27518080$. The checker lists every start in the short blocks with $h^0\notin\{0,2\}$, transposes its coordinates, and tests the first inequality. It also checks every nonzero $O_i$. This covers 20 nonbinary starts. In the long sweep it checks the two inequalities on the 40 blocks of the joint subdivision.

Set
$$
 x^0=AP^0/2,\quad H^0=Ah^0/2,\quad
 \beta=K/2,\quad d=(3/2-\beta)/4=-\sqrt3/2,\qquad
 h=(d/2-1/8)P^0+O/8 .
$$
Thus $\sum h=4d-3/2=-\beta$. Off $P^0$ the first inequality gives
$h_i\ge G(H^0_{Ti})/(2A^2)$. For long windows with $W_l^Z(P^0)=2$ the second gives
$$
                  \beta z+W_l^Z(h)\ge \beta z+d-1/2=0 .
$$
To create strict margins, let $E$ be the support of $O$ outside that of $P^0$, $r=|E|\le20$ and $\epsilon=N^{-1/2}$. Take
$$
 \widetilde h=h+\epsilon(\mathbf1_E-(r+1000)P^0/8),\qquad
 \widetilde\beta=\beta+1000\epsilon .
$$
The total of $\widetilde h$ is $-\widetilde\beta$. The first bound gains $\epsilon$ on $E$. The second, with $\widetilde\beta z$ included, gains at least $\epsilon(1000(z-1/4)-r/4)>10\epsilon$.

As in MovingPeak §5 add a correction to all diagonal steps. Define
$$
 \begin{aligned}
 R_l&=\widetilde\beta T/N+W_l^T(\widetilde h),&
 L_l&=\theta'_k(A-2H_l^0)R_l,&
 \bar L&=N^{-1}\sum_l L_l ,\\
 x_i&=x_i^0+(Q/N)\widetilde h_i
                   +(Q/N^2)(\widetilde\beta+L_{Ti}-\bar L).
 \end{aligned}                                                    \tag{15}
$$
We have $\sum x_i=4A$, $\sum|x_i|=O(1)$ and $x_{-1-i}=x_i$ by the reflection $l\mapsto-l-T$ of short starts. Hence this gives a genuine packing by [SplitPeaks §1](../square/SplitPeaks.md), with zero normal displacement on the walls. The array $L$ has bounded supremum and variation. Its centered sum sampled by $T$ on any $T$ or $Z$ consecutive indices is $O(1)$ by the translated equal grid argument of MovingPeak §5. Thus
$$
         H_l=H_l^0+QR_l/N+O(N^{-2})
$$
uniformly, including every cut of the correction terms.

In the diagonal test (3) of MovingPeak, on the support of $P^0$ the left hand side grows linearly in $N$. On $E$ the gain in $Q\widetilde h$ dominates the $O(1/N)$ errors, since $\theta'_k=Q/(2A^2)+O(1/N)$. Elsewhere $H^0_{Ti}$ is binary by the sweep, and $QL_{Ti}/N$ cancels the linear term in the penalty. The factors $d'_i=1+O(1/N)$ cost only $O(N^{-2})$ in the latter comparison. Thus all diagonal edges allow
$$
                 \Gamma=\widetilde\beta-\bar L-C/N               \tag{16}
$$
for a sufficiently large fixed $C$. Every original zero long excess becomes at least $10Q\epsilon/N-O(N^{-2})$ by the same sampling bound. Every positive one remains bounded away from zero. Hence the horizontal components exceed the required length, also on the walls. All other pairs have fixed slack.

It remains to compute the mean in (16). We have $\sum R_l=0$. Up to $o(1)$ in the mean, the four main sites carry $h$ mass $d$ each, and the six outside sites at $t_0+jz$, $j=-3,-2,-1,4,5,6$, have mass $-1/4$ each. In the open high interval $(1+t_0-z,1-t_0)$ the window contains two main sites and none of the outside sites. This follows by ordering those six points modulo one, or by using the same bounds on $z$ as for (14). The limiting high value of $R$ is $\beta z+2d=1/2+d$. Since the high length is $e$,
$$
  \bar L\to -ge(1/2+d)=g(L-e)/2,\qquad
  \Gamma\to K/2-g(L-e)/2=\Gamma_{\rm end}.
$$
The actual minimum separation has $\mu\to\mu_4$. For the upper estimate one can use any diagonal off the two finite supports, since the cancellation giving (16) is two-sided on those indices. In the notation of TwoPeaks (2) the scaled projection differs from the odd potential by $O(1/N)$ as in its §5. The short-window differences tend in distribution to $-1,K-1$ with mean zero. Thus $H_k\to K-1$ and $r_k\to4K$. This verifies membership in the required class.

Together with §§1–4 this proves $\Gamma(b)\to D_0/2$. Finally
$$
        b-a=\frac{2BQ\Gamma(b)}{\ell N^2(\ell b+u)} .
$$
Using $\ell\sim\sqrt3 k/2$, $N\sim2\sqrt3 k^2$, $B\sim39/(16k^2)$ and $u\to1$ gives (1).


## 6. Which class supplies the optimal score?

There is a stronger separation between the two notions of maximality. For each fixed $\eta>0$, all sufficiently large terms satisfy
$$
 \begin{array}{l}
 \text{if }\,r_k\ge7\ \text{and}\ \Gamma(\operatorname{sep}_{[0,1]^2})\ge
          \Gamma_*+\eta,\quad S-S(X)<-1 .
 \end{array}                                                       \tag{17}
$$
Here $r_k$ uses the actual separation of the configuration, and the argument of $\Gamma$ is also the actual separation in the unit square.

Indeed we have the uniform two-sided formula on the high class above $a$,
$$
                    S-S(X)=-Kc_*\sum_{i=1}^4\Phi(p_i)+o(1)        \tag{18}
$$
where $p_i$ are the physical positions of the four reference indices, in reflected unit coordinates. The first moment estimate and uniform convergence of the primitive give this by [InfiniteJumps (6)–(7)](../square/InfiniteJumps.md). Restoring normals costs $O(nB/\ell)=o(1)$ in absolute score by the $O(B)$ total retreat in [TwoPeaks §2](../square/TwoPeaks.md), so the one-sided estimate there suffices for equality at this precision.

We use
$$
            \Phi(0,0)>.60,\qquad \Phi(0,y)>.34,\qquad
                            \min\Phi>-.40 .                        \tag{19}
$$
In the notation of [VacancyScore §5](../square/VacancyScore.md), the integer bounds in [check_vacancy_score.py](../../scripts/check_vacancy_score.py) give
$A(0)-\bar A>.126$, $A(1/2)-\bar A>-.072$ and mixed part of absolute value below $.067$. The pure part is $4(A(x)-\bar A)+4(A(y)-\bar A)/3$, with $A$ minimized at $1/2$. This proves the first two inequalities. The last is the center and drop estimate in that note.

In each case other than the exchanged pairs of §2.1, at least two of the four physical centers tend to corners. In fact the fixed vertices of mass reflection, the pair starting at $(N-Z)/2$, and the four-chain starting at $(N-3Z)/2$ all have bounded residues modulo $M$ and $k$, as do their bounded translates by $T$. The opposite pair, if unconstrained, contributes at least $-0.8$ in the limit. Thus (18) gives an upper limit at most $-.4Kc_*<-1$. At the endpoint all four centers tend to corners by §§2–4, proving the stated score limit for high-class separation maximizers.

For the exchanged pairs, if the first physical center tends to a vertical wall, all four do, and (19) again suffices. Otherwise take a subsequence away from the vertical walls. In §2.1 the possible extra exception $y_j=1-t-z$ can then be removed. In fact for $i=m+j$, the conjugate $Ti$ is a diverging number of indices away from the reflected junction $-i-Z$. This follows from the horizontal residues of $Ti+i+Z$, equal to $2(i+1)$ modulo $2M$. The limiting long excess at that junction is zero outside bounded offsets in the sense of (4), since a start at a diverging offset has vanishing tail mass. The start is not a crossing, and (5) applies. Thus the ordinary PathBound gives $\limsup\Gamma\le\Gamma_*$, impossible in (17). This proof allows physical centers on horizontal walls.

Finally choose the fixed odd trigonometric polynomials in TwoPeaks §4 with strict limiting separation parameter larger than $\mu_4$. Their gain is $o(1)$. Indeed use the first equality of TwoPeaks (9). For the smooth part the differences are $N^{-1}f'(m/N)+O(N^{-2})$ whose sum against $\Phi$ tends to zero by the row averaging argument there. For the correction of size $O(1/N)$ sum by parts, using uniform continuity of $\Phi$ at one physical step. These packings have separation strictly above $b$. Consequently for fixed $\eta>0$ every global optimizer in the window $\Gamma(s)\ge\Gamma_*+\eta$, $s\le b$, belongs to the low class. Otherwise its actual separation would satisfy the hypothesis in (17). The low score bound of TwoPeaks proves (2). No jump at $b$ follows from the disappearance of the high class.

### Replay and dependencies

Besides the moving-window checks in [README](README.md), run from the repository root

~~~sh
python3 scripts/peak_paths/wall.py
python3 scripts/peak_paths/chain.py
python3 scripts/peak_paths/corner_windows.py
python3 scripts/check_vacancy_score.py
~~~

The first two scripts use [wall.json.gz](../../scripts/peak_paths/wall.json.gz) and [chain.json](../../scripts/peak_paths/chain.json). The proposal scripts [wall_search.py](../../scripts/peak_paths/wall_search.py) and [chain_search.py](../../scripts/peak_paths/chain_search.py) use SciPy and are unnecessary for verification. The checkers use integer or rational arithmetic and Python's standard library. The endpoint calculation is separate from the lower bound for $J(n)$ in MovingPeak.
