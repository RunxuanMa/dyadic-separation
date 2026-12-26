# Population, density and symmetry in Lean

The basic arithmetic declarations live in `Jammed.Population` and allow an arbitrary positive side parameter $L$. The geometric and refined results in `Jammed.Plane.Alphabet` and `Jammed.Plane.Refinement` use $L=\sqrt2(2+\sqrt3)$. Write $P=\pi/(4L^2)$ and $q=1/L$. A side index $m$ gives radius $r_m=1/[2(mL+1)]$. For $n>0$ the fraction is $n\pi r_m^2=P/t_m^2$ with $t_m=(m+q)/\sqrt n$.

## Integer allocation

With $H$ available cavities and a population deficit $D$, suppose

$$
24\le D,\qquad D+18\le 7H.
$$

Then $a=(2D\bmod 7)\le6$ and $b=(D-4a)/7$ are nonnegative integers, since $4a\equiv D\bmod 7$. Moreover $a+b=(D+3a)/7\le H$. The lemma `allocate` proves this including $D\le7b+24$. Empty cavities account for the unused capacity.

The original array has base population $23m^2+4m$ and $H=(m-1)^2$. For $23P<A<B<30P$, put $u=\sqrt{P/B}$ and $v=\sqrt{P/A}$. The theorem `mesh_room` uses all integers $m$ in $[u\sqrt n-q,v\sqrt n-q]$ and gives a common positive coefficient

$$
c_0=\min\{(v-u)/2,(1-23v^2)/14\}
$$

for the bounds on the number of radii divided by $\sqrt n$ and on $b/n$. The strict band inequalities absorb the surface terms. The error coefficient is $2Pv/u^4$. This version can use binary choices in the seven-site fillings alone.

## Checkerboard and the closed band

Index both coordinates from $0$ to $m-1$. Keep the outer frame full. Among the remaining cells open those with even coordinate sum. Removing the frame preserves the color. In a $k$ by $k$ square, equal-parity pairs number $\lceil k/2\rceil^2+\lfloor k/2\rfloor^2=\lfloor(k^2+1)/2\rfloor$. Thus, for $m\ge2$,

$$
Q=\left\lfloor\frac{(m-2)^2+1}{2}\right\rfloor,\qquad
F=m^2-Q,\qquad H=(m-1)^2+Q,\qquad s=16m^2+4m+7F .
$$

Here $Q$ counts opened cells, $F$ counts compulsory full cells and $H$ counts optional cavities. The definitions `Board.Q`, `Board.F`, `Board.H` and `Board.base` use natural subtraction, including the degenerate cases. The identities and estimates used for $m\ge2$ are

$$
s+7H=23m^2+4m+7(m-1)^2,\qquad
2s\le39m^2+36m,\qquad 2F\ge m^2 .
$$

Take $(39/2)P\le A<B\le30P$, with $u,v$ as above. The theorem `Board.mesh_explicit` uses the integers in

$$
[u\sqrt n+2,\ v\sqrt n-(2+q)].
$$

Since $30u^2\ge1$ and $39v^2\le2$, every such $m$ with $n\ge1$ satisfies

$$
m\ge3,\qquad 39(m+2)^2\le2n,\qquad n\le30(m-2)^2 .
$$

These inequalities give both margins for $D=n-s$, as well as $n\le60F$. They also give $n\le23(m-1)^2+4(m-1)+7(m-2)^2$. The last inequality is a numerical witness that the fully filled smaller array has enough sites to certify a strictly larger feasible radius after restricting to $n$ sites.

If $(v-u)\sqrt n\ge8+2q$, the interval has length at least $(v-u)\sqrt n/2$ and at least two. It contains at least $(v-u)\sqrt n/4$ integers. All selected $t_m$ lie in $[u,v]$. For any target $\varphi\in[A,B]$, project $\sqrt{P/\varphi}\sqrt n-q$ onto the trimmed interval, then round inside it. The two errors are bounded by $2+q$ and $1$. For positive $x,y\in[u,v]$,

$$
|P/x^2-P/y^2|\le(2Pv/u^4)|x-y|.
$$

Consequently the following constants suffice for the respective mesh size, full-cell count and density error.

$$
c=\min\{(v-u)/4,1/60\},\qquad C=(2Pv/u^4)(3+q).
$$

The cardinality and full-cell bounds are $c\sqrt n$ and $cn$. The error is at most $C/\sqrt n$. The quantifier in `Board.limit` ranges over **every** target in the closed band, including both endpoints. It chooses $m(n),a(n),b(n)$ defined on all natural numbers with the population and capacity requirements valid eventually. The density converges along all integers. Exact attainment of an endpoint at finite $n$ is unnecessary.

## Words and representatives

A configuration here is a finite set of pairs of real coordinates. Disk labels have already been removed. `move W` optionally exchanges the axes, then independently replaces either output coordinate $x$ by $W-x$. `Equivalent W` means equality of sets after one such transformation. These formulas include all eight symmetries of the square $[0,W]^2$ for $W>0$. Composition, inversion and the equivalence laws are proved directly. `extract` removes one ambient orbit at a time, even if only part of that orbit lies in the finite family. Each removal costs at most eight configurations.

Given an injection from binary words of length $b$ into configurations, `representatives` produces at least $2^b/8$ inequivalent members. When $b\ge cn$ with $c>0$, `exponential_representatives` gives $\exp((c\log 2)n/2)$ eventually. In the checkerboard application one can use $b=F$, independently of the number of seven-site optional fillings. A common coefficient for both mesh size and exponential multiplicity can be chosen as $\min\{c,c\log(2)/2\}$.

For a finite alphabet with weight $p(x)$, `Slots.card_word` proves that the number of length-$H$ words of total weight $k$ is

$$
[z^k]\left(\sum_x z^{p(x)}\right)^H.
$$

`Slots.independent` combines this with $F$ compulsory binary choices and the factor-eight loss, conditional on an injective realization into point sets. The geometric realization and its injectivity are proved for all the square arrays considered below.

## Circular gap enumeration

Label the twelve tip directions from $0$ to $11$. The type `Gaps.Pattern k` selects $k+1$ of them in increasing order, subject to gaps between two and five inclusive, also across the cut. The sum of the gaps forces three to six selected tips. If the closing gap is $g$, the first index can be any integer from $0$ to $g-1$. The remaining $k$ gaps form a word of sum $12-g$. The equivalence `Gaps.coding` proves both directions of this description, with partial sums recovering every index. Strict monotonicity makes the map to unordered tip sets injective.

For $T(z)=z^2+z^3+z^4+z^5$ the count at length $k+1$ is

$$
\sum_{g=2}^5 g\,[z^{12-g}]T(z)^k .
$$

The coefficient recurrence gives $40,93,36,2$ for lengths $3,4,5,6$, respectively. These counts use fixed directions. The square symmetry quotient comes later. Include one empty state, every one of these centered states and the two six-tip states without a center. The map to a center bit and an unordered tip set is injective and preserves population. The resulting polynomial in `Gaps.inventory_filling` is

$$
1+40z^4+93z^5+38z^6+2z^7.
$$

## Geometric classification of a fixed cavity

The `Alphabet` modules start with arbitrary real coordinates. The polygon is the convex hull of twelve fixed disk centers. Its edges impose no extra constraints on motions. Lengths in these modules are scaled so that the squared disk diameter is $8$. The squared circumradius is $T=16+8\sqrt3$.

Choose a rim vertex $B$ maximizing $d=B\cdot p$ for the point $p$ under consideration. Comparison with the adjacent vertices gives $|\det(B,p)|\le(2-\sqrt3)d$. Hence $d\ge0$ and $d^2\ge(T-2)x$ for $x=|p|^2$. Separation from $B$ gives $2d\le x+T-8$, so $(x-8)(2T-x)\le0$. Inside the circumdisk this forces $x\le8$. At equality $d=T/2$ and $\det(B,p)=\pm4$, identifying one of the twelve exact tips. The inner disk lies in the polygon, as follows already from the four axial vertices.

A locally blocked noncentral disk has a rim contact, since otherwise the velocity $p$ is feasible for that disk. A rim contact implies $x\ge20/3$. With a central disk, every other disk therefore lies at a tip. Without a central disk, the following argument rules out all intermediate radii.

* Write $J$ for positive rotation by $90^\circ$ and $R$ for positive rotation by $60^\circ$. The velocity $Jp-p$ forces the existence of a contacting disk $q$ with $\det(p,q)>0$. Otherwise that velocity would be feasible.
* The contact equation and $20/3\le |p|^2,|q|^2\le8$ give $|Rp-q|^2\le1/5$ and $\det(Rp,q)\ge0$, with strict determinant if $|p|^2<8$.
* Follow six such contacts $p_0,\ldots,p_6$ and put $x_j=R^{6-j}p_j$. Then $|x_j-x_0|^2\le j^2/5$, so $x_j\cdot x_0>0$ and $p_6=p_0$ by separation. All successive determinants are nonnegative. If the first one is positive, then every $\det(x_0,x_j)$ for $1\le j\le6$ is positive by the dot and determinant addition identity. This contradicts $x_6=x_0$.

Consequently all noncentral disks in a locally blocked filling are exact tips. Without the center, successive contacts advance two indices, forcing a complete hexagon in one of two orientations. With the center, an empty semicircle permits a motion of the center, whereas angular gaps below $180^\circ$ force the center velocity to vanish. The two exterior contacts and the center contact then fix each tip. For a hollow hexagon the sum of the six edge rates supplies the missing radial equalities. Thus the single-disk test and collective rigidity agree **in this fixed cavity**. The proofs also establish equivalence with isolation and the absence of continuous motions.

In `Jammed.Plane.Alphabet`, `classification`, `local_classification`, `path_classification` and `isolation_classification` are equivalences with a unique `Gaps.Filling`. The resulting set of actual fillings has cardinality $174$ by `family_card` and the displayed polynomial by `family_inventory`.

## Independent geometric realization

For scaffold $K$ with site centers $c_i$, `Sites` requires separation, all twelve rim points at each site, squared distances above $32$ to each nonrim point, and squared site separation above $72$. The grafting lemmas establish box constraints, separation and rigidity of all independent fillings whenever the scaffold is boxed and pinned. Filtering by squared distance at most $8$ recovers the individual letters. Removing these closed disks recovers the entire initial scaffold even if it depends on the compulsory orientations.

For a vacant site in the square array, the hub can be inserted and no tip is already a point of the scaffold. The same support inequality used for the classification therefore forces squared distance at least $2T>32$ to every nonrim point. The two types of site centers have coordinates in integer or half-integer multiples of the tile side, yielding squared separation above $72$.

The unconditional theorem `checkerboard_inventory` applies to any $m>0$ and $k\ge0$. It constructs a finite set $D$ of pairwise inequivalent fully jammed packings of $s+k$ disks of physical radius $r_m$ in the unit square satisfying

$$
8|D|\ \ge\ 2^F [z^k]\left(1+40z^4+93z^5+38z^6+2z^7\right)^H .
$$

For the original array, `original_inventory` gives the same statement with $F=m^2$, $H=(m-1)^2$ and $s=23m^2+4m$. More generally, `array_inventory` allows every layout accepted by `Layout`.

## Entropy of the checkerboard family

The `Jammed.Population.Entropy` modules prove the exact exponential growth rate of the coefficients. For a finite alphabet of integer weights $w(a)$ containing $0$ and $q$ with all weights in $[0,q]$, put

$$
P_0(z)=\sum_a z^{w(a)},\qquad
U(\theta)=\log P_0(e^\theta),\qquad
d_\theta(a)=\exp(w(a)\theta-U(\theta)).
$$

Let $\mu(\theta)$ and $V(\theta)$ be the mean and variance of $w$ under $d_\theta$. The strict inequality $e^t>1+t$ for $t\ne0$ gives $U(\eta)>U(\theta)+(\eta-\theta)\mu(\theta)$ for $\eta\ne\theta$, by averaging the logarithmic probability ratio. The extreme weights ensure strictness. It follows that $\mu$ is strictly increasing. For $0<x<q$, the polynomial $\sum_a(w(a)-x)t^{w(a)}(1-t)^{q-w(a)}$ has opposite endpoint signs on $[0,1]$. Its interior zero gives $\mu(\theta)=x$ by putting $e^\theta=t/(1-t)$. The resulting function $h(x)=U(\theta)-x\theta$ is continuous and strictly concave in the open interval.

Assume every integer in $[B,qj-B]$ is the weight of a length-$j$ word, with fixed $B\ge0$. The letters of weights $0,4,7$ suffice with $q=7$ and $B=24$. Write $C(H,k)=[z^k]P_0(z)^H$. The tilted mass of each such word gives $C(H,k)\le e^{HU(\theta)-k\theta}$. For an explicit lower estimate at an interior tilt, reserve a suffix of length

$$
t=\left\lceil
\frac{|k-H\mu|+\sqrt{2HV+1}+B}{\min(\mu,q-\mu)}
\right\rceil.
$$

Whenever $t\le H$, at least half the probability mass of words of length $H-t$ has weight within $\sqrt{2HV+1}$ of $(H-t)\mu$. This follows by summing the centered square, of expectation $(H-t)V$. All these prefixes can be completed to weight $k$ by the definition of $t$. They remain distinct, and the logarithm of the mass of each prefix is at most $k\theta-HU(\theta)+t(|U(\theta)|+q|\theta|)$. Hence

$$
HU(\theta)-k\theta-t(|U(\theta)|+q|\theta|)-\log 2
\ \le\ \log C(H,k)\ \le\ HU(\theta)-k\theta.
$$

For $H\to\infty$ and $k/H\to\mu$, this proves eventual positivity and $\log C(H,k)/H\to h(\mu)$. At $k/H\to0$, restrict to representable pairs. Each word has at least $H-k$ zero-weight positions. Vary the zero-weight letters there and use the upper estimate at a fixed tilt tending to $-\infty$. This gives the logarithm of the number of weight-zero letters. Reversing weights handles $k/H\to q$.

For the actual cavity, `slotRate` takes endpoint values $0,\log 2$ and is continuous on $[0,7]$. The lower chord $x\log(2)/7$ and fixed-tilt upper bounds establish continuity at the endpoints. Write $P_0(z)=1+40z^4+93z^5+38z^6+2z^7$. At mean $x\in[0,7]$ the target density and per-disk growth rate are

$$
\varphi(x)=\frac{39+3x}{2}\frac{\pi}{4L^2},\qquad
\sigma(x)=\frac{\log 2+3h(x)}{39+3x}.
$$

The formulas follow from $F/n\to1/(39+3x)$ and $H/n\to3/(39+3x)$ along the all-population selection in `Board.limit`. For every $c<\sigma(x)$, `Alphabet.entropy_band` gives interior radii converging in density to $\varphi(x)$ with at least $e^{cn}$ inequivalent jammed configurations for every sufficiently large $n$.

The maximal rate is the unique $s$ satisfying $\log 2+3U(-s)=39s$, attained at $x=\mu(-s)$. Thus $\lambda=e^s$ solves $\lambda^{39}=2P_0(1/\lambda)^3$. Lean verifies the rational enclosure $1.35199237<\lambda<1.35199238$ and the physical lower bound $(1.35199237)^n$ at a single selected radius for every large $n$. This result concerns the explicit checkerboard family. Existence of the global limit $\lim_n\log B(n)/n$ remains a separate question.

## A lower bound within the dodecagonal scaffold

The following auxiliary argument is mathematical and lies outside the population modules. It concerns arrays built from the **open** 20-site tile, with fillings at any tile centers and internal seam vertices. It is specific to this scaffold.

Before any fillings, there are $16m^2+4m$ sites, $28m^2$ disk contacts and $8m$ wall contacts. Each tile has twelve rim edges and sixteen wing edges. The shared side vertices are nonadjacent. The separation checks for the tile show that there are no other contacts across seams. Each added tip touches exactly two rim disks. Different cavities have no contacts between added sites.

A full wheel with its surrounding dodecagon has $19$ sites and $36$ internal edges. In addition to the three Euclidean rigid motions, the full-tile infinitesimal field that vanishes on the wheel and moves the rim restricts to a fourth independent bar motion. Hence its $36$ rows have rank at most $34$. The two resulting independent row dependencies remain independent when extended by zero to the array. Indeed the rim edges alone have no dependency, since their two directions at each rim vertex are independent. Restriction of the dependency space to the edges incident to the added disks is therefore injective. These latter edge sets are disjoint for different wheels.

Write $N$ for the final population, $E$ for the total number of active rows including walls and $f$ for the number of full wheels. For jamming the active matrix must have rank $2N$. Moreover its left kernel contains a relation with nonzero coefficient at any specified wall row. Otherwise the standard basis vector of that row would be in the column space, giving a nonzero allowed velocity. The wall relation is independent of the $2f$ wheel relations. Thus $2N+2f+1\le E$.

For a filling of size $s$ with $e$ new edges, put $g=e-2s-2\mathbf{1}_{s=7}$. The preceding bound says $\sum g\ge4m^2+1$. For a centered filling with $k$ tips one has $e=3k+j$, where $j$ counts circular gaps of two. For $k=3,4,5,6$ the respective maxima of $j$ are $1,2,4,6$ by the gap sum. A hollow six has eighteen new edges.

| Filling | Empty | Center and three | Center and four | Center and five | Hollow six | Full wheel |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $s$ | 0 | 4 | 5 | 6 | 6 | 7 |
| Maximum $g$ | 0 | 2 | 4 | 7 | 6 | 8 |

For the $0,4,7$ alphabet, $g\le8s/7$. Consequently

$$
N\ \ge\ 16m^2+4m+\frac78(4m^2+1).
$$

This makes the checkerboard coefficient $39/2$ asymptotically sharp within that alphabet, even when fillings at seam vertices may help lock the scaffold. Including all types in the table gives $g\le7s/6$ and hence $N\ge16m^2+4m+6(4m^2+1)/7$. The latter leading coefficient is $136/7$, only $1/14$ below $39/2$. No conclusion follows for other scaffolds or for arbitrary square packings.

## A finer mesh from two integer parameters

In `Jammed.Plane.Refinement` write $\alpha=2-\sqrt3$, $w=m+\alpha p$, and $E=16mp+2p^2+2p$. Then the extended radius and its density are

$$
r_{m,p}=\frac1{2(Lw+1)},\qquad n\pi r_{m,p}^2=\frac{P}{t^2},
\qquad t=\frac{w+q}{\sqrt n}.
$$

Assume $(39/2)P<A<B<30P$ and retain $u=\sqrt{P/B}$, $v=\sqrt{P/A}$. Define

$$
g=\sqrt{1/30},\qquad
\varepsilon=\min\left\{g,\frac{u-g}{2},\frac{2-39v^2}{72}\right\}>0.
$$

For large $n$, $p\le\varepsilon\sqrt n$ and $t\in[u,v]$ imply $g\sqrt n+2\le m\le v\sqrt n\le\sqrt n$ and $p\le m$. Hence $n\le30(m-2)^2$ as before, and

$$
2(s+E+24)\le(39v^2+36\varepsilon)n+40\sqrt n+48\le2n.
$$

The deficit $n-s-E$ then meets both allocation inequalities. There are $F\ge n/60$ compulsory cells. The original fully occupied array of side index $m-1$ still witnesses a larger radius because $r_{m,p}\le r_m$.

For the mesh, start from $(e,D)=(0,1)$ and repeatedly replace $(e,D)$ by $(D,4D-e)$. Every pair satisfies $e^2+D^2=4eD+1$ and $0\le e\le D$. Choose $D\le\varepsilon\sqrt n<4D$. This Pell relation gives $e^2\equiv1\bmod D$ and

$$
0<D\alpha-e=\frac1{D(2+\sqrt3)-e}\le\frac1D.
$$

Every integer $k\ge D^2$ has an explicit representative $p=ek\bmod D$ and $m=(k-ep)/D\ge0$. It lies in the required half-open interval

$$
k\le D(m+\alpha p)<k+1.
$$

Take all integers in $[D(u\sqrt n-q),D(v\sqrt n-q)-1]$. For large $n$ the left endpoint is at least $D^2$ and at least $(v-u)D\sqrt n/4$ integers are available. Their half-open intervals give distinct radii. Every target $t$ in $[u,v]$ is within $3/(D\sqrt n)$ of a representative, allowing one step for the upper trim, one for integer rounding, and one for the final half-open interval.

The theorem `parameters` supplies distinct radii, interiority, valid allocations and the density net without any extended geometry hypothesis. The theorems `band` and `many_radii` use the interface `Geometry` for the existence of the extended packings with independent binary choices. In this interface the `Jam` predicate includes physical feasibility, isolation and strict local maximality. The arithmetic and orbit argument permits the following common constants for $cn$ radii, $\exp(cn)$ inequivalent configurations per radius, and density error at most $C/n$.

$$
c=\min\left\{\frac{(v-u)\varepsilon}{16},\frac{\log 2}{120}\right\},
\qquad C=\frac{24Pv}{u^4\varepsilon}.
$$

The `ExpandedGraft` modules take the unfilled scaffold in the rotated coordinates $(u,v)$. The map $(u,v)\mapsto (2(u+v),2(u-v))$ multiplies squared distances by eight. The rim index $j$ in square coordinates corresponds to $(13-j)\bmod12$ before this map. The weak clearance assumption in `SitesUV` suffices, since the radial support inequality forces every nonrim site outside squared radius $2T$ in the notation of the fixed-cavity proof. `Required.family` and `Required.inventory` transfer all $174$ letters to actual unit-square configurations. `geometry` then deduces `Geometry` from the unfilled scaffold hypotheses.

For the reflected infinite mask, the two wall coordinates of an odd site are $i+j=2a+1$ and $i-j=2b+1$. Each address is reduced modulo $2m$. A residue $u$ folds to $u$ for $u<m$ and $2m-1-u$ otherwise. The latter branch reverses the phase. Every omitted odd site folds to an interior opened cell, so moving two steps in either wall coordinate reaches the opposite color. The first row is entirely compulsory. These facts give the line and covering hypotheses used by the angular argument. The reflection, translation and restriction formulas in `Jammed.Plane.Expanded` hold for arbitrary choices at the compulsory sites.

## Files and verification boundary

| File in [lean/Jammed](lean/Jammed/) | Public entry points |
| --- | --- |
| [PopulationCount](lean/Jammed/PopulationCount.lean) | `allocate`, `allocate_square`, `allocate_band` |
| [PopulationGrid](lean/Jammed/PopulationGrid.lean) | `integer_window`, `grid` |
| [PopulationDensity](lean/Jammed/PopulationDensity.lean) | `radius_strictAnti`, `density_eq`, `profile_bound` |
| [Population](lean/Jammed/Population.lean) | `mesh_explicit`, `room`, `mesh_room` |
| [PopulationChecker](lean/Jammed/PopulationChecker.lean) | `Board.card_open_range`, `Board.card_opened`, `Board.card_full`, `Board.total_capacity` |
| [PopulationBoardBase](lean/Jammed/PopulationBoardBase.lean) | `Board.allocate_inner`, `Board.allocate_window`, `Board.trimmed_grid` |
| [PopulationBoard](lean/Jammed/PopulationBoard.lean) | `Board.mesh_explicit`, `Board.mesh_room`, `Board.limit` |
| [PopulationSymmetry](lean/Jammed/PopulationSymmetry.lean) | `equivalent_equivalence`, `extract`, `square_representatives`, `representatives` |
| [PopulationMultiplicity](lean/Jammed/PopulationMultiplicity.lean) | `exponential`, `exponential_representatives` |
| [PopulationSlots](lean/Jammed/PopulationSlots.lean) | `Slots.card_word`, `Slots.independent` |
| [PopulationGaps](lean/Jammed/PopulationGaps.lean) | `Gaps.coding`, `Gaps.card_pattern`, `Gaps.state_injective`, `Gaps.inventory_filling` |
| [Alphabet](lean/Jammed/Alphabet.lean) | `classification`, `path_classification`, `isolation_classification`, `family_card`, `family_inventory` |
| [AlphabetGraft](lean/Jammed/AlphabetGraft.lean) | `Sites.graft_card`, `Sites.graft_pin`, `graft_unique` |
| [AlphabetProduct](lean/Jammed/AlphabetProduct.lean) | `product_bound` |
| [AlphabetSockets](lean/Jammed/AlphabetSockets.lean) | `socket_gap`, `free_sites` |
| [AlphabetPhysical](lean/Jammed/AlphabetPhysical.lean) | `physical_family`, `physical_bound` |
| [AlphabetArray](lean/Jammed/AlphabetArray.lean) | `array_inventory`, `checkerboard_inventory`, `original_inventory` |
| [PopulationMoments](lean/Jammed/PopulationMoments.lean) | `moments`, `typical_mass` |
| [PopulationPadding](lean/Jammed/PopulationPadding.lean) | `can_fill_cavity`, `append_injection` |
| [PopulationCorrections](lean/Jammed/PopulationCorrections.lean) | `coefficient_estimate` |
| [PopulationEntropy](lean/Jammed/PopulationEntropy.lean) | `coefficient_limit` |
| [PopulationRate](lean/Jammed/PopulationRate.lean) | `Extremes.strict_concavity`, `Extremes.limit`, `cavity_limit` |
| [PopulationClosed](lean/Jammed/PopulationClosed.lean) | `slot_limit` |
| [PopulationContinuity](lean/Jammed/PopulationContinuity.lean) | `continuous_slot` |
| [PopulationDiskRate](lean/Jammed/PopulationDiskRate.lean) | `continuous_diskRate`, `positive_diskRate`, `log_count_limit` |
| [PopulationOptimal](lean/Jammed/PopulationOptimal.lean) | `root_exists`, `rate_upper`, `rate_attained` |
| [PopulationRoot](lean/Jammed/PopulationRoot.lean) | `root_equation`, `root_bracket` |
| [AlphabetEntropy](lean/Jammed/AlphabetEntropy.lean) | `entropy_band` |
| [AlphabetOptimal](lean/Jammed/AlphabetOptimal.lean) | `optimal_rate`, `explicit_multiplicity` |
| [RefinementBase](lean/Jammed/RefinementBase.lean) | `E`, `R'`, `Geometry`, `room` |
| [RefinementPell](lean/Jammed/RefinementPell.lean) | `Pell.next`, `scale`, `Pell.error`, `Pell.strip` |
| [RefinementGrid](lean/Jammed/RefinementGrid.lean) | `Pell.grid` |
| [RefinementNet](lean/Jammed/RefinementNet.lean) | `uniform_grid` |
| [RefinementAllocation](lean/Jammed/RefinementAllocation.lean) | `allocate_band` |
| [RefinementDensity](lean/Jammed/RefinementDensity.lean) | `fraction_eq`, `rich_event` |
| [Refinement](lean/Jammed/Refinement.lean) | `parameters`, `band`, `many_radii` |
| [ExpandedGraftBase](lean/Jammed/ExpandedGraftBase.lean) | `Required`, `PlayUV`, `SitesUV` |
| [ExpandedGraft](lean/Jammed/ExpandedGraft.lean) | `Required.family`, `Required.inventory`, `geometry` |
| [ExpandedMask](lean/Jammed/ExpandedMask.lean) | `stamp_swap`, `stamp_neg`, `stamp_pp`, `stamp_pm`, `stamp_cover`, `stamp_odd`, `stamp_inside` |

The `Population` modules prove arithmetic, density approximation, combinatorial enumeration, orbit estimates and coefficient asymptotics. The `Alphabet` modules prove the fixed-rim classification and the geometric product construction, including the unconditional entropy bound on the unextended arrays. The `Refinement` and `ExpandedGraft` modules isolate the construction of the unfilled extended scaffold as `Required`. The rank argument for lower bounds on scaffold populations is a separate mathematical argument.

The independent component check used Lean 4.24.0 and `-DwarningAsError=true`. It rebuilt the 108 project modules in the combined dependency closure of `AlphabetOptimal`, `Refinement`, `ExpandedGraft` and `ExpandedMask` from source in a fresh output directory with compiled external dependencies. [Kernel replay](check/Replay.lean) on that closure accepted 2,421 logical constants including 1,897 theorem declarations. The axiom union was exactly `propext`, `Classical.choice` and `Quot.sound`. The whole-paper check is separate.
