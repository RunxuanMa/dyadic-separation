# Independent vacancies in a fixed cube

The Lean entry point is [Jammed.Vacancy](../lean/Jammed/Vacancy.lean). Write $\omega_d$ for the volume of the unit ball. Every point of each density interval below, including either endpoint, occurs as a limit along all sufficiently large integer populations. The [shifted-grid construction](../Layers.md) gives other intervals along subsequences.

## Finite theorem

Let $d\ge3$ and $m\ge1$ be integers. Set

$$
 P_m=\{p\in\{0,\ldots,m\}^d:\textstyle\sum_i p_i\equiv0\pmod2\}.
$$

Remove any subset $D\subseteq P_m$ at distance at least two from every face, subject only to the condition that no two removed sites are at distance $\sqrt2$. The remaining centres give a fully jammed packing at diameter $\sqrt2$ in the fixed centre box $[0,m]^d$. Thus the physical unit cube has radius

$$
 r_m=\frac{\sqrt2}{2(m+\sqrt2)} .
$$

Indeed, a nonzero integral difference of squared norm one would reverse the parity. The pairs of squared norm two have differences $\pm e_i\pm e_j$ for $i\ne j$.

## Equilibrium and the bar equations

Give each contact of the full array weight one. At $p$, the sum of $q-p$ over its neighbours is zero in each interior coordinate by sign reversal. Each boundary component points strictly inward, since for each of the other $d-1$ axes at least one sign stays in the box. For the sum of contact rates, the coefficient of $v(p)$ is the sum of $p-q$. Its boundary components point outward. Adding the inward wall rates with strictly positive coefficients gives balance.

Every removed site $x$ has its entire neighbour shell intact by independence. Increase the weight of every edge in that shell by $1/(2(d-2))$, once for each shell containing it. To check equilibrium, translate $x$ to the origin and permute and reflect coordinates so that the neighbour in question is $y=e_1+e_2$. Its shell neighbours are $e_i\pm e_k$ for $i=1,2$ and $3\le k\le d$. Summing their differences from $y$ gives $-2(d-2)y$. The extra weight replaces precisely the lost contribution $-y$. This argument adds linearly over all removed sites, including overlapping shells. For an admissible velocity the positively weighted sum of all contact and inward wall rates is zero. Each individual rate is nonnegative, so each is zero. The resulting equalities are the bar equations.

There is an equivalent local calculation using only triples of axes. Extend the velocity arbitrarily to deleted sites. For a fixed triple, sum the edge rates of the full array in the three coordinate pairs of that triple. The sum is nonpositive by the signed wall computation above. The contribution at each deleted site comes from twelve neighbours. On this shell the sum of its internal edge rates is twice the sum of rates of the twelve lost edges, as the previous computation with $d=3$ shows. All internal edges survive, so the lost sum is nonnegative. The full sum must be zero and all surviving rates on those axes vanish. Every pair belongs to some triple.

## Elimination by a linear ordering

Write $v_i(p)$ for velocity components. Every component normal to a wall at $p$ is zero. First pin every site on the last axis. The origin is fixed. If $P=ze_d$ with $z\ge2$ even, put $P'=(z-2)e_d$ and assume $P'$ pinned. Put $Q_i=e_i+(z-1)e_d$ for $i=1,2$. These are boundary sites. Writing $A=v_d(P)$, the bars $Q_iP'$ and $Q_iP$ give

$$
 v_i(Q_i)+v_d(Q_i)=0,\qquad v_i(Q_i)-v_d(Q_i)=-A.
$$

The bar $Q_1Q_2$ gives $v_1(Q_1)+v_2(Q_2)=0$, using the wall equations $v_2(Q_1)=v_1(Q_2)=0$. Thus $A=0$. This proves the assertion by induction.

If a site still moves, choose one minimizing

$$
 \lambda(p)=\sum_{i=1}^d(d+1-i)p_i.
$$

Every surviving neighbour $p-e_i-e_j$ has smaller value and is fixed. The same holds for $p-e_i+e_j$ when $i<j$. Thus a surviving minus-minus neighbour gives $v_i(p)+v_j(p)=0$, and the other gives $v_i(p)-v_j(p)=0$.

If $p$ lies on a boundary, none of its neighbours can have been removed. Since it is off the last axis, some $i<d$ has $p_i>0$. Use the pair $i,d$. Both neighbours above are present if $0<p_d<m$, and otherwise a single neighbour and $v_d(p)=0$ suffice. This fixes both components. For any other $j$ with $p_j>0$ use $p-e_i-e_j$. All remaining components vanish at a wall.

If $p$ is interior, among the sites $p-e_1\pm e_j$ with $j>1$ at most one index $j$ can be affected by a deletion. Any two sites from different indices are adjacent. As $d\ge3$, one complete pair survives, giving $v_1(p)=0$. For any $j>1$, the minus-minus neighbour gives $v_j(p)=0$ if it survives. Otherwise choose any $k\ne1,j$. Both $p-e_1-e_k$ and $p-e_j-e_k$ are neighbours of the removed site and hence survive. They force first $v_k(p)=0$ and then $v_j(p)=0$. This contradicts the choice of $p$ in either case. The proof uses no external polyhedral rigidity theorem.

The zero velocity criterion is equivalent to fixed-radius isolation for these finite packings. The general argument and the precise strict local maximum convention are in [the rigidity notes](../General.md).

## The exact independent vacancy count

Let $A_d$ denote the largest size of a binary code of even words of length $d$ with minimum Hamming distance at least four. This equals the usual binary code size $A_2(d-1,3)$ by deleting one coordinate and, conversely, appending the even parity bit. In particular $A_d\ge1$.

For $m=2u+3$, the protected interior $[2,m-2]^d$ splits into $u^d$ blocks of $2^d$ integer sites, indexed by vectors $x\in\{0,\ldots,u-1\}^d$. The block indexed by $x$ consists of $2(x+\mathbf1)+p$ with $p\in\{0,1\}^d$. Its eligible sites have even $p$. The deletion pattern in each block has minimum Hamming distance at least four, since a difference in exactly two bits would be a contact. Thus $|D|\le A_d u^d$. Equality is attained by using the same largest code in every block. Indeed every contact changes exactly two entries in its parity word, even across different blocks.

Two useful elementary estimates are

$$
 \frac{2^{d-1}}{2^{\lceil\log_2d\rceil}}\le A_d\le \frac{2^{d-1}}d .
$$

For the lower bound give each coordinate a distinct binary label of length $\lceil\log_2 d\rceil$. Partition the $2^{d-1}$ even words by the bitwise sum modulo two of the labels at their ones. A largest class has the stated size and two-bit changes cannot preserve this sum. For the upper bound each selected word has $d$ distinct odd neighbours at Hamming distance one, all disjoint across selected words. The bounds coincide in power-of-two dimensions. In particular $A_8=16$. These are standard code arguments.

## The second coset in dimension eight

In dimension eight add any subset of the points

$$
 z+\tfrac12\mathbf1,\qquad z\in P_b,\qquad 0\le b<m.
$$

Together with the full integer coset these come from the usual two-coset description of $E_8$. Any independent deletions of integer sites as above may be made **simultaneously**. Two added sites are separated by integer parity. For mixed pairs every coordinate differs by at least $1/2$, so the squared distance is at least $8/4=2$. The tight mixed pairs are exactly the contacts between the centre of a unit cube and its retained even corners.

Fix an added centre $c=z+\tfrac12\mathbf1$. All retained integer sites have zero velocity. For distinct axes $i,j$, put

$$
 x=z,\qquad y=z+\mathbf1-e_i-e_j .
$$

These two even corners have $(c-x)+(c-y)=e_i+e_j$. Choose three distinct auxiliary axes $k,l,p$ outside $\{i,j\}$. Consider these three pairs

$$
 (x,y),\qquad (x+e_k+e_l,\,y-e_k-e_l),\qquad
 (x+e_k+e_p,\,y-e_k-e_p).
$$

All are even corners and all have the same contact-vector sum. The first members form a contact triangle, as do the second members. At most one member of each triangle is deleted. Thus a whole pair survives. Adding its two contact inequalities gives $v_i(c)+v_j(c)\ge0$. Reflecting all corners through $c$ gives a second collection of three pairs. The same independence argument applies to these triangles and gives the opposite inequality. Therefore $v_i(c)+v_j(c)=0$ for every pair of axes, forcing $v(c)=0$. This works separately for every added site.

## Densities and populations

Use $m=2u+3$ and $b=2u+1$ in the two-coset case. Write $F$ for the total population before optional deletions and $H$ for the number of sites eligible for deletion. The following exact formulas follow by parity, since each coordinate interval has even cardinality. Write $A$ and $B$ for the leading coefficients of $F$ and $H$ as polynomials in $u$.

| Family | $F$ | $H$ | $A$ | $B$ |
|---|---|---|---|---|
| Integer coset | $2^{d-1}(u+2)^d$ | $A_du^d$ | $2^{d-1}$ | $A_d$ |
| Two cosets in dimension eight | $128((u+2)^8+(u+1)^8)$ | $16u^8+128(u+1)^8$ | $256$ | $144$ |

In the second row all half-integral sites are optional. In both rows any subset of the optional sites may be deleted. The proofs for the first row also apply with the size of any nonempty even code of distance at least four in place of $A_d$.

At fixed $u$ and $n=F-k$ with $0\le k\le H$, there are at least $\binom Hk/(2^d d!)$ inequivalent packings. Distinct deletion sets give distinct unordered centre sets, and the group generated by coordinate permutations and reflections has order $2^d d!$. This bound requires no group invariance of the allowed deletions. Since

$$
 \binom Hk\ge 2^{\min(k,H-k)},
$$

it suffices to keep both margins positive multiples of $n$. To see this inequality choose one site from each of $\min(k,H-k)$ disjoint pairs and prescribe any remaining deletions among the unpaired sites.

Set

$$
 P=\frac{\omega_d}{(2\sqrt2)^d},\qquad
 \sigma=\frac{3+\sqrt2}{2},\qquad N=n^{1/d},\qquad x=\frac{u+\sigma}{N}.
$$

Then $n\omega_d r_m^d=P/x^d$. Define the band endpoints

$$
 \rho_-=P(A-B),\qquad \rho_+=PA.
$$

The integer family gives

$$
 [\rho_-,\rho_+]=
 \frac{\omega_d}{(\sqrt2)^d}
 \left[\frac12-\frac{A_d}{2^d},\frac12\right].
$$

For $d=3$ the code bounds give $A_3=1$, hence the closed interval $[\pi/(4\sqrt2),\pi/(3\sqrt2)]$ after substituting $\omega_3=4\pi/3$. The two-coset family gives $[7\omega_8/256,\omega_8/16]$. In particular the quantitative approximation works across the middle value $\omega_8/32$, where one integer coset alone reaches its limiting density.

For a nondegenerate closed interval $[a,b']\subset(\rho_-,\rho_+)$ set

$$
 \alpha=(P/b')^{1/d},\qquad \beta=(P/a)^{1/d},\qquad
 \eta=\tfrac12\min\{A\alpha^d-1,1-(A-B)\beta^d\}>0 .
$$

Use every $u$ for which $\alpha\le x\le\beta$. For large $n$ there are at least $(\beta-\alpha)N/2$ such nonnegative integers, hence that many distinct radii. The admissible $x$ cover $[\alpha,\beta]$ to accuracy $1/N$ by rounding inward. The density error is at most $E/N$, where

$$
 E=\frac{P d\beta^{d-1}}{\alpha^{2d}} .
$$

Indeed $|x^d-y^d|\le d\beta^{d-1}|x-y|$ and $x^dy^d\ge\alpha^{2d}$ on this interval.

Both rows satisfy

$$
 F\ge Au^d,\qquad F-H\le A(u+\sigma)^d-Bu^d .
$$

Also $0\le x^d-(u/N)^d\le \sigma d\beta^{d-1}/N$. Once $A\sigma d\beta^{d-1}/N\le\eta$, it follows that

$$
 Au^d\ge(1+\eta)n,\qquad F-H\le (1-\eta)n .
$$

Thus $k=F-n$ and $H-k$ are both at least $\eta n$. For $u\ge1$ the undeleted array at $u-1$ has capacity at least $Au^d$ and a strictly larger physical radius. Its restriction to $n$ sites certifies interiority. The symmetry factor is absorbed for all sufficiently large $n$, and a common positive constant in the radius and exponential counts is

$$
 c=\min\{(\beta-\alpha)/2,\ \eta\log(2)/2\}.
$$

The same finite set of at least $c n^{1/d}$ radii therefore realizes the $E n^{-1/d}$ approximation and at least $\exp(cn)$ inequivalent strict maxima at each radius.

Every point of the **closed** band is a limit along all sufficiently large integer populations. For interior points use the fixed-interval approximation. For either endpoint use a succession of shrinking interior intervals with increasing population thresholds. Equivalently, the set of targets approximable to every positive accuracy at all sufficiently large populations is closed by the triangle inequality. Selecting radii within $1/n$ of the infimum of the error gives a convergent sequence. The exponential rate above is uniform on compact interior bands. It need not stay positive at a limiting endpoint.

## Sharpness within these families

For every integer side $m\ge1$ the parity counts satisfy

$$
 m^d\le 2|P_m|\le (m+2)^d .
$$

For odd $m$ the middle quantity is $(m+1)^d$. For even $m$ compare with the odd sides $m-1,m+1$. Enlarging the box to the odd side $2u+3$ with $u=\max(0,\lfloor(m-2)/2\rfloor)$ preserves independence and the two-unit wall margin, and $2u\le m$. Hence $2^d|D|\le A_dm^d$ for every independent deletion pattern.

Let $n$ be the retained population. In the integer family take $L=1$, and in the two-coset family take $L=2$. Since $|P_m|-|D|\le n\le L|P_m|$,

$$
 P(2^{d-1}-A_d)\left(\frac{m}{m+\sqrt2}\right)^d
 \le n\omega_d r_m^d \le
 PL 2^{d-1}\left(\frac{m+2}{m+\sqrt2}\right)^d .
$$

Together with the constructions, these bounds identify the limiting intervals of the specified families as $m\to\infty$. The lower bound concerns independent deletions of protected integer sites. It gives no universal lower bound for arbitrary jammed packings. The upper estimate uses only the number of available sites.

## Scope relative to previous results

* [Gensane, Dense Packings of Equal Spheres in a Cube, p. 9](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v11i1r33/pdf/#page=9), *Electron. J. Combin.* 11 (2004), R33, discusses removing sites from a 32-site regular cube configuration. The statements on best separations for populations 29 through 32 are computational conjectures. The two-unit margin used here permits no deletion at side three.
* The [literature audit on vacancies and reinforcement](../refs/Periodic.md) covers the earlier lattice-deletion and jamming results. The present theorem imposes an independent deletion condition in a finite fixed box. It makes no claim that this condition is necessary.
* [Dutour Sikirić, Madore, Moustrou and Vallentin, *J. London Math. Soc.* 104 (2021), 1135–1171](https://doi.org/10.1112/jlms.12456), Theorems 6.1 and 6.3, p. 1155, use the same reduction modulo two from $D_d$ to the half-cube for $d\ge4$ and the two-coset description of $E_8$. See the [proofs in the preprint](https://arxiv.org/pdf/1907.09751#page=22). Their conclusions concern chromatic numbers. The block count here is an elementary application of that parity structure. Rigidity with simultaneous deletions and additions requires the separate contact argument.
* [Cohn, Jiao, Kumar and Torquato, *Geometry & Topology* 15 (2011), 2235–2273](https://msp.org/gt/2011/15-4/gt-v15-n4-p11-p.pdf#page=10), Proposition 3.3 and Corollary 3.4, prove infinitesimal jamming of spherical root configurations including $D_d$ for $d\ge4$ and $E_8$. They explicitly distinguish the unjammed spherical $D_3$ configuration. Our use of the three-dimensional shell is a rate-sum identity and does not assume its rigidity. The fixed-wall array has a different set of constraints.

## Lean scope

The modules are under `../lean/Jammed/` in namespace `Jammed.Vacancy`. The geometry uses explicit sums of squared differences and Euclidean contact rates. The scalar $\omega_d$ is an arbitrary positive real, specialized mathematically to the volume of a unit ball.

| Modules | Formal content |
|---|---|
| `VacancyBasic`, `VacancyAxis`, `VacancyOrder` | Integer array, independent deletion conditions, axis bracing and the elimination order |
| `VacancyShell`, `VacancySum`, `VacancyWall`, `VacancyBalance` | The triple-of-axes argument for equilibrium, vanishing contact and wall rates and `Rows.fixed` |
| `VacancyGeometry`, `VacancyUnit` | `feasible`, `rigid`, `isolated`, physical normalization, relabelling and strict maxima |
| `VacancyCount`, `VacancyCode`, `VacancyLargeCode` | Parity counts, independently deletable code sites and the largest-fibre estimate |
| `VacancyOptimum` | `Independent.card_bound` and `optimum_attained` give the exact maximum on odd sides. `optimum_bound`, `optimum_power` and `optimum_eight` give code estimates |
| `VacancySymmetry`, `VacancyMultiplicity` | Explicit signed permutation action, injective recovery of the deleted sites, `slots_count` and the uniform exponential estimate |
| `VacancyProfile`, `VacancyMargins`, `VacancyMesh` | Density formula, inversion, integer mesh, uniform margins, abstract `Supply.mesh_explicit` and code instances |
| `VacancyLimit`, `VacancyBand`, `VacancySharp` | Closed intervals along all populations, `minimum_interval`, `minimum_quantitative`, and the family-specific necessary bounds `limit_lower` and `limit_upper` |
| `VacancyCorners`, `VacancyEightGeometry` | `Eight.surviving`, `Eight.feasible` and `Eight.rigid` with independent integer vacancies and arbitrary half-integral occupancy |
| `VacancyEightCount`, `VacancyEight` | `Eight.standard_supply`, `Eight.interval`, `Eight.quantitative` and `Eight.limit_bounds` |
| [`Vacancy`](../lean/Jammed/Vacancy.lean) | `count_growth` and `radii_growth` combine the lower bounds with [the general upper bound](../General.md) |

The last module counts positive radii paired with unordered sets of centres modulo the explicitly defined permutations and reflections. For each fixed $d\ge3$ it proves exponential upper and lower bounds in $n$. At exactly $n$ balls it proves a lower bound of order $n^{1/d}$ on the number of distinct interior strict maximum radii and an upper bound of $C_d^n$ on the number of all positive weak maximum radii.

The independent code size is defined directly on the even binary cube. The conventional notation $A_2(d-1,3)$, the classification of cube isometries, the Euclidean ball volume and external optimality theorems for infinite-space packings are outside these modules. The formal equilibrium argument uses the displayed triple calculation. The direct $d$-dimensional weight formula above is an equivalent hand proof.
