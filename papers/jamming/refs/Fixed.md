# Fixed containers, uniqueness and enumeration

This audit covers the radius problem, the antecedents of the rigidity arguments, the staggered array and the counting bounds. The article supplies its geometric proofs. The asymptotic enumeration theorems are external inputs. Source links and the corresponding [BibTeX records](fixed.bib) are provided separately so that editorial metadata can be checked against the mathematics.

## 1. Which questions of Hinow?

Peter Hinow, [A nonsmooth program for jamming hard spheres](https://doi.org/10.1007/s11590-012-0566-5), *Optimization Letters* 8 (2014), 13–33, was published online on 7 October 2012. The two questions agree in substance between [arXiv:1209.4053v1, §4, p. 7](https://arxiv.org/pdf/1209.4053#page=7) and the [author's Springer copy, §4, PDF p. 22](https://bpb-us-w2.wpmucdn.com/sites.uwm.edu/dist/4/121/files/2016/04/2012_OptimLett-1uq1bdz.pdf#page=22). The latter file has two preliminary pages.

* The first asks for bounds on the **number of values** taken at local maxima of a lower envelope of convex functions such as (2). In the equal-ball problem the functions are half the pair distances and the individual wall clearances. The article bounds the number of positive local maximum values of this specific function, including those allowing rattlers. It also distinguishes the number of strict local maximum values and the number of strict maximizers modulo symmetries. General lower envelopes are a wider problem.
* The second asks whether the limiting packing fractions contain an open interval. The preceding paragraph uses the expression *strictly jammed* and cites the repeated Cartesian array with fraction $\omega_d/2^d$. Section 2 fixes the cube. Lemma 1 associates full jamming with strict local maxima. Here each finite configuration is isolated at fixed radius with every center counted. We distinguish a choice at every sufficiently large population from convergence along an unbounded population subsequence. No resistance to deformations of the container follows from isolation in a fixed cube. For example, a Cartesian grid can shear with the container if period or box deformations are allowed in an appropriate model.

### Two points about §2

Write $M(r)=\{x:G(x)\ge r\}$. For $r>0$, the points with value $r$ at which $G$ is locally maximal form
$$
M(r)\setminus\overline{\bigcup_{t>r}M(t)}.
$$
This follows immediately from the neighborhood definition. A strict local maximum is exactly an isolated point of $M(r)$, equivalently an isolated point of this difference, which is relatively open in $M(r)$.

The formula for $C(r)$ displayed in [the preprint, p. 3](https://arxiv.org/pdf/1209.4053#page=3) and in [the Springer copy, PDF p. 5](https://bpb-us-w2.wpmucdn.com/sites.uwm.edu/dist/4/121/files/2016/04/2012_OptimLett-1uq1bdz.pdf#page=5) prints an intersection under the closure. This was checked visually in both PDFs. That intersection is empty since arbitrarily large $t$ are included. The union above gives the local interpretation used in the proof of Lemma 1. A separate definition in that section compares the zeroth Betti numbers on opposite sides of $r$. A component can disappear even when other components split. The estimates here concern the function in (2) and do not require a net decrease of the zeroth Betti number.

[Proposition 1](https://arxiv.org/pdf/1209.4053#page=5) is phrased in terms of finitely many local maxima. Read as a claim about *values*, this is correct. Read as a claim about *points* at weak maxima, it would be false, as a movable disk can have a continuum of positions. The distinction is already relevant to the examples with rattlers in Hinow's Figs. 3 and 4. The proof compares different heights using active convex functions. A precise form of the argument is as follows. If the active list at $x$ is included in that at $y$, then for each function $f$ active at $x$,
$$
\nabla f(x)\cdot(x-y)\ \ge\ f(x)-f(y)=G(x)-G(y).
$$
All such functions are differentiable at positive clearance. If $G(x)>G(y)$ the direction $x-y$ strictly increases every active function at $x$, excluding even weak local maximality there. Equal lists therefore determine the height of a weak local maximum. If the height is equal and $x$ is fully jammed, the same direction is a feasible velocity, hence zero. It is essential to keep wall names and wall contacts. Hinow already noticed the link between graph and height. The full-position conclusion follows by combining this convexity argument with the strut criterion.

## 2. Rigid subpackings

* R. Connelly, [Rigid circle and sphere packings. Part I. Finite packings](https://www.iri.upc.edu/people/ros/StructuralTopology/WholeIssues/st14-ocr.pdf#page=48), *Structural Topology* 14 (1988), 43–60. Theorems 5.1 and 5.2 compare finite and infinitesimal rigidity for frameworks and for strut frameworks. Section 6 relates them to the packing. Theorem 9.1 supplies a rigid subpacking of a locally maximally dense packing of equal balls in a container concave in the paper's terminology, subject to a **single-ball exception**. The same radius may be forced by walls alone although the ball can slide. For a cube and at least two balls the radius is strictly below $1/2$. Any one center can move slightly towards the center of the cube and strictly increase all its active wall clearances. Thus the exception cannot arise.
* R. Connelly, [Rigidity of packings](https://pi.math.cornell.edu/~connelly/pdf/10.1016_j.ejc.2008.01.009.pdf#page=2), *European Journal of Combinatorics* 29 (2008), 1862–1871. Theorem 2.1, Eq. (2) and the second observation on p. 1865 describe the straight motion and the rigid spine. Fig. 2 gives the seven-disk example. Equation (2) gives strict opening between touching disks with different velocities. At a flat wall, a tangential velocity leaves the wall distance constant. The more detailed 1988 proof and its exception matter here.

In the cube one can check the reduction without relying on a blanket strict-opening statement. Translate the centers into the box $[0,1-2r]^d$. If the pair distances in that box all strictly exceed $2r$, a small homothety toward its center creates room for a radius increase while preserving the strict pair inequalities. Thus a weak local maximum at $r<1/2$ is a weak maximum of spacing with this center box held fixed. Conversely a larger physical radius immediately gives larger spacing in this box.

In an open neighborhood preserving all original strict inequalities and excluding larger spacing, minimize the number of active **pairs** among configurations feasible at the given radius. There is at least one pair, by the preceding observation. At a minimizer every admissible velocity agrees at both ends of every touching pair, since a discrepancy opens that contact along a short straight step. The induced family of all contact endpoints is rigid. Indeed a velocity there extends by zero to the other labels. If some endpoint has nonzero velocity $v$, take an endpoint maximizing $v\cdot x_i$ among those with that velocity. Moving this disk alone with velocity $v$ respects the wall signs. Every neighbor shared its original velocity, so the extremal inequality gives all the required pair signs. This contradicts agreement of velocities at an incident pair. Finally, every contact at the minimizer existed at the original packing. Apply the reversed displacement from §1 to the rigid endpoints and their original coordinates. This proves equality there and gives a rigid subpacking **at the original positions**.

[Paper II, §3](../../polytopes/SeparationPolytopes.tex) already contains the stress-support comparison, the obstruction test using reversed walls, and a stronger component theorem by successive deletion. Its terminal rigidity proof uses the same extremal projection. The local minimization here avoids tracking the deletion sequence or proving a component structure theorem. The first-order criterion, reversal and rigid-core principle all have antecedents.

A bound obtained by summing counts of full packings with $k\le n$ counts weak radii, even if there are infinitely many weakly maximizing configurations.

## 3. The staggered family

Thierry Gensane, [Generation of optimal packings from optimal packings](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v16i1r24/pdf/#page=10), §4, p. 10, Fig. 7 and Remark 3 on pp. 11–12. The article header and running footer give *Electronic Journal of Combinatorics* 16 (2009), R24. The header explicitly says 20 February 2009. Some databases, including the [Crossref record](https://api.crossref.org/works/10.37236/113), return 2008. The [journal issue record](https://geodesic.mathdoc.fr/articles/10.37236/113/) agrees with the PDF year.

After exchanging the coordinate axes if necessary the article's alternating array is Gensane's $P_2(a,b)$ with $a=k$, $b'=m$, $b=2m+1$. It has $(k+1)(m+1)$ sites. His non-Cartesian conditions are $k>m$ and $2m+1\ge\sqrt3\,k$. On the range of interest the second inequality is strict, as $\sqrt3$ is irrational. To check the identification, the equation
$$
m+\delta=k\sqrt{1-\delta^2}
$$
has a unique solution in $(0,1/2)$ precisely under these conditions. The left side increases and the right side decreases there. The endpoint signs give both inequalities. With $D=1/(m+\delta)$ one obtains
$$
(1-mD)^2+k^{-2}=D^2,\qquad
D=\frac{mk-\sqrt{k^2-m^2+1}}{k(m^2-1)},\qquad
r=\frac{D}{2(1+D)}.
$$
The smaller quadratic root has $D<1/m$ and the non-Cartesian range forces $m\ge2$. These agree with Gensane's $d_n$ and $r_n$. His $P_1$ and the series treated by Conjecture 4 are different. The paper studies generation and candidate optimality. It gives the geometry of $P_2$, without a general proof of fixed-box collective rigidity for the range used here.

The repository's earlier [staggered-row proof](../../../Separation/JumpStaggerRigid.lean) and [isolated-component theorem](../../../Separation/JumpLocal.lean) already give an independent rigidity argument and many isolated spacings at some populations. Taking arbitrary admissible aspect-ratio limits after that rigidity argument is a consequence of this existing family. A limit along such populations does not in itself imply a construction for every large $n$. The [earlier cavity note](../../square/CentralRoom.md) already contains the 27-site cell, its stress and gluing test, the seven-site filling and a lower count for packings allowing many mobile sites. Those features should not be credited to the new multiplicity argument.

### Multiple lengths, insertion and the rotation of two sublattices

R. L. Graham and B. D. Lubachevsky, [Repeated patterns of dense packings of equal disks in a square](https://doi.org/10.37236/1240), [§3, p. 14](https://arxiv.org/pdf/math/0406394#page=14), already count insertion positions for repeated square patterns. In the $k^2-1$ family one shifted row and one shifted column are inserted. They describe $(k-2)^2$ index pairs before congruence and centre-box width $k-3+\sqrt{2+\sqrt3}$ in units of the diameter. Their $k^2-2$ pattern has two of each and width $k-5+2\sqrt{2+\sqrt3}$. Positions of the insertions in a given pattern change the arrangements while keeping the width fixed. The authors investigate density records along special populations. This precedent rules out treating row insertion, or the occurrence of a sum of two incommensurable lengths, as new by itself.

R. Connelly and W. Dickinson, [Periodic planar disc packings](https://doi.org/10.1098/rsta.2012.0039), [§2, pp. 6–8, Theorem 2.1 and (2.1)](https://pi.math.cornell.edu/~connelly/pdf/10.1098_rsta.2012.0039.pdf#page=6), split the twelfth roots of unity into the two triangular sublattices of even and odd powers. In their no-infinite-strip setting they rotate one sublattice relative to the other. Up to a rigid rotation and scaling of angular rates, differentiation of (2.1) gives opposite unit angular rates on the two classes. In the rotated coordinates of the expanded array, conjugating $\sqrt3$ to $-\sqrt3$ and interchanging the two coordinates gives this velocity directly on unit bars in the twelve directions. Its action on a period need not vanish. No assertion about all flexes of a strip tiling follows from their theorem.

Extending the dodecagonal array requires a fixed-wall argument for all strip widths, including zero, even in the presence of unfilled dodecagons. The counting step uses two independently varying integer parameters in the width, the same prescribed total population for all the widths, and the bounded-ratio rational approximants of $\sqrt3$. The arithmetic of the approximants is elementary. Neither of the two sources above supplies this combination.

## 4. Graph enumeration and the two normalizations

**Earlier exponential estimate in the repository.** [LocalJumpTest.md, §2](../../square/LocalJumpTest.md) encodes a connected plane graph with a marked boundary and a selection of independent active equations. A spanning tree and the noncrossing pairing of remaining edge ends give a word of linear length. A Bézout bound on regular roots contributes a further factor at most $2^{2n+1}$. The argument applies to fully jammed configurations as a direct consequence. The active rows have full column rank in the position variables by triviality of the velocity cone. If adding the positive spacing variable failed to raise that rank, there would be a velocity with zero active wall rates and strictly positive rates on every active pair, which is impossible. At least one pair is active when the center box has positive width. Thus the order of the crude planar exponential upper bound is already implicit in the earlier note. The named-wall uniqueness argument here avoids root multiplicity and permits sharper growth constants.

**Labelled abstract graphs.** O. Giménez and M. Noy, [Asymptotic enumeration and limit laws of planar graphs](https://doi.org/10.1090/S0894-0347-08-00624-3), [arXiv version, Theorem 1, (1.1) and §4](https://arxiv.org/pdf/math/0501269#page=2), give
$$
g_N\sim g N^{-7/2}\gamma^N N!,\qquad \gamma\simeq27.2268777685.
$$
The enumeration is on a prescribed label set, without an embedding, for simple graphs. The proof passes from 2-connected to connected graphs by the rooted block equation $F=x\exp(B'(F))$ and then to arbitrary graphs by exponentiation. The first nonanalytic power in (4.8) is $5/2$, giving the factor $N^{-7/2}$ by singularity analysis. With four separate wall labels and $N=n+4$, each unordered configuration in fixed coordinates has $n!$ different labellings. Injectivity on labelled configurations gives $B(n)\le g_{n+4}/n!$. Taking the square symmetry quotient only decreases this count. A universal further factor of eight would require a stabilizer analysis.

**Rooted embedded maps.** The sharper input is in Giménez and Noy, [Counting planar graphs and related families of graphs](https://doi.org/10.1017/CBO9781107325975.008), [§3, (3.1)–(3.3), and §5, p. 13 of the authors' copy](https://web.mat.upc.edu/marc.noy/uploads/2013/05/survey.pdf#page=13), immediately after Theorem 5.1. In their convention a root is a directed edge with the root face on the right. The ordinary count of rooted 3-connected maps with $N$ vertices satisfies
$$
M_N\sim c N^{-5/2}\tau^N,\qquad
\tau=\frac{272+112\sqrt7}{27}=21.04904247\ldots.
$$
This count already uses the rooting convention. There is no factorial to divide out. The underlying maps go back to R. C. Mullin and P. J. Schellenberg, [The enumeration of c-nets via quadrangulations](https://www.sciencedirect.com/science/article/pii/S0021980068800079), §§5–6. Their bijection uses the bipartite incidence graph of the vertices and faces of a map. A separating quadrangle corresponds to a separation at two attachment vertices. They count by vertices and faces, which determines the edge count by Euler's formula. We use the modern transcription in (3.2)–(3.3) for the generating function, since several formulas in the searchable scan of the 1968 article have corrupted symbols.

A direct check of the growth constant and the power is possible from those formulas. Set the edge variable to one, put $P(u)=2+2u+u^2$, and write
$$
x=\frac{u}{P(u)^2},\quad
R(u)=\frac{P(u)^2}{(1+u)(2+u)^3},\quad
M(x,1)=x^2\left(\frac1{1+x}-\frac12-R(u)\right).
$$
The first positive critical point of $x(u)$ is $u_0=(\sqrt7-1)/3$, because its derivative has numerator $2-2u-3u^2$. It is simple and $x(u_0)=(7\sqrt7-17)/32=1/\tau$. The solution $u(x)$ at zero has a square-root term there. Its nonnegative aperiodic coefficients rule out another dominant singularity. Explicitly, the power series obtained by iteration of $u=xP(u)^2$ converges for $0\le x\le x(u_0)$ by monotone bounded iteration. On the boundary away from the positive axis one has $|u|<u_0$ by the strict triangle inequality, and the implicit derivative is nonsingular. Finally
$$
\frac{R'(u)}{x'(u)}=-\frac{P(u)^4}{(1+u)^2(2+u)^4}.
$$
This quotient has nonzero derivative at $u_0$, since the logarithmic derivative of its negative there is $2/(2+u_0)$. Thus $M'(x,1)$, with the derivative taken in $x$, has a nonzero square-root term, giving exponent $3/2$ for $M$ and the stated $N^{-5/2}$ factor. The transfer theorem and map enumeration remain external results.

**Wall vertices.** The convention of adjoining four exterior vertices in cyclic order is familiar from rectangular duals. See Eppstein, Mumford, Speckmann and Verbeek, [Area-universal and constrained rectangular layouts, p. 540, Fig. 4](https://ics.uci.edu/~eppstein/pubs/EppMumSpe-SJC-12.pdf#page=4), on partitions into rectangles.

The exterior fan drawing has a close precedent in Z. Li, [arXiv:2612.22187, Lemma 8.1, pp. 41–42](https://arxiv.org/pdf/2612.22187#page=41), first posted on 14 December 2026. Li starts with a triangulated disk and four designated boundary paths, adds wall vertices and a wall cycle, and uses an exterior diagonal to obtain a sphere triangulation. The embedding uses radial segments to contact points and triangular fans outside the rectangle. That argument concerns ellipses with variable semiaxes in a rectangle of variable height. Our contact graphs need not triangulate the region inside the outer quadrilateral. The connectivity argument below uses the contact inequalities directly and keeps the wall cycle free of diagonals.

**Geometric restrictions.** The following points concern the application to the square.

1. The four wall labels can form the outer quadrilateral. The contact drawing uses segments inside the disks, continued towards wall vertices in disjoint exterior strips. A disk component must touch each wall, since it could otherwise translate. After two or fewer vertex deletions the surviving walls remain connected, either by the outer cycle or via the untouched disk components if two walls were deleted.
2. A component separated from all surviving walls would need, for every nonzero linear projection, a strict exit at each extreme, by positive spanning of the directions at each disk. With at most one wall deleted take a projection tangent to that wall. Both exits must lead to deleted disks. With two disks deleted take a projection perpendicular to their difference, excluding the two opposite strict exits. This verifies 3-connectivity without any generic-position assumption.
3. A triangular face subtends at most $90^\circ$ at an incident disk, using wall normals as the wall directions. Every angular gap there is strictly below $180^\circ$. Hence an original degree-three disk cannot meet two triangular faces. Inserting a vertex joined to three successive boundary vertices of a selected inner face of length $\ell$ produces two triangular faces and a remaining face of length $\ell$. Unaffected old degree-three vertices acquire no new triangular incidence, and affected old vertices increase degree. The inserted vertices can therefore be recognized and deleted simultaneously. Each is attached at three different old vertices, preserving 3-connectivity. The wall labels are recovered from the directed root and the outer face. A rooted map has no nonidentity orientation-preserving automorphism, since the root dart and the cyclic orders propagate across the connected map.

For clarity about the polynomial factor, write $N=n+4$ and $m=N-2$. There are at least $2n+1$ active rows and four further wall edges, hence at least $m$ inner faces by Euler's formula. Select $m$ of them and one consecutive triple per selected face by a fixed traversal starting at the root. The argument gives
$$
B(n)\binom{m}{j}\le M_{N+j},\qquad 0\le j\le m.
$$
Take $j$ to maximize $\binom{m}{j}\tau^{-j}$. The normalized weights form the binomial law with success probability $1/(1+\tau)$. Its variance is at most $m/4$, so an interval of radius $\sqrt m$ about the mean contains at least $3/4$ of its mass. Thus the largest weight is at least a constant times $(1+1/\tau)^m/\sqrt m$. The bound is
$$
B(n)=O\left(n^{-2}\left(\frac{\tau^2}{\tau+1}\right)^n\right).
$$
The concentration step matters. Summing all $m+1$ inequalities against $\tau^{-j}$ and bounding every right-hand side by the same multiple of $N^{-5/2}\tau^N$ loses an extra $\sqrt n$.

**Recursive version of the insertion argument.** The preceding estimate uses only one binary choice per face. A stronger variant starts from $s=2N-6$ slots in total, using $\ell-2$ specified boundary positions per inner face of length $\ell$. This identity follows from Euler's formula. Process slots in a fixed cyclic order from a prescribed starting position. An empty ternary tree leaves the slot alone. An internal node inserts a new vertex at a triple centred on that slot, as above. Its first two subtrees fill the two new triangles, each with a single slot. Its third subtree operates again at the same slot of the remaining polygon, in which the new vertex has replaced the old middle vertex. After completing that subtree, continue with the remaining slots of the polygon.

An original degree-three disk lies on at most one **graph** triangle. Indeed for each neighbour there must be another neighbour nonadjacent to it. Otherwise moving the disk away from the first neighbour respects the wall signs and opens or preserves every contact, as proved in [GeneralTriangles](../lean/Jammed/GeneralTriangles.lean). Remove a nonwall vertex of degree three on two or more graph triangles whenever one exists. Each removed vertex is an inserted vertex with no remaining later neighbour. Its three earlier neighbours remain. An old disk that still has a new neighbour has degree at least four, while one without a new neighbour has its original triangular incidences. Repetition therefore recovers precisely the original rooted map.

With that map known, the trees can be read inside each original face. The current slot is occupied exactly when a new vertex inside the current polygon is adjacent to all three designated boundary vertices. An insertion separates those three corners so no later vertex can also satisfy this test. If the slot is skipped, all later slots of a polygon of length at least four use different triples of positions. Subsequent replacements only introduce fresh vertices at those positions. Each triangular region created by such a replacement contains at most two of the former polygon vertices. For a triangle there are no later slots. The same test detects the end of the third subtree and the start of the next slot.

The elementary plane ternary forest count by Lagrange inversion now gives, with $C(z)=1+zC(z)^3$,
$$
B(n)[z^j]C(z)^s=B(n)\frac{s}{3j+s}\binom{3j+s}{j}\le M_{N+j}.
$$
Take $0<\rho<1/3$ with $\rho(1-\rho)^2=1/\tau$ and $j=\lfloor \rho s/(1-3\rho)\rfloor$. Then $j=\rho(3j+s)+O(1)$. Stirling's formula gives $\binom{3j+s}{j}\rho^j(1-\rho)^{2j+s}=\Theta(n^{-1/2})$. Thus the resulting estimate is $O(n^{-2}\rho^{-n})$, with $\rho^{-1}=18.87811086\ldots$. This proof uses the same rooted-map theorem and dispenses with the active-row count in the insertion step.

The use of the rigidity test to obtain connectivity without triangulation, the incidence restriction and the additional choices obtained by face insertion are deductions made here. The graph and map enumeration theorems do not assert that their graphs occur as contact graphs. As a comparison, [Noy and Ramos, Theorem 5.6](https://arxiv.org/pdf/1403.5211#page=22), count connected labelled planar graphs of minimum degree at least three with growth constant approximately $21.3102$. Minimum degree three alone is a weaker restriction than 3-connectivity.

**Enumeration by edges.** W. T. Tutte, [A census of planar maps](https://doi.org/10.4153/CJM-1963-029-x), [§8, Eq. (8.17), p. 266](https://sites.math.rutgers.edu/~zeilberg/akherim/tutte1962.pdf#page=18), counts rooted simple 3-connected plane maps by edge count $e$. The estimate used here is $O(4^e e^{-5/2})$. Section 9 discusses unrooted maps under an additional assumption, which plays no role here. The edge parameter and asymptotic are also explicit in [Fusy, Poulalhon and Schaeffer, §6.1, p. 20](https://arxiv.org/pdf/0810.2608#page=20). A root with a specified side of the outer face identifies the four walls in order.

The radius estimate uses this count only after passing to a minimal positive dependence of contact rows, discarding unused disks and contracting opposite chains. A support has at most $2u+1$ edges besides the wall cycle after contraction to $u$ disk vertices. Restoring the nonnegative integer chain lengths determines the width by the stress identity. This last step need not determine positions. The ensuing bound $O(n^{-5/2}(9+4\sqrt5)^n)$ concerns positive values with or without movable disks. Minimal positive dependences and contact stresses are standard methods. The contracted support and the weighted map count used here are deductions for the fixed square.

## 5. Search record and limits of the novelty assessment

The [OpenAlex citation query](https://api.openalex.org/works?filter=cites:W1982601723) for Hinow's [work record](https://openalex.org/W1982601723) returned three citing records on 26 December 2026. Both the journal DOI and the arXiv DOI resolved to this record. [Crossref](https://api.crossref.org/works/10.1007/s11590-012-0566-5) likewise reported three incoming citations. This is a database snapshot, not an exhaustive citation count.

* M. Barnett-Jones et al., [Transition state theory and the dynamics of hard disks](https://doi.org/10.1103/PhysRevE.88.052132), [§III and ref. 16](https://arxiv.org/pdf/1211.1915#page=2), refer to five-disk states in a square while studying dynamics near transitions.
* E. R. Weeks and K. Criddle, [Visualizing free-energy landscapes for four hard disks](https://doi.org/10.1103/PhysRevE.102.062153), [abstract and ref. 35](https://arxiv.org/pdf/2001.11635), study four disks in a circular region.
* P. Hinow and A. Radunskaya, [The mathematics of drug delivery](https://doi.org/10.1007/978-1-4939-1793-8_5), cover mathematical modelling of delivery mechanisms. Only the bibliographic record and abstract were available for this item. It supplies no mathematical premise here.

The broader search included the [Connelly citation chain](https://api.openalex.org/works?filter=cites:W1971523745), searches on radii of local maxima, collective jamming, rigid subpackings, square and torus contact graphs, the Danzer graph, staggered arrays and exponential counts. Nearby results have different quantifiers.

* M. Kahle, [Sparse locally-jammed disk packings](https://matthewkahle.org/sites/default/files/papers/sparse%20stable.pdf), pp. 1 and 6–7, constructs arbitrarily sparse square examples under the single-disk test. The discussion of Fig. 6 explicitly exhibits the obstacle to collective rigidity by counting inequalities. Question (2) there asks about the smallest radius under collective jamming. Sparse single-disk examples do not give sparse full packings.
* [The Isostatic Conjecture](https://arxiv.org/pdf/1702.08442), §§10–11, discusses generic radii in a tricusp and the rigidity of contacts on tori. The triangulation uniqueness discussed on p. 15 concerns circle packings up to circle-preserving transformations with radii allowed to vary. The active-list implication for arbitrary graphs in a fixed square uses a different mechanism.
* The recent preprint [Discs with free radii in a square](https://doi.org/10.83249/3k51-9x95) was screened by abstract only. Its objective is the sum of independently varying radii. It is not an input to this paper.

No item examined in this part of the search supplied the simultaneous fixed-population estimates for equal disks in the fixed square. This finding supports a scoped comparison, not a claim of comprehensive priority.
