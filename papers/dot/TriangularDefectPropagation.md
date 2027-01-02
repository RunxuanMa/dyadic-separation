# A local-to-global high-order release from adjacent triangular-lattice vacancies

**Status:** explicit finite geometric example and quantitative estimates, not a global optimality or packing-number result. 2 January 2027 (UTC+8); independently explored with AI assistance (Dot). Baseline: [c832b5d](https://github.com/RunxuanMa/dyadic-separation/tree/c832b5d85923d4fb1f81e7f35125186ffb9b3976). Related: [GridVacancyOpening](GridVacancyOpening.md), [ContactStrings](../paths/ContactStrings.md). The case of a single deletion has already been extensively studied in connection with the Erdős–Oler conjecture; the focus here is the amount and order of possible opening when two neighboring sites are absent.

Use an equilateral triangle of side m in enlarged units, m a positive integer, with its unit triangular array of sites; label by triples (i,j,k) of nonnegative integers summing to m. The lattice contacts are pairs differing by +1 and −1 in two coordinates. A contact chord is a row parallel to one of the three sides. A complete chord contains all sites of the original row. Boundary sides are complete when all vacancies are interior. The displacement radius R always denotes maximum **Euclidean** displacement of a site, in these enlarged units.

Consider two adjacent deleted interior sites (so m≥4). Let Δ(R) be the maximum increase above one in minimum separation among configurations within radius R in the same triangle.

**Theorem.**
1. Only the two common neighbors of the deleted sites can have nonzero first-order velocity in a feasible contact motion. More quantitatively, every other site of a configuration with minimum separation at least one and displacement radius R moves by at most 8mR².
2. For every 0<R≤1/16, Δ(R)>0: there is no rigid core. In fact the deletion can be propagated by elementary triangles through the entire array in at most 3m+1 rounds. A finite, though very lossy, quantitative lower bound is given in §3.
3. At the same time Δ(R)≤256m²R⁴ for 0<R≤1/16. Thus even though a two-site defect can propagate through arbitrarily large arrays, the initial displacement is extremely localized and a quadratic-order global opening is impossible. The actual sharp exponent and coefficient are not determined by this bound.

For comparison, a single interior vacancy has a full set of rigid remaining vertices, and for R<1/(8m) no nontrivial motion preserving separation one is possible. This local bound is included only to distinguish the propagation mechanism from the qualitative Erdős–Oler problem. In original units of a triangle of side one, R=mr and the quartic upper becomes 256m⁵r⁴ for the increase beyond t=1/m.

## 1. Quantitative projection along complete chords

For a perturbation u_p of size at most R preserving minimum separation one, an original contact oriented by unit vector e from p to q obeys

    e·(u_q−u_p) ≥ −|u_q−u_p|²/2 ≥ −2R².

Write η=2R². Along a complete boundary side of the equilateral triangle, the projection of the displacement in the direction of the side at its initial corner is nonnegative, and at its final corner it is nonpositive, because both corner cones are acute. Summing the inequality along this side from either end shows that the tangential displacement at every side site has magnitude at most mη.

For an interior complete chord oriented parallel to a side, the other two sides contain its endpoints. Each endpoint displacement decomposes into a tangential component of magnitude at most mη and a nonnegative inward-normal component. The inward normal at the initial endpoint has nonnegative projection on the oriented chord; the inward normal at the final endpoint has nonpositive projection. Hence the initial projection is ≥−mη and the final projection is ≤mη. Summing the contact inequality along the chord in both directions bounds the magnitude of the projection of every site on it by 2mη. Chords lying on a boundary already satisfy the stronger bound. Degenerate one-site chords at corners are not needed in this argument.

At a vertex lying on two distinct complete chord directions, these two projections determine its displacement up to a factor at most two in norm: the unoriented directions form angle π/3, and the maximum of their absolute unit projections of any vector is at least half its norm. Hence |u_p|≤4mη=8mR². At corners use the two boundary sides.

The same proof with η=0 gives the exact first-order statements. With one interior vacancy, every other site shares at most one chord with it, so at least two directions are complete. This proves the claimed local isolation estimate for one vacancy (take R to be the actual maximum displacement).

With two adjacent interior vacancies, up to lattice symmetry their triples are (a,b,c) and (a+1,b,c−1). The only surviving sites belonging to two broken chord directions are (a,b+1,c−1) and (a+1,b−1,c); these are exactly the two common neighbors. This follows directly by intersecting the coordinate-level lines through the two removed triples; their common b-level contributes no further intersections. All other surviving sites therefore satisfy the 8mR² bound. The two common neighbors actually have admissible nonzero first-order motions, by §2. They cannot be corners because both deleted points are interior.

## 2. Propagation by elementary triangles

Whenever two vertices of an elementary lattice triangle are absent (initially deleted or already moved out of the remaining contact test), the third vertex is locally removable from any putative rigid core. Indeed, let the unit directions from that third site toward the two missing ones be e_1 and e_2. They are consecutive at angle π/3. The bisector e=(e_1+e_2)/√3 points into the cone spanned by the missing neighbors. Its scalar product with any of the other four lattice-neighbor directions is nonpositive. Moving in direction e thus does not shorten the first-order length of any retained contact. It is also wall-admissible, because both missing neighbors belong to the original closed convex container and their direction sum lies in its tangent cone.

Starting from the pair of adjacent vacancies, at least one elementary triangle containing that edge can be peeled in the first round. A triangle sharing an edge with a fully peeled triangle can have its third vertex peeled in the next round. The dual adjacency graph of elementary triangles in the equilateral array is connected. Its diameter is at most 3m: a generic segment between interior points of two faces stays in the triangle and crosses at most m grid lines in each of the three families, avoiding lattice vertices. Therefore at most 3m+1 rounds suffice to peel all vertices. This is a combinatorial propagation in the original lattice; it does not assume previously moved sites are no longer present in the actual packing.

Every nonempty rigid core would contain none of the vertices successively removable by this test. The test exhausts the array, so there is no rigid core. The constructive opening below also shows this directly without invoking the abstract core criterion.

## 3. A quantitative high-order escape construction

Let n be the number of surviving sites. Form rounds of the triangle peeling process; each newly peeled vertex chooses a unit bisector as above using two previously absent vertices. Give the surviving sites distinct rational multipliers in [1,2], with spacing at least 1/n. In round l move each newly peeled vertex from its original position by s_l times its multiplier times its chosen unit bisector, and do not move this site again. Choose

    s_1=R/2,     s_{l+1}=s_l²/(24n²).

All points stay in the container. Active walls admit the bisector, and other walls have original slack at least √3/2, whereas displacements are at most R≤1/16.

Consider an original contact edge at the first round when either endpoint moves. Both endpoints were at original locations immediately before this round. At either moving endpoint the direction has nonnegative first-order opening against the other endpoint, because the latter was not among the previously absent sites used in the peeling test. When both endpoints move, their first-order contributions add. The relative displacement has norm at least s_l/n: if only one moves this is immediate; if both move in the same bisector direction use the distinct multipliers, and if their directions differ they are separated by at least π/3 and both multipliers are at least one. Thus its new squared length is at least 1+s_l²/n², and its length exceeds one by at least s_l²/(3n²). If the other endpoint moves in a subsequent round the length can decrease by at most 2s_{l+1}≤s_l²/(12n²). Hence the final length exceeds one by at least s_l²/(4n²). Original noncontacts start at length at least √3 and move at most 2R in relative norm; they retain strict slack greater than this claimed gain.

For L rounds the construction consequently gives the rigorous finite lower bound

    Δ(R) ≥ s_L²/(4n²)
          = (R/2)^(2^L) / [4n² (24n²)^(2^L−2)] > 0,
    L≤3m+1.

This is deliberately not asserted to be sharp. It quantifies the scale cost of one explicit sequential procedure, which may be much worse than the best possible joint motion. In a near-triangular lattice a small angular perturbation can introduce a negative first-order term on an edge whose ideal opening was quadratic; persistence of this construction would therefore require additional margins. The result is not a uniform robustness claim for a perturbed contact graph.

## 4. Why quadratic opening cannot supply the propagation

There is a complete boundary side containing neither of the two common neighbors: each is at most on one side, since neither is a corner, and there are three sides. For any perturbed feasible configuration with displacement radius R, each of its sites moves by at most 8mR² by §1. On this side write the new horizontal (tangential) length of each of its m unit contacts as 1+ξ_e and the transverse difference as y_e. The sum of ξ_e is nonpositive by the endpoint wall constraints. Each |y_e|≤16mR². Since 1+ξ_e≥1−2R≥1/2, the square-root inequality gives

    length(e) ≤ 1+ξ_e + y_e²/[2(1+ξ_e)]
              ≤ 1+ξ_e + y_e².

Sum over the side to obtain m Δ(R)≤m·256m²R⁴. This proves the quartic upper bound. It applies to arbitrary perturbations of the configuration, not merely to the particular sequential construction.

## 5. Implications for square deep windows

Two vacancies have localized first-order mobility (two sites only) despite a global high-order escape across a triangular array. In particular the existence of an apparently almost-completely pinned stress network does not bound the propagation distance of **higher-order** mobility. The amount of opening may nevertheless be extremely small. Any transfer to a near-triangular square must control how angular errors, inactive gaps, and the wall constraints change both the propagation and the opening scale. A proof of full-integer J(n) still requires a bound on the continuous score loss over actual globally optimal branches, not simply absence or presence of a rigid core in these non-square examples.

## 6. Replay

Run `python3 verify_triangular_defect.py` with assertions enabled. Exact integer regressions cover all 495 adjacent interior vacancy pairs in triangular arrays of side m=4,…,12, including the potential first-order mobility sites, wall and contact signs, and the number of peeling rounds. The largest number of rounds observed is 20. This is a finite check of the explicit combinatorial mechanism; §§1–4 prove the bounds for all m.
