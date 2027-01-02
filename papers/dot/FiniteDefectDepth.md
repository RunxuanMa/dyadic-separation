# Finite depth of a central triangular-lattice defect

**Scope.** A finite-container quantitative extension of [ExponentialTails](../paths/ExponentialTails.md) and [TwoVacancies](../paths/TwoVacancies.md), refining the quartic obstruction in [TriangularDefectPropagation](TriangularDefectPropagation.md). Baseline [c832b5d](https://github.com/RunxuanMa/dyadic-separation/tree/c832b5d85923d4fb1f81e7f35125186ffb9b3976), 3 January 2027. Independent Dot-assisted derivation. These are geometric opening bounds, not global score-optimality or jump-count theorems.

## 1. Finite central-hole depth bound

Use the unit triangular array in an equilateral triangle of side m, indexed by triples of nonnegative integers (i,j,k) with sum m. Fix an interior reference label o. Put h(p)=max_s |p_s-o_s| (the triangular lattice graph distance). Delete any labels contained in h≤a, where a is a positive integer, and put d=min_s o_s (the graph distance to the boundary). Assume a<d. No bound on vacancy count beyond this spatial containment is needed.

Let u be *any* perturbation of the remaining points inside the triangle, with minimum separation at least one and maximum displacement R≤1/(16m). Write U_j=max{|u_p|:h(p)>2^j a}, with an empty maximum zero. Then for every j with 2^j a<d,

    U_{j+1} ≤ 8m U_j².                                  (1)

In particular, if K is the largest nonnegative integer with 2^K a<d,

    U_K ≤ (8m R)^(2^K)/(8m).                            (2)

The maximum possible global spacing gain Δ(R) satisfies

    Δ(R) ≤ 4 (8m R)^(2^(K+1))/(8m)².                    (3)

The exponent 2^(K+1) lies in [d/a, 2d/a). At displacement at most 1/(16m) the gain is thus exponentially small in the depth-to-radius ratio d/a, after multiplying by m². This is a finite bound, not an asymptotic in an infinite lattice.

**Proof.** Set r=2^j a<d. Every site on each of the three boundary sides lies outside h≤r; all side labels survive. For every unit edge pq on a complete chord avoiding h≤r, with unit direction e from p to q, feasibility gives

    e·(u_q-u_p) ≥ -|u_q-u_p|²/2 ≥ -2 U_j².

By the boundary corner cones, the starting corner's tangential displacement on a side is nonnegative, and the final corner's is nonpositive. Telescoping along the side bounds the absolute tangential displacement at each side site by 2m U_j². The endpoints of any complete chord in that direction lie on the other sides (or on the side itself). The inward normal at the starting endpoint has nonnegative projection onto the chord direction, and the inward normal at the final endpoint has nonpositive projection. Thus the starting projection is ≥-2m U_j² and the final projection ≤2m U_j². Summing the contact inequality towards either endpoint gives absolute projection ≤4m U_j² at every site on that chord.

If h(p)>2r, at least two coordinates differ from o by more than r, since the three differences sum to zero. The chords on which those coordinates are constant avoid h≤r altogether. Their projections control |u_p| within a factor of two, since the directions have angle 60 or 120 degrees. This proves (1), including at corners by the side estimates. Induction yields (2).

All m+1 labels on any boundary side have displacement at most U_K. For its m consecutive edges write their new tangential coordinates as 1+ξ and their transverse differences as y. The sum of ξ is nonpositive by the corner cones. Each |y|≤2U_K, and 1+ξ≥1-2R≥1/2. Therefore the edge length is at most 1+ξ+y². If all distances are at least 1+Δ, sum along the side to obtain Δ≤4U_K². Apply (2). The bound on the exponent follows directly from the definition of K. ∎

This recovers the quartic scale in some small geometries (the sharper quartic bound of TriangularDefectPropagation also works for two adjacent vacancies near a wall). For a central hole of fixed lattice radius and depth of order m, (3) is much stronger: the order of possible opening tends to infinity at least linearly in m. The count of deleted labels by itself does not give this result.

## 2. Matching order of the exponent for a dyadic sequence

Start from a unit elementary triangle T_0, delete two of its vertices A,B, and form T_{j+1} by adjoining the three triangles reflected across the sides of T_j. This is an equilateral triangle with opposite orientation, same centroid and side m=2^(j+1). For the deletion A,B in T_j, j≥3, its graph depth from A to the boundary is at least (m-2)/3: in the barycentric coordinates of T_j, the deviation from m/3 has magnitude at most 2/3, since A was a vertex of the central unit triangle, and the orientations are equal or reversed. The two absent sites are within graph radius a=1 from A.

The construction of TwoVacancies Lemma 1 works at arbitrary small amplitude R≤1/(16m). Initially move the third vertex of T_0 by R/2 normally toward AB; its new contacts to the unchanged exterior have gain at least δ_0=R²/16 (the two perpendicular changes have squared gain R²/4; other surviving contacts have positive linear gain). For the successive wings retain the displacements already made and use the normal displacement profile of that lemma, with

    δ_{l+1}=δ_l²/(2^16 (2^l)²).

Specifically, on a new wing of side L=2^l, a site's inward displacement toward the shared base, with i=1,…,L row steps above the base and x its signed horizontal coordinate relative to the base midpoint, is δ_l(1/8-i/(16L)+x/(128L)). Its size is at most δ_l/4. The unit-contact estimates in TwoVacancies apply verbatim, including contacts to points outside the newly enlarged triangle, because the only changed parameter is the initial positive δ_0. Noncontacts retain margin since every site is moved just once, by at most R/2, with R≤1/16. Each such inward normal displacement stays in its own wing: orthogonal projection to the base belongs to the base segment, and the move is shorter than the height of its first row. Old triangle points stay in the old triangle, including the initial third vertex. Therefore the final packing lies inside exactly T_j, not just in an unbounded plane.

It follows that for each fixed j there is c_j>0 independent of R with

    Δ(R) ≥ δ_j = c_j R^(2^(j+1)) = c_j R^(2m).           (4)

Combining (3) and (4), if the opening exponent is defined by lim log Δ(R)/log R as R↓0 (it exists by semialgebraicity and positivity for fixed finite j), then

    (m-2)/3 ≤ exponent ≤ 2m.

The constants may depend on m; this does not assert a uniform lower coefficient. The result resolves the *order of growth of the exponent*, not its exact value, for this specific central two-vacancy family. It is a finite counterpart of the exponential-tail phenomenon in ExponentialTails, with an explicit perturbation-amplitude dependence.

## 3. A perturbation floor for a locally anchored near-triangular patch

A version does not need the equilateral wall constraints, but replaces them by prescribed boundary accuracy. Let the reference labels and deleted region be as in §1; actual sites are p+u_p. Suppose all boundary sites satisfy |u_p|≤ε and the minimum distance is at least 1-δ, with 0≤δ≤1. For every reference unit edge outside the radius r, the projected difference is at least -δ-2U_j², by squaring the distance constraint. The chord endpoints now have projected displacements between -ε and ε. Hence each chord projection is bounded by ε+mδ+2mU_j². Two chords give

    U_{j+1} ≤ A + 4m U_j²,     A=2ε+2mδ.               (5)

Here we require r<d so that the endpoints and all labels of the chord exist, and use the original lattice labels rather than varying a graph with the perturbed geometry. If A≤1/(32m), then

    (U_{j+1}-2A)_+ ≤ 8m (U_j-2A)_+² .                  (6)

Indeed set x=(U_j-2A)_+. Use (2A+x)²≤8A²+2x², and 32mA²≤A. Thus, as long as the doubling radius remains interior,

    U_j ≤ 2A + [8m (R-2A)_+]^(2^j)/(8m).

This separates the nonlinear propagation of a defect from a boundary/prestrain error floor. It applies also with R an upper bound for the initial tail outside h≤a rather than for the defective interior. If the boundary-reference discrepancy or the accumulated chord-length deficit is too large, the estimate need not be informative.

## 4. Implications and limitations for the square deep windows

[AllClean](https://github.com/RunxuanMa/dyadic-separation/blob/ea49598a0afcb5cc828a1ed0e3ee7b1af04345f1/papers/bulk-jumps/proofs/AllClean.md) and [OpeningRates](https://github.com/RunxuanMa/dyadic-separation/blob/ea49598a0afcb5cc828a1ed0e3ee7b1af04345f1/papers/bulk-jumps/proofs/OpeningRates.md) obtain O(1/m) physical matching errors outside every fixed positive distance from the macroscopic hole on a small score-loss layer of the *actual* square optimizers. Their constants need not be small, the hole radius there is of order m, the square does not have equilateral corner cones, and the diagonal chords may terminate at inner cuts or wrap on a reflected torus. Consequently (3) cannot simply be imported to bound Z or LogOpenings. Even in a truly equilateral anchored subpatch, (6) has an additive floor potentially of order 1/m rather than the tiny scale of the pressure windows. This diagnoses two separate obstructions: boundary errors and hole radius relative to available depth. For microscopic defects well inside a matched, sufficiently accurately anchored region, the bound offers a way of quantifying finite nonlinear propagation beyond the prior quartic estimate.

The area-angle bound of AnnularAreaAngleBudget and the weighted defect bounds of WeightedSurface control the *instantaneous* excess area of a saturated exterior patch. LogOpenings already gives a scalar example where one-way increasing gaps meet the required logarithmic loss bound despite a static weighted gap budget. Thus controlling net area or preventing gap recycling alone is insufficient. The next step is a signed, weighted area variation estimate along actual optimizing branches that either bounds hole-interface flux on the loss parameter or gives a new upper bound on the positive openings beyond that existing scalar example. No new J(n) or A(X) bound is established here.

## 5. Replay

Run verify_finite_defect_depth.py (standard Python, assertions enabled). The script checks the exact chord exclusion geometry, the dyadic triangle depths and boundary feasibility of the rescaled expanding-wing construction on finite dyadic examples: 2,387,622 chord exclusions, 2,794 wing sites, and dyadic depths through m=2048. It supplements, not replaces, the all-m proofs above.
