# Local area–angle budgets on patches with holes

**Status.** An exact extension of the local Delaunay estimates already proved in [SquareTorus §1, Lemma 2](../paths/SquareTorus.md), with a new boundary-sensitive formulation for patches surrounding holes. The results below are conditional on the hypotheses of that lemma, not on any claim about the optimality of a packing. Baseline: [c832b5d](https://github.com/RunxuanMa/dyadic-separation/tree/c832b5d85923d4fb1f81e7f35125186ffb9b3976). Independent exploration with AI assistance (Dot), 2 January 2027.

## 1. Relation to the Erdős–Oler proof manuscript

Wang, Yue and Zeng, [arXiv:2612.21789v1](https://arxiv.org/abs/2612.21789v1), §§2–5, combine geometric area surplus, angle inequalities paired across Delaunay edges, and signed areas in the equilateral reconstruction of triangulations. Version 2 was [withdrawn](https://arxiv.org/abs/2612.21789v2) with a note citing an earlier computer-assisted proof. We use the v1 manuscript as a methodological reference, not as an independent black-box proof.

The repository already has strong versions of the first two techniques in [Paper IV](../surface/paperIV.pdf), [SquareTorus](../paths/SquareTorus.md), [OneFlip](../paths/OneFlip.md) and [VacancyDegrees](../square/VacancyDegrees.md). In particular, total transport length of degree defects on a torus is already estimated in SquareTorus §2. What follows is the corresponding local, boundary-aware statement for an exterior patch, and a finite budget associating area loss of a hole with actual edge opening. No assumption of global equilateral development or trivial holonomy around the hole is necessary.

## 2. Two discrete budgets

Let a finite straight-line triangulation fill a connected planar polygonal region with possibly several holes. Normalize minimum site distance to one. Assume that its edges have lengths at least one, each triangle has circumradius at most one, and the sum of the two opposite angles along every interior edge is at most π. These conditions hold on appropriate subcomplexes of a saturated unit-separated Delaunay triangulation. They **must** be checked for a patch extracted from an unsaturated packing.

Use α=√3/2, κ=(1−α)/2, A_*=α/2, and put

- E = Σ_T (area(T)−A_*), the area surplus;
- s_e=min(|e|²−1,1), q_e=min(max(|e|²−2,0),1);
- β_T=max_i |3θ_i/π−1|;
- H_T=Σ_{e of T} sign(π/2−θ_e) q_e, where the sign is +1 at equality and θ_e is the opposite angle.

SquareTorus Lemma 2 gives, for each such triangle,

    area(T)−A_* ≥ κ[Σ_e s_e + H_T],
    area(T)−A_* ≥ 2κ(β_T + H_T).

All face surpluses are nonnegative. Across interior edges, the two angular corrections in H sum to a nonnegative number by the angle condition, so

    Σ_T H_T ≥ −Σ_{e boundary} q_e.

### Proposition A (spatial opening budget without a hole-perimeter penalty)

    (1−α) Σ_{e interior} (|e|−1) ≤ E.

Indeed, summing the first local estimate yields

    E ≥ κ[2Σ_{e interior} s_e + Σ_{e boundary}(s_e−q_e)].

Since q_e≤s_e, the last sum is nonnegative. Since circumradius is at most one, |e|≤2, and s_e≥|e|−1 on this whole range. This proves the assertion. All boundary components, not just the outer boundary, are included. In particular, there is no additive term proportional simply to the circumference of the central hole.

### Proposition B (boundary-aware transport of degree defects)

Collapse all boundary vertices (outer as well as inner) of the patch to one reservoir vertex, and give every remaining graph edge cost one in the resulting quotient graph. For each interior vertex v, write c_v=6−deg(v), an integer. Assign to the reservoir the negative of the sum of these charges. The resulting positive and negative unit charges admit an integral pairing by graph paths whose total number of edges is at most

    floor(E/(1−α) + Σ_{e boundary} q_e).

In particular, if all boundary edges have length at most √2, this is at most floor(E/(1−α)), even if the boundary has arbitrarily many edges.

**Proof.** Summing the second local estimate gives Σ_T β_T ≤ E/(2κ)+Σ_boundary q_e. The three numbers 3θ_i/π−1 on a face sum to zero. Their total positive mass is β_T, since there are only three numbers. Send this mass from the positive to the negative vertices along edges of that face. The resulting fractional flow has cost Σ_T β_T. At interior vertices its divergence is 6−deg(v), because the incident angles sum to 2π. At the collapsed boundary vertex the divergence is necessarily the remaining balancing charge. Collapsing the boundary can only reduce path costs. Remove directed cycles and decompose the flow into source-to-sink paths. Integral source and sink masses admit an integral minimum-cost transport no more expensive than this fractional transport (equivalently use integral flows with integer supplies). This proves the bound, including the floor since the resulting cost is an integer.

The transport statement yields a localization test. If an interior charge c_v has magnitude k>0 and there are no oppositely signed interior charges within graph radius R of v, and the boundary reservoir is at distance at least R, then

    k R ≤ E/(1−α) + Σ_boundary q_e.

Indeed, each of the k unit charges there must be transported at least R edges. Thus an isolated degree defect cannot escape arbitrarily far from its compensating charge or an actual boundary without a geometric area cost. This is a statement about **degree defects**, not about the range of an elastic displacement when all degrees remain six.

## 3. Finite opening budget contributed by central holes

Now work in the original physical units of a packing with minimum separation t, and assume the exterior patch can be triangulated with the normalized hypotheses above at t. Let F denote its number of faces, let A_o be its outer polygon's area and A_h the sum of the areas of its holes. Define

    D(t)=A_o(t)−A_h(t)−A_* F t² ≥ 0.

Rescaling Proposition A gives

    (1−α)t Σ_{e interior} (|e|−t) ≤ D(t).               (I)

Suppose there are endpoints t_0≤t_1 with the same F (for example, same number of sites, boundary vertices and holes, since Euler gives F=2V−b−2χ, with χ=1−number of holes). Retriangulation in between is allowed. Then

    A_* F (t_1²−t_0²)
      +(1−α)t_1 Σ_{e interior at t_1} (|e|−t_1)
    ≤ D(t_0) + A_o(t_1)−A_o(t_0) + A_h(t_0)−A_h(t_1).     (II)

This follows by writing the exact difference of D at the two endpoints and substituting (I). Thus if the outer boundary is fixed, the net growth of the squared separation across **any number of intervals with that same F**, plus final interior excess length, must be paid from the initial area surplus and the actual loss in area of the central holes. Intermediate subdivision does not increase the available payment.

There is also a displacement form. Let the vertices of a boundary polygon have the same cyclic labels at the endpoints and move by at most ρ. If the initial perimeter is P and the number of its edges b, then its unsigned area changes by at most

    P ρ + (b/2)ρ².

To prove it, orient both simple polygons consistently, write p_i for the original vertex and u_i for its displacement, and expand the signed shoelace formula:

    A_new−A_old =
      ½ Σ_i u_i × (p_{i+1}−p_{i−1}) + ½ Σ_i u_i × u_{i+1}.

The triangle inequality and |u_i|≤ρ give the estimate. For multiple holes sum the bounds. Combining with (II), when the outer polygon is fixed,

    A_* F (t_1²−t_0²)
     +(1−α)t_1 Σ_{e interior at t_1} (|e|−t_1)
    ≤ D(t_0) + Σ_h [P_h ρ_h + (b_h/2)ρ_h²].                (III)

For changing outer boundary one must also charge its swept area. This is an area-based alternative to summing local force balances for the geometric part of the opening.

## 4. Application limits and a concrete next test

[WeightedSurface §6](../paths/WeightedSurface.md) controls the sum of weighted face excess and edge errors in the saturated extension of a near-optimal configuration. On an interior patch with weight bounded below by λ>0, its existing estimate gives control on E there. Boundary penalties in Proposition B can also be charged to the weights of adjacent faces, since q_e≤2(|e|−1) for |e|≤2. If the patch is chosen with short cut edges, they vanish altogether. This gives a local degree-charge transport bound in the exterior outside the low-weight central hole once the patch and its saturation conditions are justified. Unlike total degree counts it also controls how far uncompensated charges can separate.

There are two essential gaps before these facts can be used to prove genuine jumps in the square.

1. The deep-window optimizers are generally **not saturated in their holes**. The area and angle hypotheses must be obtained on a definite exterior patch, or on an artificial completion whose extra points carry a precisely justified weight/error budget. Moreover the minimum-separation scale and face count may change. One cannot silently assume a fixed regular triangular annulus around the hole throughout an optimizer branch. The equilateral reconstruction and signed-area identity of Wang–Yue–Zeng have an additional matching/holonomy condition when used to classify discrete defects; that condition is not automatic at square walls. The elementary bounds (I)–(III) have no such holonomy assumption.
2. (II) controls net geometric separation growth and final spatial edge slack. It does **not** control the accumulated positive variation of individual edge lengths or the continuous loss of the distance-sum objective. A configuration can spend and restore the same area slack; an arbitrarily oscillating admissible path need not be an optimizing branch. In particular even a bounded area surplus or a small graph charge transport cost does not exclude rapid continuous decline of F_n. Proving a one-sided variation bound or coupling the budget to the score/pressure of actual optimizers remains necessary. The very narrow Pell pressure windows can have a geometric growth of area smaller than the available hole slack by many powers of the lattice spacing, in which case (II) alone gives no contradiction.

**Next test.** Identify the exterior patch in the actual deep-window estimates (not merely a convenient hypothetical triangulation), select boundaries along short edges on which the current matching holds, and quantify the *change* of D and swept hole area over the same regular loss interval. Then ask whether the weighted area budget can control the normal displacement along the hole interface strongly enough to bound continuous score loss. If the only available estimate is instantaneous E or the total count of isolated degree charges, it will not resolve the jump question.
