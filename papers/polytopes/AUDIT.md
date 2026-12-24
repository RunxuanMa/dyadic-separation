# Proof and literature audit for Paper II

This note concerns Sections 2–5. The theorem names match the [manuscript](SeparationPolytopes.pdf). It records a targeted comparison with the primary texts below. It is not a bibliometric certification of priority.

## 1. What changed in the proof

| Question | Resolution |
|---|---|
| Is a row with identically zero length derivative retained? | Retain the edge exactly when the full relative velocity vanishes on the current cone. A forced scalar row can release transversely. Walls are retained by the scalar zero test. |
| Can the individually releasable rows release together? | In the relative interior of the cone every nonzero nonnegative row is positive. The bad vector equalities form finitely many proper subspaces of the span. A single velocity avoids all of them. |
| Can two removed vertices remain connected through retained edges? | The endpoints of a **removed edge** cannot stay connected. Equality of velocities propagates along any retained path. Each executed deletion therefore increases the component count, including isolated vertices. The initial count plus depth is at most the site count. |
| Can an earlier gain be consumed at the next scale? | Choose the next positive coefficient small enough for the finitely many forced rows just released. The old quadratic slack and the new linear term have the same degree. Subsequent terms have higher degree. This gives one family valid for every sufficiently small positive radius. |
| Does the upper bound assume a special arc? | No. Every feasible displacement obeys the estimate for each residual cone. The violation of a retained row is at most quadratic in its relative displacement. A homogeneous linear error bound gives the next squared scale. |
| What if the last graph is empty? | Use a scalar forced row from the preceding step to bound the final gain. This row need not occur in the final graph. At depth zero use the Lipschitz bound for separation. |
| Is a locked terminal graph decisive? | On an edge component its admissible velocities agree. Any nonzero common velocity gives a one-site motion at a vertex of maximal projection. This contradicts retention on an incident edge. The component is rigid. |
| Which optimizers matter at a jump? | Compare the old maximizers to detect a jump. For the rate, minimize the depth over all winners on the closure of the strict superlevels. Then minimize the coefficient among winners at that depth. |
| Is the coefficient minimum attained? | Project a subsequence realizing the normalized lower limit off the common row kernels. It gives an admissible tuple. Dilate and perturb in increasing order to construct recovery arcs from every admissible tuple. Each transition with both zero right side and zero quadratic gain is repaired before perturbing the next vector. This bounds the upper limit by the same minimum. |
| Can an arbitrary local branch limit use a new nonsingular basis? | No. Section 4 supplies a four-site counterexample in a quadrilateral. The revised continuation assertion assumes a positive limiting spacing and global maximizers, for which the appropriate left or right trace gives local maximality. |

### Lean proof of the coefficient minimum

[Jets.lean](../../Separation/Jets.lean) constructs a linear projection using a section of the quotient by the span of the current cone. The projection preserves all rows vanishing on the cone. A quadratic bound makes the projected velocities bounded after rescaling. An ultrafilter extracts the next velocity without requiring a regular optimizer path. [Recovery.lean](../../Separation/Recovery.lean) dilates the entire jet and uses successive neighbourhoods to keep all repaired inequalities strict. This includes the case in which the transition right side and incoming quadratic term are both zero.

[Coefficient.lean](../../Separation/Coefficient.lean) proves an attained minimum on closed restrictions whose maximizing points are interior to the restriction. A small ball isolates one trace winner. Taking the whole space includes all winners. The two-sided rate excludes higher depths and the uniqueness of a least real number gives convergence for the full one-sided filter. [EnvelopeFormula.lean](../../Separation/EnvelopeFormula.lean) gives the jump-adjusted result in ordinary spacing.

## 2. Independent check of sharpness in every depth

For each dimension $d\ge2$ use $d+1$ sites in the hull of the path vertices and one extra vertex. The proof in Section 5 has independent checks at three levels.

1. **Unrestricted score.** If $D>0$ old vertices are missing after collapse, the deficit is at least $(2-\sqrt2)D$, while undoing the collapse costs at most $D/2$. When $D=0$ the exceptional replacement loses strictly by the square-root tangent inequality. Equality in the product decomposition forces singleton supports. This controls the entire original polytope.
2. **Localization.** The displayed nested radical branch is feasible and converges to the unique unrestricted orbit. A sequence of better competitors away from every permutation of that orbit would give a second unrestricted optimizer by compactness.
3. **Strict comparison.** Excesses $\Delta_i$ in the indicated face directions satisfy $\Delta_i\ge0$ and $\Delta_{i-1}+\beta_i\le C\rho\Delta_i$. The terminal projection supplies the first-order score change $-G_d\Delta_d$. Every other change is bounded by $C'\rho\Delta_d$. These estimates hold for any competitor in the chosen neighbourhood. Equality forces every displacement to agree with the proposed branch.

Consequently the construction gives a unique global orbit, up to the stated symmetries, for an interval to the right of 1. The existence of this interval is qualitative for each fixed dimension. No uniform interval in dimension or realization in a fixed square is asserted.

The Lean proof of [Path.all_depths](../../Separation/EnvelopeFormula.lean) derives the geometric estimates within the development. [Faces.lean](../../Separation/Faces.lean) and [OffFace.lean](../../Separation/OffFace.lean) bound displacements from the designated edges, using the full directional projection even in the last slot. [Terminal.lean](../../Separation/Terminal.lean) subtracts two norms by rationalizing the difference. This gives an exact secant coefficient tending to the terminal gradient. [Domination.lean](../../Separation/Domination.lean) absorbs the remaining distances with a Lipschitz bound. [GlobalFamily.lean](../../Separation/GlobalFamily.lean) excludes distant competitors by compactness and the equality case in [Polytope.lean](../../Separation/Polytope.lean).

The [verification record](../../VERIFICATION.md#paper-ii) also gives the separate left-hand and zero-spacing statements. The latter allow coincident labels and split the score into smooth and tied terms before minimizing over occupied vertices.

## 3. Prior results and the remaining comparison

The searches covered canonical pushes, rigid subpackings, infinitesimal and higher-order strut rigidity, singularity degree, semidefinite error bounds, polynomial Hölder bounds, parametric stability, tangency exponents and jet characterizations of growth. The following are the most relevant overlaps.

| Source and pinpoint | What is already present | Scope of the comparison in this paper |
|---|---|---|
| [Connelly 1988](https://www.iri.upc.edu/people/ros/StructuralTopology/WholeIssues/st14-ocr.pdf#page=48), §§5, 6, proof of Theorem 9.1, pp. 56–57 | Full-velocity classes, extreme member, canonical push, repeated release and a rigid subpacking | Explicit credit for the qualitative argument. The parallel depth, matching two-sided order and global score selection require quantitative estimates. |
| [Connelly 2008](https://doi.org/10.1016/j.ejc.2008.01.009), Theorem 2.1, remarks 2 and 5, Fig. 2, and [Donev et al. 2004](https://doi.org/10.1016/j.jcp.2003.11.022) | Rigid spine, rattlers, linear tests for jamming | The located core is constant on a component. The score question requires comparing the surviving components. |
| [Baryshnikov, Bubenik and Kahle](https://doi.org/10.1093/imrn/rnt012), Corollary 3.4 and Theorems 4.2, 5.1, and [Hinow](https://doi.org/10.1007/s11590-012-0566-5), §2 and Fig. 3 | Balanced critical configurations, regularity and clearance extrema | Balanced levels screen candidate events. Determining a value jump uses every maximizing component. |
| [Connelly and Whiteley](https://doi.org/10.1137/S0895480192229236), §4, and [Connelly and Gortler](https://doi.org/10.1007/s00454-015-9670-5), §§8, 10, 12 | Quadratic strut terms, hierarchical stresses and iterative rigidity | The cones here expand as rows disappear. All original contacts must gain a common positive margin. |
| [Hoffman](https://doi.org/10.6028/jres.049.027), [Sturm](https://doi.org/10.1137/S1052623498338606), [Sremac, Woerdeman and Wolkowicz](https://doi.org/10.1137/19M1289327) | Polyhedral error bounds, singularity degree and exponents involving reciprocal powers of two | Iterated roots are established. The present order is exact in both directions for unilateral exterior-ball constraints. |
| [Li, Mordukhovich and Pham](https://doi.org/10.1007/s10107-014-0806-9), Example 3.2 and its [reference 36](https://doi.org/10.1007/BF01582210), and [parametric extension](https://doi.org/10.1007/s10107-016-1014-6) | Polynomial chains with exponent at most $p^{-m}$, including quadratic chains, and Hölderian stability | Nested powers have prior examples. The unweighted distance objective, common convex container and unique globally optimal orbit impose additional constraints. |
| [Pham](https://doi.org/10.1137/19M1237466), [Gortler, Holmes-Cerfon and Theran](https://arxiv.org/abs/2506.03108), Theorems 3.13, 3.15 and 4.1, and [Li, Santangelo and Holmes-Cerfon](https://arxiv.org/abs/2509.23072), §3 | Tangency exponents, rational sharp growth from flex jets, constrained extrema of bar frameworks | Here a finite sequence of linear feasibility tests gives a dyadic exponent. A smaller system retaining only the relevant transition rows determines the leading coefficient. |

**Status.** Semialgebraic finiteness, the qualitative release argument, linear error bounds and repeated-root phenomena have established precedents. The component and homology statements are deductions in this setting. The precise local order, its graph bound, the finite coefficient problem and the explicit global family are the main candidate contributions. No matching theorem covering the entire combination was located in the works compared above. Priority beyond those comparisons remains unverified.

