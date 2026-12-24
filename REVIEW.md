# Proof and reference checks

This record accompanies the two manuscripts by Runxuan Ma. It distinguishes paper arguments, exact computations and Lean proofs. These are author-side checks. No external referee report is implied.

## Paper I

The [article](papers/square/UnitSquareDistances.pdf) and [Online Resource 1](papers/square/OnlineResource1.pdf) form the English proof. The local arguments require the full products of coordinate intervals in the derivative tests. A segment used to compare scores may leave the feasible set. The containment tests always use one common square symmetry and an injective matching.

| Claim | Where to check | Decisive step |
|---|---|---|
| Two to four sites, including the packing endpoints | Article §2 | Corner decompositions, coordinate variation and the convex perimeter bound on the two remaining coordinates |
| First rows for five to nine | Article §3 | Corner capacity, half-plane counts, equality for cyclic blocks and equality in convex combinations |
| Five sites above the midpoint | Article §4 and [five slabs](papers/square/certificates/five_slabs.py) | Diamond case, four relaxations of the crowded quadrant, 8,160 endpoint lists, eight exact ties at zero |
| Six II | Article §9, Theorem V3 and [strip](papers/square/certificates/strip.py) | Two additional rows compensate for degenerating contact gradients. The global score threshold is uniform. |
| Six III–V | Resource §§2.1–2.3 and [six.cpp](papers/square/supplement/six.cpp), m6 | Exclude the old neighbourhood, bound the two circle contacts, compare equal and mixed endpoints, isolate the first crossing |
| Six VI | Resource §2.4, r6 | Exclude the second old neighbourhood. Compare with both orientations of the interior site after the diagonal exchange. |
| Six VII–VIII | Resource §2.5, u6 | Two closed boxes, a separate score-free packing test, strict local losses and a derivative separation in the rhombus parameter |
| Seven II–III | Resource §§3.1–3.2 and [seven.cpp](papers/square/supplement/seven.cpp), low7 and mid7 | Control inward losses, exclude the former optimum for every positive increment and bound all seven displacements |
| Seven IV–VI | Resource §§3.3–3.4, bridge7, cross7 and high7 | The parameter covers overlap. Opposite signs and strict derivative bounds isolate the crossing. The terminal packing leaves one free site. |
| Eight II | Resource §4 and [eight_bounds.py](papers/square/supplement/eight_bounds.py) | Bound the two types of noncentral holes, then sum the four side estimates including corner movement |
| Nine II–III | Resource §5 and [nine.cpp](papers/square/supplement/nine.cpp) | Three-gap estimate, diagonal switch and strip contraction with a strictly optimal vertex of the relaxation |
| All packing limits | Article §9, V1–V2 and [check.py](papers/square/certificates/check.py) | Signed residual bounds and full coverage. The seven-site certificate matches six prescribed labels. The last site is fixed by the score. |

The proofs of V2 and V3 take the candidate coordinates as input and verify their bounds independently of the classification. The supplementary comparisons may therefore invoke them. The [verification record](VERIFICATION.md) gives replay counts and the negative tests. The [atlas check](scripts/check_atlas.py) independently evaluates the candidates at both endpoints and at the plotted spacing, compares the 25 drawings and tests the 17 transitions. Its decimal arithmetic has no role in the proof.

## Paper II

See the [manuscript](papers/polytopes/SeparationPolytopes.pdf), [proof audit](papers/polytopes/AUDIT.md) and [Lean statement map](VERIFICATION.md#theorem-map).

| Claim | Check |
|---|---|
| §1, two traces | Take the closure of the union of strict superlevels for the right limit. The left limit uses nested compact fibres. The formal proofs cover elimination, convergent one-sided expansions and algebraic specialization with algebraic wall data. |
| §2, sharpness and branches | Exclude translations and collinear interior sites. Equality for all pair norms forces a homothety. Rank gives nonsingular subsystems. Lean proves the count by real perturbation and interpolation. The formal Nash partition keeps the exceptional fibres. A maximum of the score minus a line would contradict strict positivity of the second variation on an advancing tangent. |
| §3, deletion and components | A zero length derivative permits transverse motion. Retention of a pair requires the entire relative velocity to vanish. A removed edge disconnects its endpoints. Lean checks the projection definition of local dimension, relative balls, the length bound on all subdivisions and the degree-zero cokernel. |
| §4, opening and selection | The homogeneous linear bound gives the upper order for arbitrary displacements. Successive transverse gains give recovery motions. The maximum opening in ordinary spacing is attained in each closed ball. Compare all right-trace winners after subtracting the jump. |
| §4, coefficient | Project off the row kernels to extract an attaining tuple. Repair zero-gain transitions in increasing order. The manuscript explains the conversion from squared spacing in Lean. |
| §4, other limits | Test the linear face for the left derivative and its Hessian for a flat contact. At collisions separate coincident pairs before scaling. Lean checks the square growth estimate for the sequence of derivatives at zero. |
| §5, examples | The trapezoid proof compares signed coordinates. The higher-dimensional family compares the entire convex hull using the terminal displacement. Lean checks the global optima in both constructions and counts the deletion rounds. The dimension increases with the depth. |

## Reference register

The two lists contain 6 and 20 published entries. Three are shared. The links identify the editions or records used for metadata. The last column records the role of each work. Specific theorem, example and figure citations were compared with the available texts. General background references are not premises for the new case computations.

| Work | Article | Use or locator |
|---|---|---|
| [Baryshnikov, Bubenik and Kahle](https://doi.org/10.1093/imrn/rnt012) | Both | Clearance regularity and balance, [Corollary 3.4, Theorems 4.2 and 5.1](https://arxiv.org/pdf/1108.3061) |
| Berge, *Topological Spaces*, translated by E. M. Patterson, Oliver and Boyd (1963) | II | Maximum theorem, Chap. VI, §3. Edition and locator checked through secondary records. The compactness proof is included. |
| [Bochnak, Coste and Roy](https://doi.org/10.1007/978-3-662-03718-8) | II | Real algebraic geometry and semialgebraic preparation |
| [Bonnans and Shapiro](https://doi.org/10.1007/978-1-4612-1394-9) | II | Perturbation analysis and sensitivity |
| [Burke and Ferris](https://doi.org/10.1137/0331063) | II | Linear growth terminology for sharp minima |
| [Cevallos, Eisenbrand and Zenklusen](https://doi.org/10.1137/1.9781611974782.9) | I | Max-sum selection on finite ground sets, SODA 2017, pp. 130–142 |
| [Connelly 1988](https://www.iri.upc.edu/people/ros/StructuralTopology/WholeIssues/st14-ocr.pdf#page=48) | II | Theorems 5.2, 6.1 and the release argument in the proof of Theorem 9.1 |
| [Connelly 2008](https://doi.org/10.1016/j.ejc.2008.01.009) | Both | Fig. 2, seven disks with a fixed six-disk spine |
| [Connelly and Gortler](https://doi.org/10.1007/s00454-015-9670-5) | II | Successive stress restrictions in universal rigidity |
| [Connelly and Whiteley](https://doi.org/10.1137/S0895480192229236) | II | Second-order strut equations |
| [Cox, Little and O’Shea](https://doi.org/10.1007/b138611) | II | Second edition, isolated-root Bézout bound for the nonsingular active subsystems |
| [Donev et al.](https://doi.org/10.1016/j.jcp.2003.11.022) | II | Linear programming tests for jamming |
| [Hardt](https://doi.org/10.2307/2374240) | II | Optional simultaneous semialgebraic triviality on the open pieces. The formal proof does not use it. |
| [Hinow](https://doi.org/10.1007/s11590-012-0566-5) | Both | §2, Lemma 1 and Fig. 3 on clearance maxima and jamming |
| [Hoffman](https://doi.org/10.6028/jres.049.027) | II | Linear inequalities and distance to a fixed polyhedron |
| [Li, Mordukhovich, Nghia and Pham](https://doi.org/10.1007/s10107-016-1014-6) | II | Parametric polynomial systems, published version in *Math. Program.* 168, 313–346 |
| [Li, Mordukhovich and Pham](https://doi.org/10.1007/s10107-014-0806-9) | II | Example 3.2 and its reference 36 on chains of powers |
| [Luo and Pang](https://doi.org/10.1007/BF01582210) | II | Source credited for the quadratic case in the previous example |
| [Markót](https://doi.org/10.1007/s10898-021-01086-z) | I | Interval methods for the square packing problem |
| [Pham](https://doi.org/10.1137/19M1237466) | II | Tangency exponents, *SIAM J. Optim.* 30, 1777–1794 |
| [Schaer](https://doi.org/10.4153/CMB-1965-018-9) | I | Table 1, classical square packing data and the point-distance convention |
| [Sremac, Woerdeman and Wolkowicz](https://doi.org/10.1137/19M1289327) | II | Singularity degree, published version in *SIAM J. Optim.* 31, 812–836 |
| [Sturm](https://doi.org/10.1137/S1052623498338606) | II | Reciprocal powers of two in linear matrix inequality bounds |

The text of Paper II also points to [Coste's lecture notes](https://perso.univ-rennes1.fr/michel.coste/polyens/RASroot.pdf), [Gortler, Holmes-Cerfon and Theran](https://arxiv.org/abs/2506.03108) and [Li, Santangelo and Holmes-Cerfon](https://arxiv.org/abs/2509.23072). These and the companion manuscripts are identified in the text outside the numbered bibliographies.
