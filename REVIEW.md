# Proof and reference checks

This record covers Papers I and II by Runxuan Ma. For the other manuscripts see [Paper III](papers/jamming/VERIFICATION.md) and [Papers IV and V](VERIFICATION.md#papers-iv-and-v-proof-dependencies). It distinguishes paper arguments, exact computations and Lean proofs. These are author-side checks. No external referee report is implied.

## Paper I

The [article](papers/square/UnitSquareDistances.pdf) and [Online Resource 1](papers/square/OnlineResource1.pdf) form the English proof. The local arguments require the full products of coordinate intervals in the derivative tests. A segment used to compare scores may leave the feasible set. The containment tests always use one common square symmetry and an injective matching.

| Claim | Where to check | Decisive step |
|---|---|---|
| Two to four sites, including the packing endpoints | Article §2 | Corner decompositions, coordinate variation and the convex perimeter bound on the two remaining coordinates |
| First rows for five to nine | Article §3 | Corner capacity, half-plane counts, equality for cyclic blocks and equality in convex combinations |
| Five sites above the midpoint | Article §4 and [five slabs](papers/square/certificates/five_slabs.py) | Diamond case, four relaxations of the crowded quadrant, 8,160 endpoint lists, eight exact ties at zero |
| Six II | Article §10, Theorem V3 and [strip](papers/square/certificates/strip.py) | Two additional rows compensate for degenerating contact gradients. The global score threshold is uniform. |
| Six III–V | Resource §§2.1–2.3 and [six.cpp](papers/square/supplement/six.cpp), m6 | Exclude the old neighbourhood, bound the two circle contacts, compare equal and mixed endpoints, isolate the first crossing |
| Six VI | Resource §2.4, r6 | Exclude the second old neighbourhood. Compare with both orientations of the interior site after the diagonal exchange. |
| Six VII–VIII | Resource §2.5, u6 | Two closed boxes, a separate score-free packing test, strict local losses and a derivative separation in the rhombus parameter |
| Seven II–III | Resource §§3.1–3.2 and [seven.cpp](papers/square/supplement/seven.cpp), low7 and mid7 | Control inward losses, exclude the former optimum for every positive increment and bound all seven displacements |
| Seven IV–VI | Resource §§3.3–3.4, bridge7, cross7 and high7 | The parameter covers overlap. Opposite signs and strict derivative bounds isolate the crossing. The terminal packing leaves one free site. |
| Eight II | Resource §4 and [eight_bounds.py](papers/square/supplement/eight_bounds.py) | Bound the two types of noncentral holes, then sum the four side estimates including corner movement |
| Nine II–III | Resource §5 and [nine.cpp](papers/square/supplement/nine.cpp) | Three-gap estimate, diagonal switch and strip contraction with a strictly optimal vertex of the relaxation |
| Search coverage for six, seven and nine sites | Online Resource 1, §1 and [independent checker](papers/square/search) | Count distinct root masks, recompute the contractions, follow both closed children and verify the prescribed inequality or matching at every leaf. |
| All 17 interior transitions | Article §9, Theorem 9.1 and [chart checks](Separation/SquareDepth.lean) | Take the right row even at a tie or jump. Check the simple zero or regular coordinate, then use the feasible ray and convexity to exclude cancellation of the first variation. |
| All packing limits | Article §10, V1–V2 and [check.py](papers/square/certificates/check.py) | Signed residual bounds and full coverage. The seven-site certificate matches six prescribed labels. The last site is fixed by the score. |

The proofs of V2 and V3 take the candidate coordinates as input and verify their bounds independently of the classification. The supplementary comparisons may therefore invoke them. The [verification record](VERIFICATION.md) gives replay counts and the negative tests. The [atlas check](scripts/check_atlas.py) independently evaluates the candidates at both endpoints and at the plotted spacing, compares the 25 drawings and tests the 17 transitions. Its decimal arithmetic has no role in the proof.

## Paper II

See the [manuscript](papers/polytopes/SeparationPolytopes.pdf), [proof audit](papers/polytopes/AUDIT.md) and [Lean statement map](VERIFICATION.md#theorem-map). The [clean workflow](.github/workflows/lean.yml) tests the build, the kernel and the index on the same commit.

| Claim | Check |
|---|---|
| §1, two traces | Take the closure of the union of strict superlevels for the right limit. The left limit uses nested compact fibres. The formal proofs cover elimination, convergent one-sided expansions and algebraic specialization with algebraic wall data. |
| §2, sharpness and branches | Exclude translations and collinear interior sites. Equality for all pair norms forces a homothety. Rank gives nonsingular subsystems. Lean proves the count by real perturbation and interpolation. The formal Nash partition keeps the exceptional fibres. A maximum of the score minus a line would contradict strict positivity of the second variation on an advancing tangent. |
| §3, deletion and components | A zero length derivative permits transverse motion. Retention of a pair requires the entire relative velocity to vanish. A removed edge disconnects its endpoints. Lean checks the projection definition of local dimension, relative balls, the length bound on all subdivisions and the degree-zero cokernel. |
| §4, opening and selection | The homogeneous linear bound gives the upper order for arbitrary displacements. Successive transverse gains give recovery motions. The maximum opening in ordinary spacing is attained in each closed ball. Compare all right-trace winners after subtracting the jump. |
| §4, coefficient | Project off the row kernels to extract an attaining tuple. Repair zero-gain transitions in increasing order. The manuscript explains the conversion from squared spacing in Lean. |
| §4, other limits | Test the linear face for the left derivative and its Hessian for a flat contact. At collisions separate coincident pairs before scaling. Lean checks the square growth estimate for the sequence of derivatives at zero. |
| §5, examples | The trapezoid proof compares signed coordinates. The higher-dimensional family compares the entire convex hull using the terminal displacement. Lean checks the global optima in both constructions and counts the deletion rounds. The dimension increases with the depth. |
| §5.2, coefficients | Compare the three reduced programs with the surviving walls and pairs, then check [attainment](Separation/WorkedJets.lean). The ordinary spacing increment and the unordered score are used throughout these examples. |
| §5.5, unit square | Compare the power from Article I, Theorem 9.1 with Theorem 4.2 after subtracting any jump. Constant right rows have no contacts at the base spacing. The [Lean proof](Separation/SquareDepth.lean) takes the classification in Article I as input. |

## Scope of the literature comparison

In Paper I the two extreme parameter values give different classical questions. The unrestricted problem admits repetitions. The largest feasible spacing fixes a packing problem, with a secondary score comparison whenever that packing is nonunique. The discrete literature also considers both objectives jointly. For a finite ground set the feasible subsets remain constant between successive pair distances. In the continuous square the optimum decreases strictly for five through nine sites. The classification determines the moving maximizers, their equality cases and the one-sided values throughout those intervals.

| Case | Established input or elementary reduction | What requires a score comparison |
|---|---|---|
| Zero spacing | Convexity reduces the search to corners. Equal mass solves the probability problem. The finite rational-weight result applies when four divides the cardinality. | An elementary parity calculation covers the other cardinalities. Every optimum collides from five sites on. |
| Two, three and four sites | The unrestricted solution stays feasible for two and four sites and through spacing one for three. | Above one the triangle must change shape. The perimeter is optimized up to the equilateral limit. |
| First intervals for five through nine | The half-plane integral is classical. Cyclic balance also appears for regular polygons. | The truncation bounds corner occupancy. The cut bound has to be attained with the actual, generally unequal, gaps and to control equality in the convex decomposition. |
| Packing endpoints | Classical packing gives the eight endpoint spacings. Uniqueness at eight and nine makes score evaluation immediate. | The seven-site free point must be selected. The uniform stability estimates address near-feasible configurations. |
| Three jump levels | In disk coordinates $\rho=t/(2(1+t))$, Hinow’s Fig. 3 depicts the two six-site endpoints. His Table 1 also records the seven-site radius, shared with the eight-site packing. | For seven sites the match is at the level of the radius. In all three cases the classification proves that the endpoint wins and identifies the strict right loss and successor. |

Paper II separates singularity degrees of convex systems from the deletion depth of unilateral contacts. The [detailed comparison](papers/polytopes/AUDIT.md#what-the-comparison-proves) includes the exact coefficient and states which arguments are outside the Lean verification.

## Reference register

The bibliographies contain 24 entries in Paper I and 29 in Paper II. Three are shared, giving 50 distinct works. The English and Chinese editions of Paper I use the same numbering. Preprint versions are pinned to preserve theorem numbers. The register distinguishes direct comparisons, secondary attributions and background references.

| Work | Article | Use or locator |
|---|---|---|
| [Alexander 1975](https://doi.org/10.2140/pjm.1975.56.297) | I | §2, example (1), and Proposition 3.1. The two ordered orientations in the energy give the factor two relative to the sum over unordered pairs. |
| [Alexander and Stolarsky 1974](https://doi.org/10.1090/S0002-9947-1974-0350629-3) | I | Theorem 3.3 and Corollary 3.2 on a finite set with rational optimal weights. Convexity supplies the reduction to the four corners. |
| [Barg, Boyvalenkov and Stoyanova](https://doi.org/10.1016/j.disc.2023.113346) | I | §1.1. The separation hypothesis is used for lower bounds on the spherical distance sum. |
| [Baryshnikov, Bubenik and Kahle](https://doi.org/10.1093/imrn/rnt012) | Both | Clearance regularity and balance, [Corollary 3.4, Theorems 4.2 and 5.1](https://arxiv.org/pdf/1108.3061) |
| Berge, *Topological Spaces*, translated by E. M. Patterson, Oliver and Boyd (1963) | II | Maximum theorem, Chap. VI, §3. Edition and locator checked through secondary records. The compactness proof is included. |
| [Björck 1956](https://doi.org/10.1007/BF02589412) | I | Theorem 4, uniqueness for powers strictly between zero and two. Paper I uses a direct vertex argument at power one. |
| [Bochnak, Coste and Roy](https://doi.org/10.1007/978-3-662-03718-8) | II | Real algebraic geometry and semialgebraic preparation |
| [Bonnans and Shapiro](https://doi.org/10.1007/978-1-4612-1394-9) | II | Perturbation analysis and sensitivity |
| [Borwein, Li and Yao](https://doi.org/10.1137/130919052) | II | Example 3.1, Theorem 3.3 and Remark 3.5. Polynomial chain, local bound and question on the exponent. |
| [Burke and Ferris](https://doi.org/10.1137/0331063) | II | Linear growth terminology for sharp minima |
| [Cevallos, Eisenbrand and Zenklusen](https://doi.org/10.1137/1.9781611974782.9) | I | Max-sum selection on finite ground sets, SODA 2017, pp. 130–142 |
| [Connelly 1988](https://www.iri.upc.edu/people/ros/StructuralTopology/WholeIssues/st14-ocr.pdf#page=48) | II | Theorems 5.2, 6.1 and the release argument in the proof of Theorem 9.1 |
| [Connelly 2008](https://doi.org/10.1016/j.ejc.2008.01.009) | Both | Fig. 2, seven disks with a fixed six-disk spine |
| [Connelly and Gortler](https://doi.org/10.1007/s00454-015-9670-5) | II | Successive stress restrictions in universal rigidity |
| [Connelly and Whiteley](https://doi.org/10.1137/S0895480192229236) | II | Second-order strut equations |
| [Cox, Little and O’Shea](https://doi.org/10.1007/b138611) | II | Second edition, isolated-root Bézout bound for the nonsingular active subsystems |
| [Demaine et al.](https://doi.org/10.1016/j.comgeo.2008.04.005) | I | Theorem 4.1 on selecting distinct vertices of a regular polygon. The signs of the cut inequalities for the square marks are proved in Paper I. |
| [Donev et al.](https://doi.org/10.1016/j.jcp.2003.11.022) | II | Linear programming tests for jamming |
| [Drezner, Kalczynski and Salhi](https://doi.org/10.1016/j.omega.2018.08.013) | I | Continuous locations under a lower separation bound in a convex polygon, with fixed communities in the objective |
| [Fejes Tóth 1956](https://doi.org/10.1007/BF02020534) | I | Classical maximum chord sum on a circle |
| [Finch, v2](https://arxiv.org/abs/2611.31045v2) | I | Theorem 2.2, Corollary 2.3 and Example 2.4. The square energy is $(2+\sqrt2)/4$ for probability measures. |
| [Gortler, Holmes-Cerfon and Theran, v2](https://arxiv.org/abs/2506.03108v2) | II | Theorem 4.1, equation (9), Definition 4.2 and Figs. 4–5. Half the tight growth order and the Leonardo-3 example. |
| [Hardt](https://doi.org/10.2307/2374240) | II | Optional simultaneous semialgebraic triviality on the open pieces. The formal proof does not use it. |
| [He and Robertz, v3](https://arxiv.org/abs/2506.22019v3) | II | §4, higher-order tests for polyhedral surfaces |
| [Hinow](https://doi.org/10.1007/s11590-012-0566-5) | Both | §2, Lemma 1, Figs. 3–4 and Table 1. Six-site labels $T^6_3,T^6_5$ and the common radius polynomial of $T^7_6,T^8_{14}$. |
| [Hoffman](https://doi.org/10.6028/jres.049.027) | II | Linear inequalities and distance to a fixed polyhedron |
| [Hou and Shao](https://doi.org/10.1007/s00454-010-9307-7) | I | Interval proof for five sites on a sphere and the same distance sum |
| [Kuby 1987](https://doi.org/10.1111/j.1538-4632.1987.tb00133.x) | I | Network models and a multicriteria approach using minimum and average separation |
| [Li, Mordukhovich and Pham](https://doi.org/10.1007/s10107-014-0806-9) | II | Example 3.2 and its reference 36 on chains of powers |
| [Li, Mordukhovich, Nghia and Pham](https://doi.org/10.1007/s10107-016-1014-6) | II | Parametric polynomial systems, published version in *Math. Program.* 168, 313–346 |
| [Li, Santangelo and Holmes-Cerfon, v3](https://arxiv.org/abs/2509.23072v3) | II | Theorems 3.5 and 5.4. The cubic criterion has isostatic and constraint independence hypotheses. |
| [Luo and Pang](https://doi.org/10.1007/BF01582210) | II | Source credited for the quadratic case in the previous example |
| [Lángi](https://doi.org/10.1007/s13366-012-0120-8) | I | Fig. 1 and preceding paragraph, perimeter of the corner triangle |
| [Markót and Csendes](https://doi.org/10.1137/S1052623403425617) | I | Verified interval method for 28–30 circles |
| [Markót](https://doi.org/10.1007/s10898-021-01086-z) | I | Interval enclosures of the optimum and optimizers for 31–33 circles |
| [Nawratil 2025](https://doi.org/10.1016/j.mechmachtheory.2024.105853) | II | Definitions 3–4 and Example 5, intersection multiplicities of mechanisms |
| [Nurmela and Östergård](https://doi.org/10.1007/PL00009472) | I | §3, Table 3, pp. 448–449. Packing proofs including six through nine sites. |
| [Parreño, Álvarez-Valdés and Martí](https://doi.org/10.1016/j.ejor.2020.07.053) | I | Model 5, Bi-level MaxSum. The threshold is the best minimum distance on the finite candidate set. |
| [Pham](https://doi.org/10.1137/19M1237466) | II | Tangency exponents, *SIAM J. Optim.* 30, 1777–1794 |
| [Schaer and Meir](https://doi.org/10.4153/CMB-1965-004-x) | I | Equation (1) and its equality case for eight sites |
| [Schaer](https://doi.org/10.4153/CMB-1965-018-9) | I | Table 1, Fig. 1 and the nine-site uniqueness argument. The seven-site proof is reported there and treated explicitly in Nurmela and Östergård. |
| [Sremac, Woerdeman and Wolkowicz](https://doi.org/10.1137/19M1289327) | II | Singularity degree, published version in *SIAM J. Optim.* 31, 812–836 |
| [Stolarsky 1975](https://doi.org/10.2307/2040718) | I | Separation deduced from optimality on the unit two-sphere |
| [Sturm](https://doi.org/10.1137/S1052623498338606) | II | Reciprocal powers of two in linear matrix inequality bounds |
| Tarnai 1989 | II | Acta Tech. Hung. 102, 363–378. Attribution for the chain via Tarnai and Lengyel (2011), p. 594. |
| [Tarnai and Lengyel](https://doi.org/10.2140/jomms.2011.6.591) | II | Fig. 3 and p. 594, mechanism order seven versus elongation order eight for three units |
| [Wang and Pang](https://doi.org/10.1080/02331939408844003) | II | Global estimate checked against the publisher abstract. Theorem 3.1 and the degree convention on p. 7 are identified in Yi, Li and Pong, following Definition 3.3 and Theorem 4.3. |
| [Yang, Bui and Loxton](https://doi.org/10.1016/j.ejor.2026.02.030) | I | Fixed cutoff in a discrete bi-objective model with a median objective and a max-sum objective |
| [Yi, Li and Pong, v1](https://arxiv.org/abs/2612.36997v1) | II | Definitions 3.1, 3.3 and 4.1, Lemma 3.1, Theorem 4.3 and Example 4.1. Compare the ordered decomposition with the chain and the initial linear cone separately. |
| [Yuan and Ding](https://doi.org/10.1017/S0025557200174947) | I | Necessary and sufficient fitting conditions for a prescribed triangle |

[Coste’s lecture notes](https://perso.univ-rennes1.fr/michel.coste/polyens/RASroot.pdf) and the two companion manuscripts are linked in the text outside the numbered bibliographies.
