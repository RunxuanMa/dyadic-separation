# Verification record

## Paper I

The [square manuscript](papers/square/UnitSquareDistances.pdf) and its [proof appendices](papers/square/supplement) form one argument. The manuscript gives the optimizing coordinates, their domains and all transitions. The appendices give longer analytic comparisons and the interpretation of finite computations.

Running `bash scripts/square.sh` from the repository root performed the following checks.

| Check | Result | Meaning |
|---|---|---|
| Original finite comparisons | [Six transcript matches](verification/square.txt) | The five original programs and the additional five-site strict comparison reproduced the archived outputs. The three C++ programs used integer roots and no initial symmetry reduction. |
| C++ runtime instrumentation | [Matched again](verification/sanitize.txt) | The same six comparisons passed with undefined-behaviour instrumentation on the C++ computations. This is an implementation check. |
| Five-site tangent slabs | 8,160 endpoint lists | Both endpoints are counted on every slab. The eight ties occur at zero. |
| Eight packing limits | 502 roots, 512 splits | 954 exclusions and 60 local chart inclusions. |
| Six-site second branch | 84 roots, 4,715 splits | 3,826 exclusions and 973 local chart inclusions throughout the interval. |
| Rejection tests | Six corruptions rejected | The tests modify cover and multiplier data. |
| Contact depth | Eleven inputs | Each depth or lock follows from exact rational cone certificates at the specified configuration. |

The six-site searches report 390,460 nodes. Seven sites give 4,287,090. Nine sites give 3,804,308 localization nodes and another 29 derivative nodes. Node counts identify the replay. The analytic proofs justify how the cells cover continua and why each local comparison works. The certificate directory also retains a separate polygon arithmetic check from earlier work. It is independent of both principal theorems and is excluded from the main square command.

## Paper II

The formal development contains 22 modules below `Separation/`. Run the commands in the [main README](README.md). The [clean compilation and axiom log](verification/lean.txt) reports 29 selected declarations, all depending only on `propext`, `Classical.choice` and `Quot.sound`. The replay checks the proof sources for placeholders and compiles them with warnings treated as errors. The run used the official Lean 4.24.0 release and local copies of Mathlib v4.24.0 and its pinned dependencies. Lake reported the local path override in place of the Git dependency. The published project uses the standard Git dependency. The build and recheck were run locally.

| Claim | Kernel entry point or proof location |
|---|---|
| Linear loss at a weak local maximum | `Geometry.sharpness_of_max` |
| Full graph bound, including isolated labels | `Deletion.depth_add_count` |
| Simultaneous arc and uniform upper bound | `Arc.Witness.hasArc`, `Contact.Chain.upper`, `Geometry.real_exact_order` |
| Locking and component invariance | `Geometry.no_gain_iff_core_nonempty`, `Geometry.locatedCore_eq_of_connectedComponent` |
| Ordinary right limit and jump criterion | `Geometry.trace_limit`, `Geometry.jump_iff_all_locked` |
| Plateau or global two-sided estimate | `Geometry.right_classification` |
| Unconditional logarithmic exponent in the active case | `Geometry.right_log_order` |
| Uniqueness and positivity for a given nonzero normalized limit | `Geometry.leading_exponent` |
| Existence and minimization of the coefficient | Paper II, Section 4, projection of the lower-limit sequence and strict recovery arcs |
| Sharp family | `Path.gram`, `Path.face`, `Path.positive`, `Family.Collapse.global_optimality`, `Family.ContactChain.optimality`, `Family.dyadic_limit`, `Family.value_limit` |

In Lean the threshold in `RealFeas` is squared. For an ordinary spacing increment the squared increment is $2sh+h^2$. The pair list covers every unordered pair without loops. Choose one orientation per pair for the objective in the papers. The container is given by its inward wall inequalities. The hypotheses of a compact baseline level, a strictly higher feasible level and a container lying in no line express the interior-spacing case in the paper.

**Proof boundary.** The general two-sided estimate, logarithmic order and jump test are kernel-checked. The limit giving the positive coefficient has a paper proof independent of Puiseux expansions. The realization files prove the algebraic and scalar steps with explicit inputs for the geometric estimates, Jensen comparison and Taylor remainder. Instantiation of these bounds for the full polytope and compact localization are in Section 5. Other paper arguments outside Lean include the semialgebraic preparations, active-basis count, homology, left-hand and collision formulas, and the 25-branch classification. The [audit](papers/polytopes/AUDIT.md) distinguishes prior methods and the claims under review.

