# Verification record

## Paper I

The [square manuscript](papers/square/UnitSquareDistances.pdf) and its [English supplement](papers/square/OnlineResource1.pdf) form one argument. The manuscript gives the optimizing coordinates, their domains and all transitions. The supplement gives the longer comparisons and explains the [finite computations](papers/square/supplement). See the [proof and reference checks](REVIEW.md) for their dependencies.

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

The separate command `python3 scripts/check_atlas.py` checks each panel against the formulas up to square symmetry, compares the set of drawn contacts and tests both ends of every row, using the continuous extension at excluded endpoints. Its 70-digit calculations check the three jump sizes and the signs at both ends of each crossing bracket. These are regression tests. The proof uses the exact arithmetic checks above.

## Paper II

The development has 45 Lean modules under [Separation](Separation), with 65 declarations selected in [Audit.lean](Audit.lean). The [replay log](verification/lean.txt) records the results. Follow the [build instructions](README.md#checking-the-lean-proofs) to reproduce the checks.

The run used Lean 4.24.0 and local copies of Mathlib v4.24.0 and its dependencies. Lake reported a manifest warning because the local dependency used a path in place of the published Git source. The replay compiled every module into a temporary directory with warnings as errors. It compared the module list with the files on disk, checked for proof placeholders and audited the selected declarations against the allowlist of `propext`, `Classical.choice` and `Quot.sound`. The local dependency override is absent from the repository.

### Kernel replay

[KernelReplay.lean](scripts/KernelReplay.lean) reads the project object files as data and builds a fresh environment from the external imports. It rejects project imports in that environment, duplicate names, new axioms, placeholders, partial definitions and unsafe declarations. The one explicit exclusion is the compiler-generated executable helper `Separation.Deletion.iterate._unsafe_rec`. Its logical definition `Separation.Deletion.iterate` is included. Lean's `Environment.replay` checks the declarations and compares generated constructors and recursors with their stored versions. A final pass traverses the dependencies of every reconstructed logical constant with Lean's axiom collector. The [kernel log](verification/kernel.txt) reports 1,051 logical constants, including 789 theorem declarations. These counts include generated declarations. Their axiom union is exactly `propext`, `Classical.choice` and `Quot.sound`.

### Theorem map

Names below are relative to `Separation`. The two main conclusions appear together in [EnvelopeFormula.lean](Separation/EnvelopeFormula.lean).

| Claim | Lean statements |
|---|---|
| Weak local maximum, strict first variation and linear loss | `Geometry.negative_of_max`, `Geometry.sharpness_of_max` |
| Active rank, finite maximizing sets and global linear error bounds | `Geometry.rank_dimension`, `Geometry.old_sharpness`, `Geometry.trace_sharpness` |
| Graph bound including isolated labels | `Deletion.depth_add_count`, `Deletion.depth_le_card_sub_one` |
| Simultaneous opening and an upper bound for all perturbations | `Arc.Witness.hasArc`, `Contact.Chain.upper`, `Geometry.real_exact_order` |
| Locking and component invariance | `Geometry.no_gain_iff_core_nonempty`, `Geometry.locatedCore_eq_of_connectedComponent` |
| Right limit, jump criterion and logarithmic exponent | `Geometry.trace_limit`, `Geometry.jump_iff_all_locked`, `Geometry.right_log_order` |
| Exact projection, limits of feasible velocities and perturbed realizations | `Contact.Chain.extract`, `Contact.Jet.recover`, `Geometry.compareJet` |
| Local and global coefficient minima, including existence of limits | `Geometry.localCoefficient`, `Geometry.squaredCoefficient`, `Geometry.finiteCoefficient` |
| Ordinary right expansion with jump or local plateau on the right trace | `Geometry.right_expansion` |
| Left slope, quadratic remainder and second coefficient | `Geometry.second_variation`, `Geometry.left_first`, `Geometry.left_second` |
| Double-zero case and vertex obstruction | `Geometry.left_plateau`, `Geometry.left_vertex_bound` |
| Repeated labels and the zero-spacing plateau criterion | `Geometry.zero_vertex`, `Geometry.zero_strict`, `Geometry.no_repetition` |
| Cluster minima and expansion at zero | `Geometry.cluster_sum`, `Geometry.cluster_attainment`, `Geometry.decoupling` |
| Unrestricted optimum over the full product of convex hulls | `Path.plateau` |
| Off-edge errors, branch feasibility and local comparison | `Path.faces`, `Path.length_bound`, `Path.candidate_feasible`, `Path.local_domination` |
| Global localization, exact branch and actual supremum | `Path.radical_optimal`, `Path.global_optimality`, `Path.optimum_coefficient` |
| Dimension, vertex count, interval of uniqueness and sharp coefficient for every $d\ge 2$ | `Path.all_depths` |

### Reading the hypotheses

**General model.** The sites and walls are finite. The ambient space is a finite-dimensional real inner product space. A wall is an inward inequality. The pair set covers every unordered pair and excludes loops. Taking one orientation per pair recovers the distance sum. The right expansion assumes a positive spacing, a compact baseline level, a feasible higher level and a container lying in no line. The left theorem uses `LeftData` with a compact zero level and a nonempty positive level. The collision theorem uses `ZeroData` with a compact zero level and some positive feasible spacing. For the left vertex obstruction, the extreme-point set is assumed finite.

**Normalization.** The active pair row in Lean is $2(x_i-x_j)\cdot D_ez$, and the gain parameter is squared spacing. For $u=(s+h)^2-s^2$ and $q=2^{-k}$, the ordinary leading coefficient is $(2s)^q$ times the minimum returned by `squaredCoefficient`. The admissible velocity at level $j$ is multiplied by $(2s)^{2^{j-k}}$ to get the manuscript normalization. The theorem `right_expansion` is stated directly for $F(s)-F(s+h)$ after subtracting the jump. Its proof uses no hypothesis on the existence of a Puiseux expansion or a normalized limit.

**Concrete family.** The ambient coordinate implementation is in $\mathbb R^{d+2}$. The hull contains zero and its span has dimension $d$. There are $d+2$ extreme points and $d+1$ labels. The score is half the sum over all ordered pairs. `Optimal` includes feasibility, the upper bound for every tuple at the same spacing and equality exactly on the label-permutation orbit. The positive interval length may depend on $d$. The exponent and coefficient describe the supremum over the product of the convex hulls.

**Scope.** The semialgebraic preparation, explicit Bézout bound on the number of local maxima, dimension and homology of the general components, specific examples, and square-specific asymptotic growth estimate retain paper arguments. The sharp family proves the stated exponent by direct comparison. Its separate description of each deletion round in the manuscript is not a premise of the Lean theorem. Paper I and its 25 branches use their own certificates. See the [audit](papers/polytopes/AUDIT.md) for the literature comparison.
