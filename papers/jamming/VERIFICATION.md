# Proof and verification guide · paperIII

The [English article](paperIII.pdf) and [Chinese article](paperIII-zh.pdf) use a fixed unit square and keep every disk. A fully jammed packing is an isolated tuple at positive radius. Permutations and square symmetries enter only in counting. A weak local maximum may have a continuum of feasible positions at its radius.

## Results and dependencies

All module names below have prefix `Jammed.`. [Reproduction](README.md#reproduction) gives the commands and pinned versions. The Lean files are independent of the other two papers and of the finite certificates.

| Statement in the article | Formal entry points | Scope |
|---|---|---|
| Contact criterion, weak maxima and labelled contact data | [General](General.md), [GeneralGraph](lean/Jammed/GeneralGraph.lean), [GeneralCounting](lean/Jammed/GeneralCounting.lean) | Isolation and the contact cone, fully jammed subpacking at the original positions, uniqueness with named walls, and exponential upper bounds. The projection equality for weak radii takes the union over sizes up to $n$. |
| Planar counting | [GeneralPlane](lean/Jammed/GeneralPlane.lean), [GeneralTriangles](lean/Jammed/GeneralTriangles.lean) and [graph lemmas](General.md#named-contact-graph) | Geometric ingredients only. The passage to rooted maps, the injection by face insertions and both enumerative asymptotics are proved or cited in the article. |
| The 27 sites and their joins | [TileForm](lean/Jammed/TileForm.lean), [Construction](lean/Jammed/Construction.lean), [Strict](lean/Jammed/Strict.lean) | Exact coordinates, strut and bar arguments, wall and seam constraints, size and physical normalization. The unextended proof treats the original and checkerboard arrays. |
| Independent letters and fixed-rim completeness | [Alphabet](lean/Jammed/Alphabet.lean), [AlphabetArray](lean/Jammed/AlphabetArray.lean), [Population](Population.md) | Arbitrary real centres in a fixed dodecagon, isolation, 174 letters, recovery from the point set and the factor-eight orbit estimate. This does not classify all possible square packings. |
| Closed density interval and its endpoints | [Spectrum](lean/Jammed/Spectrum.lean), [Joined](lean/Jammed/Joined.lean) | `Plane.band` gives the square-root estimate with multiplicities, `all_sizes` gives all-population limits and `joined` adds the staggered subsequences. |
| Strip geometry | [Angular](Angular.md), [Reflect](lean/Jammed/Reflect.lean), [Expanded](lean/Jammed/Expanded.lean) | The abstract stress and angular steps permit arbitrary integral strip widths. The finite realization supplies a concrete checkerboard at each parameter pair needed for the quantitative theorem. |
| Linear-size mesh | [Linear](lean/Jammed/Linear.lean), [Refinement](lean/Jammed/Refinement.lean) | `Plane.Expanded.band` and `many_radii` have no geometric assumption. The conclusion concerns each sufficiently large $n$ and a positive-length compact interval inside the open band. |
| Entropy of the checkerboard | [AlphabetEntropy](lean/Jammed/AlphabetEntropy.lean), [AlphabetOptimal](lean/Jammed/AlphabetOptimal.lean) | The coefficient limit, continuity, optimization and exact rational bracket for the base. An alternative second-moment and bounded-weight correction proof replaces the text's Stirling estimate. The sparse-frame rank obstruction is an ordinary mathematical argument. |
| Balls in cubes | [Layers](Layers.md), [Vacancy](check/Vacancy.md), [VacancyEight](lean/Jammed/VacancyEight.lean) | Staggered grids, independently deletable sites, and the second coset in dimension eight. The volume factor is a real parameter. The upper bounds from infinite-space packing theorems are external. |

The text's exponent for fully jammed configurations uses independent choices and the geometric inequality $B(S+k,r)\ge 2^F[z^k]Z(z)^M/8$. The exponent of this particular family does not assert existence of a thermodynamic limit for unrestricted $B(n)$. In the presence of movable disks, the finite enumerative bound is for **radii**.

## Checks independent of Lean

* [verify.py](check/verify.py) reads [cell.json](check/cell.json) and works in integer pairs representing $\mathbb Z[\sqrt3]$. It recovers 28 and 52 contacts in the open and full cells. The full cell has 27 points and rank 50 before walls. Reduction modulo 13 with $\sqrt3\mapsto4$ proves the lower rank bound. The three rigid motions and an extra algebraic field give the upper bound. The same program checks the two phases, seam data, admissible tip sets, small integer allocations, sample Pell grids and exact comparisons for growth constants.
* [extended.py](check/extended.py) reconstructs the faces and verifies the positive stress and full rank with walls for seven finite width sequences. Its largest instance has 1,020 points and rank 2,040. These samples cannot establish rigidity as the number of cells grows. The arbitrary-size proof uses reflection, positive stresses and conservation of angular rates. The Lean proof instead sums oriented face fluxes before using the same local angular rules.
* [draw.py](figures/draw.py) regenerates the shared vector figures. The decimal drawing coordinates only determine rendering. None of the proof checks reads the figures.

## Kernel and trust boundary

[rebuild.py](check/rebuild.py) normalizes line endings, records a source digest, constructs the dependency graph and rejects missing or cyclic imports. It invokes Lean on every module in a new directory with warnings treated as errors. The dependency search path omits previous builds of `Jammed`. [Replay.lean](check/Replay.lean) rejects project axioms, unsafe or partial declarations and proof placeholders. It imports only external dependencies into the initial environment, then replays the project through the kernel in topological order. Repeated generated equation theorems must have identical types and proof terms. Finally it traverses dependencies of every project declaration. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

This checks the formal statements with the Lean kernel and Mathlib. Identification of the formal statements with the paper, the geometric diagrams and the attribution of prior work remain separate review tasks. See the audits of [fixed walls and enumeration](refs/Fixed.md) and [periodic geometry and entropy](refs/Periodic.md).

## Rebuild record

The [first draft's public check](https://github.com/RunxuanMa/dyadic-separation/actions/runs/51974715064) covered 134 source modules. The proof tree has subsequently grown. Each row below identifies an entire normalized source tree, excluding the external toolchain and the replay driver.

| Source modules | Normalized SHA-256 | Logical constants | Theorem declarations |
|---:|:---|---:|---:|
| 134 | `c35abe9de852ba9c59a1fe928c6121658e43b4f0c564c6b16130945c5f53a45c` | 2,938 | 2,299 |
| 217 | `745d6cb209ccca9d5166cf91db6f2d3e92dff2055ae03f95822ff9a084b83519` | 4,508 | 3,434 |
