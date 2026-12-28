# Verification record

## Papers IV through VII proof dependencies

The [bilingual index](README.md) links both editions of each paper. The references below identify the underlying arguments and the scope of existing checks. Typesetting either edition runs no mathematical verification.

| Manuscript | Main inputs and scope |
|:--|:--|
| IV · [English](papers/surface/paperIV.pdf) · [中文](papers/surface/paperIV-zh.pdf) | The [boundary estimate](papers/square/SquareSurface.md), [orientation and replacement inequalities](papers/square/WallFlux.md), and [global matching](papers/square/SurfaceMatching.md) are written arguments with the finite inequalities documented [below](#defect-exchanges-and-reflected-counts). The [seven staggered families](papers/square/ResidualRows.md) and [four full-row families](papers/square/RowEndpoints.md) concern sufficiently large members. The bound is one-sided. |
| V · [English](papers/jumps/paperV.pdf) · [中文](papers/jumps/paperV-zh.pdf) | The [joint count](#square-jumps) and weighted distribution have finite-grid proofs in Lean. Section 3 presents an analytic treatment of the distribution. Sections 5–7 use Paper IV, [two peaks](papers/square/TwoPeaks.md), [phase separation](papers/square/PeakSeparation.md), [localization](papers/square/PeakLocalization.md) and [the final comparison](papers/square/InfiniteJumps.md). The [infinite sequence](#infinitely-many-populations-with-jumps) has a written proof with finite checks and a partial Lean development. |
| VI · [English](papers/paths/paperVI.pdf) · [中文](papers/paths/paperVI-zh.pdf) | The [global competition estimates](papers/paths/MovingPeak.md), [integer certificate](papers/paths/PathBound.md) and [induced rotation](papers/paths/ScoreSteps.md) yield the square-root jump lower bound on a subsequence. The [Lean supplement](papers/paths/lean/README.md) covers the score-cover lemma and implications of the analytic window input. |
| VII · [English](papers/turns/paperVII.pdf) · [中文](papers/turns/paperVII-zh.pdf) | [Proof and replay guide](papers/turns/README.md). The analytic arguments use exterior matching, contact work and finite displacements. The [row and arithmetic regressions](papers/turns/certificates/audit.py) and [opening checks](papers/turns/certificates/opening.py) use integer and rational arithmetic. No Lean claim. |

论文 IV 的尖锐一次项针对统一上界，端点唯一性结论针对指定族中充分大的成员。论文 V 的分布定理统计支撑斜率的宽度。参数 39 的一列点数给出无穷多个不同的 $n$ 满足 $J(n)>0$。后续[移动窗口证明](papers/paths/MovingPeak.md)对同一序列给出 $J(n)\gg\sqrt n$。论文 VII 证明 $V(n)\to\infty$，因而 $K(n)\to\infty$，两者均沿全部正整数成立。$J(n)$ 沿全部整数的发散性仍待解决。论文 IV 至 VII 均未声称全文已由 Lean 验证。

## Square-root turns through all populations

Paper VII, Theorems 1.1 and 1.2, treats continuous turns at inverse integers. The [wall-strip proof](papers/turns/proofs/PinnedStrip.md) handles both parities, including a possible exceptional column above a short bottom row. The [lower bound](papers/turns/proofs/ForcedStrip.md) and [finite opening](papers/turns/proofs/UniformOpening.md) are uniform on a short window. [The first profile](papers/turns/proofs/FrontCost.md) and [the two-wing argument](papers/turns/proofs/FrontStress.md) give Theorem 6.1 on cumulative losses. The two possible limiting jump parameters are necessary conditions. See the [audit and replay instructions](papers/turns/README.md) for the scope of each check.

## Many genuine jumps on one grid

See the [bilingual replay guide](papers/paths/README.md) for all commands. The [weighted path estimate](papers/paths/PathBound.md) uses integer tests at 1,890 phase vertices. It feeds into [the moving comparison](papers/paths/MovingPeak.md), which gives a square-root lower bound on the parameter 39 sequence. The estimates for arbitrary competing packings, interpolation on phase cells and passage to the limit are written proofs. The finite certificate has 9,941 strict leaves and 60 leaves using an analytic inequality. A second arithmetic implementation checks 19,601 pooled return columns.

The [score steps](papers/paths/ScoreSteps.md) use [returns.py](scripts/peak_paths/returns.py) for the return map and one-dimensional quadratures. On $.445<h<.48$ the jumps larger than $300/k$ have total size above $.29$, and continuous decrease together with jumps at most $200/k$ costs $O((\log k)/k)$. The grouping of several skipped levels into one jump uses the analytic range argument in Paper VI §6.

The [endpoint calculation](papers/paths/Endpoint.md) adds 342 crossing vertices, 16 single reflected pairs and one double pair, ten strict tests on chains, a unique four-row extremum and a sweep of the corner construction. [The low score and velocity proof](papers/paths/LowPeak.md) and the [full loss decomposition](papers/paths/WholePeak.md) distinguish score continuity at the maximum separation of the high class from the many jumps strictly below it. Section 7 of the latter uses additional integer comparisons in [the score check](scripts/check_vacancy_score.py). These arguments have no end-to-end Lean claim.

[Population counts](papers/paths/Populations.md) extends the square-root jump bound to odd exponents of the parameter 39 orbit. The [additional integer checks](scripts/peak_paths/populations.py) replay the moving construction on seven odd-$k$ grids, the initial finite differences, and sample residue counts. The density of all populations with a jump is open.

[Matching with a growing deficit](papers/paths/LatticePhases.md) is a separate analytic extension of Paper IV. It uses the same triangle and wall certificates. The three-direction estimate for lattice coordinates and the count of populations are written proofs. The [limiting phase classification](papers/paths/PhaseFrontier.md) at a fixed primitive seed uses the additional integer check [frontier.py](scripts/peak_paths/frontier.py). Neither result decides divergence through all integers.

## paperIII · Jammed equal disks

The [English manuscript](papers/jamming/paperIII.pdf) and [Chinese manuscript](papers/jamming/paperIII-zh.pdf) study isolation with all disks retained in a fixed square. The [verification guide](papers/jamming/VERIFICATION.md) records the source digests, theorem scopes and independent checks. See also the [contribution and literature audit](papers/jamming/refs/Contributions.md) and [reproduction instructions](papers/jamming/README.md#reproduction).

The [134-module check](https://github.com/RunxuanMa/dyadic-separation/actions/runs/51974715064) includes the closed-band square-root estimate. The [217-module check](https://github.com/RunxuanMa/dyadic-separation/actions/runs/51978462582) adds the linear mesh and checkerboard entropy. The extended proof tree connects these results to [the quotient count and radius sets](papers/jamming/lean/Jammed/Totals.lean), [uniform multiplicity](papers/jamming/lean/Jammed/Uniform.lean) and [movable disks](papers/jamming/lean/Jammed/MovableBand.lean). The sharper planar map bounds, the rank obstruction and the entropy theorem for arbitrary fillings of the intact frame are mathematical arguments outside the Lean proof. The separate [manuscript workflow](.github/workflows/jamming-manuscripts.yml) checks both languages and regenerates the figures and PDFs.

## Paper I

The [square manuscript](papers/square/UnitSquareDistances.pdf) and its [English supplement](papers/square/OnlineResource1.pdf) form one argument. See also the [Chinese article](papers/square/UnitSquareDistances-zh.pdf) and [Chinese supplement](papers/square/OnlineResource1-zh.pdf). The manuscript gives the optimizing coordinates, their domains and all transitions. The supplement gives the longer comparisons and explains the [finite computations](papers/square/supplement). See the [proof and reference checks](REVIEW.md) for their dependencies.

Running `bash scripts/square.sh` from the repository root performed the following checks.

| Check | Result | Meaning |
|---|---|---|
| Independent search proof reader | [12 forests and one derivative tree](verification/search.txt) | The reader checks root coverage, performs all contractions and validates every terminal predicate without access to the search sources. |
| Original finite comparisons | [Six transcript matches](verification/square.txt) | The five original programs and the additional five-site strict comparison reproduced the archived outputs. The three C++ programs used integer roots and no initial symmetry reduction. |
| C++ runtime instrumentation | [Matched again](verification/sanitize.txt) | The same six comparisons passed with undefined-behaviour instrumentation on the C++ computations. This is an implementation check. |
| Five-site tangent slabs | 8,160 endpoint lists | Both endpoints are counted on every slab. The eight ties occur at zero. |
| Eight packing limits | 502 roots, 512 splits | 954 exclusions and 60 local chart inclusions. |
| Six-site second branch | 84 roots, 4,715 splits | 3,826 exclusions and 973 local chart inclusions throughout the interval. |
| Rejection tests | Six corruptions rejected | The tests modify cover and multiplier data. |
| Contact depth | Eleven inputs | Each depth or lock follows from exact rational cone certificates at the specified configuration. |

### Independent search certificates

Run `bash scripts/check_search.sh --test` for the archived data alone. [The format and arithmetic](papers/square/search/README.md) describe the three compressed streams, the checker and the separate exporter. The six-, seven- and nine-site searches have 390,460, 4,287,090 and 3,804,308 nodes respectively, plus 29 nodes for a separate nine-site derivative proof. There are 168,644 valid root masks across all forests. A root must occur exactly once per relevant search. Every internal node must have two complete subtrees and every leaf must pass the appropriate mathematical test. The reader consumes all bytes.

The [record](verification/search.txt) is from the independent checker with undefined-behaviour instrumentation. The test suite accepts a permutation of two complete root proofs and rejects 15 corruptions, including a false localization, an invalid derivative claim and a repeated root. The separate command `bash scripts/check_search.sh --regenerate --test` also reproduced the uncompressed bytes of all three files from the original integer searches. It is possible to check the supplied proofs without this regeneration.

The proof of coverage is in Online Resource 1, §1. The analytic lemmas justify the score thresholds, endpoint extensions and the implications of inclusion in each local box. The detailed crossing isolations, Hinow comparison and the five- and eight-site calculations remain separate. The certificate directory also retains a separate polygon arithmetic check from earlier work. It is independent of both principal theorems and is excluded from the main square command.

The separate command `python3 scripts/check_atlas.py` checks each panel against the formulas up to square symmetry, compares the set of drawn contacts and tests both ends of every row, using the continuous extension at excluded endpoints. Its 70-digit calculations check the three jump sizes and the signs at both ends of each crossing bracket. At increments $10^{-14}$ and $10^{-22}$ it also checks the normalized displacement and loss at each of the 17 transitions, using the same incoming formula at both arguments. It compares the two square coefficients with the distance sums and the trapezoid coefficient with the exact perimeter formula. The same script compares the two editions of the transition table and checks their powers against the depth table in Paper II. These are regression tests. The proof uses the exact arithmetic checks above.

## Twelve-site addendum

[English proof](papers/square/TwelveSites.pdf) · [Chinese proof](papers/square/TwelveSites-zh.pdf) · [Sources](papers/square/twelve) · [Transcript](verification/twelve.txt)

The twelve-site addendum has its own proof programs and is outside the scope of `scripts/check_search.sh`. Run `bash scripts/twelve.sh` from the repository root with Python 3.10+ and a C++17 compiler with signed 128-bit integers. All proof programs are self-contained in `papers/square/twelve`. The driver compiles into a temporary directory. Adding `--sanitize` enables undefined-behaviour and floating-to-integer conversion checks. Both runs produced identical transcripts on the reference system.

| Source | Verification |
|---|---|
| `first.py` | Two strict side-word penalties after removing the zero of order two, with 93 subdivision nodes. |
| `verify_middle.py` | The critical box at the second transition, feasibility of the middle families, five root isolations and both releases at the fifth transition. |
| `jets.py` | Scalar roots, contact partials, unscaled weights, five squared-distance sum gaps and fourteen one-sided gradient bounds. Checks the competing releases and the coefficients at the second, fifth and seventh cuts. |
| `verify_tail.py` | Four implicit equations and one explicit construction, three strict convexity comparisons, root isolations, endpoint contacts and derivatives. |
| `local.cpp`, `dual.h` | Uniform secant comparisons, including the squared slide coordinates, 21 impossible omissions and a strict positive dependence at the packing limit. |
| `cover.cpp`, `bounds.h` | Global localization for the entire range from $1/3$ to $T$, with a separate check of all feasible tuples at $T$. |

The analytic proof for $0\le t\le1/3$ uses a distance potential. The later part uses 16 spacing ranges and one additional packing test. The reference run starts with 35,738 boxes, visits 2,184,864 nodes, excludes 761,787 leaves by constraints and 304,746 by weighted or unweighted bounds, and localizes 43,768 leaves. There are no unresolved leaves. The packing test starts with a zero score threshold and disables optimality-specific reductions. The program stops on a failed test. Subdivision counts may depend on floating-point proposals for nonnegative weights. Acceptance uses integers. The transcript records a replay, and the programs reconstruct the bounds directly.

Run `node scripts/test12.mjs` with Node.js 18+ for the new visualization and `node scripts/square-atlas.mjs` for two through nine sites. The twelve-site test compares 29 reference configurations, checks all 11 joins including the 5 ties, and samples 12,024 spacing and branch pairs. These numerical tests exercise the page independently of the proof.

### Twelve-site Lean inputs

Paper I proves the global classification by geometric arguments and the programs above. In [TwelveAtlas](Separation/TwelveAtlas.lean), `Atlas.complete` supplies the union of closed rows up to square symmetry and relabelling, and `Atlas.smooth` gives differentiability on open rows. `Data` contains eight isolated spacings and five scalar functions. The other three cuts and the two endpoints have explicit formulas. Formal indices start at zero. Thus $s_j$ corresponds to index $j-1$.

| Input from the addendum | Deduction in Lean |
|---|---|
| Closed rows, interior regularity and [Starts](Separation/TwelveClassification.lean) for the scalar germs, root windows and release data | Strict ordering, zero jump on the positive interior, exact selected depth and the positive minimum of the full jet program at every cut. The same argument gives the regular coefficient off the cuts. |
| Six common joins and five signed bounds on the difference of the two sums of squared distances | Invariance under the square isometries and permutations. Exactly two maximizing orbits at $s_3,s_6,s_8,s_9,s_{10}$ and one at each remaining cut. |
| [Kinks.Bounds](Separation/TwelveKinks.lean) for the seven regular joins, comprising left coordinate differentiability and fourteen intervals for coordinate gradients | The signed slopes increase at the five exchanges and decrease at $s_4,s_{11}$. Together with the four singular right limits, this identifies the exact set of nondifferentiability. |
| [Extends](Separation/TwelveAll.lean) for the five departing rows III, VI, VIII, IX and X | Their depth is zero even when they immediately lose. [Orbit invariance](Separation/TwelveOrbit.lean) extends the depth result to every labelled maximizer. |

The positive interior is $0<t<\sqrt{34}/15$. Equality in the depth bound $k\le1$ holds exactly at $s_1,s_2,s_5,s_7$. For a velocity $v$ in ordinary spacing and $\alpha=2^{-k}$, [TwelveCost](Separation/TwelveCost.lean) extracts a feasible first jet vector $v/(2t)^\alpha$ and proves that the negative derivative of the unordered score in direction $v$ attains the minimum after multiplying the raw cost by $(2t)^\alpha/2$. The inputs contain no optimal jet, deletion count or exponent.

The projections at $s_1,s_2$ use the actual site lists in [TwelveWeight](Separation/TwelveWeight.lean) and [TwelveSecond](Separation/TwelveSecond.lean). The [sixteen-word comparison](Separation/TwelveFirst.lean) uses the reduced constraints and the displayed Taylor expansion to transfer the quadratic comparison to actual scores. At $s_5$ the interval inputs are partial derivatives of the contact equations and unscaled gradient weights. At $s_7$ the narrow root enclosure and unscaled projection are supplied. Lean derives the opening speeds and coefficient intervals in [TwelveRelease](Separation/TwelveRelease.lean) and [TwelveSeventh](Separation/TwelveSeventh.lean).

Run `python3 -I scripts/check_twelve.py` to recompute the interval tests in [jets.py](papers/square/twelve/jets.py) and compare the output with the saved transcript, the two coefficient tables and the numerical Lean statements. This consistency test is separate from the Lean proofs and the global cover.

## Square jumps

The [nine-page note](papers/square/SquareJumps-zh.pdf) uses $S$ for the unordered sum. The Lean function [Square.value](Separation/SquareGrowth.lean) divides the ordered score by two. [Jump.right_limit](Separation/JumpSize.lean) identifies the right limit at an interior spacing. The following statements use the actual square constraints and require no numerical atlas, optimizer classification, or asymptotic hypothesis.

| Result | Checked statements relative to Separation.Square |
|---|---|
| For $n\ge2$ and $0<t\sqrt n\le1/100$, every optimizer opens at first order and has depth zero. Continuity also holds at zero. | [jumpCorner_open, jumpCorner_depth, jumpCorner_continuousOn](Separation/JumpCorner.lean) |
| Every feasible tuple can be matched to a strictly feasible tuple with mean displacement at most $12t$ when a strict tuple exists. | [Jump.cut](Separation/JumpCuts.lean), [Jump.representatives](Separation/JumpHall.lean), [Jump.transport](Separation/JumpSize.lean) |
| Each jump satisfies the spacing window and mean-loss bound. Any sequence of mean losses at jumps tends to zero as the population tends to infinity. | [Jump.mean_drop](Separation/JumpSize.lean), [Jump.window, Jump.uniform, Jump.vanishing, Jump.total](Separation/JumpWindow.lean) |
| Complete $k$ by $k$ grids with $k\ge10^{12}$ are isolated at spacing $1/(k-1)$ and lose to a competitor with greater spacing by at least $n^2/(2\cdot10^{11})$, where $n=k^2$. | [Even grids](Separation/JumpGrid.lean), [odd grids and JumpOdd.every_large_grid](Separation/JumpOdd.lean), [witness definition](Separation/JumpOddFamily.lean) |
| For any $r,L$ there is a single $n\ge L$ with $r$ distinct positive interior spacings each losing an isolated feasible configuration. No maximizing condition occurs in this statement. | [Stagger.populations](Separation/JumpPopulation.lean), [Stagger.grid_ok](Separation/JumpStagger.lean), [Stagger.grid_isolated](Separation/JumpStaggerRigid.lean), [Stagger.many](Separation/JumpLocal.lean) |
| Theorem 6 holds for the actual interior jump and continuous turn counts, for every sufficiently large population. | [Jump.Event](Separation/JumpWindow.lean), [Jump.Turn and Jump.count_breaks](Separation/JumpGlueSlopes.lean), [Jump.J and Jump.K](Separation/JumpCount.lean), [Jump.combined_lower_bound, Jump.local_growth, Jump.max_diverges, Jump.unbounded_or](Separation/JumpGrowth.lean) |
| At every counted spacing, each optimizer contains a contact component spanning opposite walls with at least $(\sqrt n+1)/2$ points. | [Jump.no_velocity](Separation/JumpCross.lean), [Jump.crosses_sqrt](Separation/JumpCrossSize.lean), [Jump.break_window](Separation/JumpCrossWindow.lean) |
| On an interval free of continuous downward turns, the jump count plus one is bounded below by a constant times the normalized length times $n^{1/4}$ in a dense regime. | [Jump.gap_bound and Jump.jumps_of_long_gaps](Separation/JumpGaps.lean) |
| The weighted estimate separates genuine jumps, vertical turns and finite losses in slope. | [Jump.slope_loss_bound](Separation/JumpSlopeCover.lean), [Jump.loss_barrier](Separation/JumpLoss.lean), [Jump.V, Jump.L and Jump.interval_budget](Separation/JumpBudget.lean), [Jump.weighted_lower_bound, Jump.jump_trichotomy and Jump.jumps_of_small_losses](Separation/JumpBalance.lean) |
| Under a right-trace condition after deletion, moving the nearest site toward an empty center bounds the jump by $(n-1)t^2/r$ for $r>t$. | [Jump.drop_le_peel, Jump.drop_le_remove_nearest](Separation/JumpHole.lean) |
| Surplus packing capacity forces an empty disk near the minimizer of the distance potential. | [Jump.potential_strong](Separation/JumpPotential.lean), [Jump.potential_upper](Separation/JumpPotentialUpper.lean), [Jump.swap_bound](Separation/JumpSwap.lean), [Jump.annulus_many](Separation/JumpSwapAnnulus.lean), [Jump.empty_disk](Separation/JumpSwapDisk.lean) |
| The direction count of each nonempty blocked subset of every optimizer is at least of order $\sqrt n$ at jumps bounded away from triangular saturation. | [Jump.event_blocked](Separation/JumpTriangleCapacity.lean), [Jump.Slice.hole_directions](Separation/JumpSlicePair.lean), [Jump.direction_bound and Jump.directions_grow](Separation/JumpDirections.lean), [Jump.band_directions](Separation/JumpBand.lean) |
| Every interval of a dense band has a localized counting bound with at most one unit per turn. The same subsequence with both small losses would have many jumps on every fixed subinterval. | [Jump.local_budget](Separation/JumpLocalBudget.lean), [Jump.band_exists and Jump.Band.bounded_forces_turns](Separation/JumpWindows.lean), [Jump.SmallLosses.every_window and Jump.SmallLosses.jumps_tendsto](Separation/JumpSubsequence.lean) |
| The local test can discard all turns with no supporting line on the entire band. | [Jump.tilt_cover](Separation/JumpTiltCover.lean), [Jump.support_band_exists](Separation/JumpSupport.lean), [Jump.SupportBand.jumps_tendsto](Separation/JumpSupportSequence.lean) |
| Short transfers between grid sites give a quadratic upper bound on midpoint losses above the fourth-root scale. | [JumpWeights.grid_mix](Separation/JumpMix.lean), [JumpWeights.paired_energy](Separation/JumpSymmetric.lean), [Jump.grid_lower](Separation/JumpLowerGrid.lean), [Jump.ceiling_exists](Separation/JumpCeiling.lean) |
| Supporting slope widths obey two-sided local estimates. A relative deficit of continuous width on moving intervals longer than the fourth-root scale by a diverging factor forces the jump count to diverge. | [Jump.width_cover](Separation/JumpWidth.lean), [Jump.Shape.narrow and Jump.Shape.sum_upper](Separation/JumpMassBounds.lean), [Jump.Shape.sum_lower](Separation/JumpMassLower.lean), [Jump.distribution_exists](Separation/JumpDistribution.lean), [Jump.Distribution.moving_jumps](Separation/JumpDeficit.lean) |
| A difference of centered secants controls the combined width, uniformly across point counts. Its limit is additive and comparable to length. | [Jump.Shape.four_samples](Separation/JumpSamples.lean), [Jump.scaled_comparison](Separation/JumpComparison.lean), [Jump.stable_of_shape](Separation/JumpStability.lean), [Jump.Stable.additive](Separation/JumpProfile.lean), [Jump.limit_law_exists](Separation/JumpLaw.lean) |
| The continuous contribution converges to the same limit along any subsequence with $J=o(n^{1/4})$. A discrepancy whose product with $n^{1/4}$ diverges forces $J$ to diverge. | [Jump.LimitLaw.turn_discrepancy, turn_limit and jumps_of_discrepancy](Separation/JumpLaw.lean) |
| Every finite downward turn has an advancing optimizer with an oblique contact. At $n\ge10^{22}$ every optimizer at every counted spacing has an oblique contact. | [Jump.finite_turn_oblique](Separation/JumpAxisTurn.lean), [Jump.AxisPatch.patch](Separation/JumpAxisPatch.lean), [Jump.AxisPatch.corner_count](Separation/JumpAxisExchange.lean), [Jump.break_oblique](Separation/JumpAxisOblique.lean) |

**Score of bent rows.** [The first front](papers/paths/BendingScore.md) and [the fourth-root estimate](papers/paths/SecondBend.md) use the weighted surface certificate and analytic estimates over arbitrary packings. Run `python3 -I scripts/weighted_flux/second_bend.py` to check the numerical margins and the indexing of 2,101,820,856 nearest diagonal steps by runs on two sample grids with both parities. The exact extension, limit estimates and conclusions about the right trace use the written proofs.

**Stronger analytic joint count.** [Three lattice phases](papers/paths/PhaseRigidity.md) proves a linear estimate for lattice matching. Section 8 applies it to [resonant turns](papers/paths/ResonantTurns.md) to obtain $J(n)+K(n)\gg\sqrt n$ for every sufficiently large population. The [English](papers/paths/phase-rigidity.pdf) and [Chinese](papers/paths/phase-rigidity-zh.pdf) editions prove the phase estimate for every planar lattice from local fits at a single scale. This is an analytic argument. The application also uses the [weighted surface certificate](papers/paths/WeightedCertificate.md). The Lean proof of the joint count has exponent $1/4$.

**Proof of Theorem 6.** The [finite-grid proof](papers/square/FiniteProof.md) derives [the scale](Separation/JumpCapacity.lean), [uniform approximation](Separation/JumpApprox.lean) and [midpoint curvature](Separation/JumpGrowth.lean) without a continuum limit. The energy estimate [JumpEnergy.local_bound](Separation/JumpEnergy.lean) and [finite density estimates](Separation/JumpWeights.lean) give [uniform curvature](Separation/JumpConcavity.lean). The [first maximum argument](Separation/JumpGlue.lean) and [mesh count](Separation/JumpMesh.lean) convert these estimates into the growth bound. The older [JumpTriples.many_breaks_on](Separation/JumpTriples.lean) is a conditional finite counting lemma.

**Scope.** The continuum proof on pages 5–7, the adjacent-population estimate on page 8, the asymptotic bound on page 9, the comparison after Theorem 3 and the [separate argument using a central face](papers/square/Directions.md) are analytic. The direction count is verified through the finite proof. Examples comparing three possible scalar curves in Section 8 of the Chinese proof are illustrative. No subsequence with the required local deficit has been proved to exist. The [moving comparison](papers/paths/MovingPeak.md) proves unboundedness of $J$ by another method. The [infinite sequence](papers/square/InfiniteJumps.md) uses a separate comparison near the packing limit.

**Analytic follow-up on a single jump.** The [exchange proof](papers/square/PopulationThreshold.md) sharpens the adjacent-population error to $O(\sqrt n\log n)$ on compact interior density intervals. [Section 8 of the comparison proof](papers/square/TurnTransport.md) obtains a positive increment of the combined weighted width at fixed physical spacings. Section 9 gives auxiliary continuous curves satisfying the same scalar estimates. A separate [finite criterion](papers/square/LocalJumpTest.md) uses the rank and branch theorems of Paper II to find at most $C^n$ candidate spacings and distinguish all interior jumps by two certified value samples per candidate. The precision bound is exponential in $n^2$ in bits. The small cases use the global branch comparisons in Paper I. The three notes are outside the Lean replay.

**Motion of contacts.** [Contact flow](papers/square/ContactFlow.md), [terminal windows](papers/square/TerminalWindows.md) and [contact rotation](papers/square/ContactRotation.md) are analytic arguments. The rotation test constrains all regular maximizing branches. Its Section 7 constructs feasible configurations that fail local optimality, so they cannot settle the question for global maxima. The [NumPy check](scripts/check_contact_rotation.py) compares row sums against direct small instances, evaluates contact ranks and feasible improving directions, and samples the large feasible family. Run `OPENBLAS_NUM_THREADS=1 python3 -I scripts/check_contact_rotation.py`. The numerical checks are separate from the proofs. No estimate ruling out rapid rotation for infinitely many populations is claimed.

**Global comparison and rapid rotation.** [Surface estimates](papers/square/SurfaceExchange.md) and [integral bounds](papers/square/RotationBudget.md) are analytic arguments. The bound of 141 jumps assumes the stated upper bound on the loss during rapid rotation. Section 5 of the second note exhibits smooth auxiliary functions satisfying the scalar estimates. They have no asserted geometric realization. Run `python3 -I scripts/check_surface_exchange.py` for rational interval checks of the constants and exact horizontal spacing checks on 1,121 staggered arrays. These tests do not verify the limiting arguments or determine maximizing configurations. There is no Lean claim for these notes.

**Contact chains.** [Central chains](papers/square/CentralChains.md), [exterior rotation](papers/square/ExteriorRotation.md) and [wall paths](papers/square/WallChains.md) are analytic notes. Motion along a connected chain requires the stated connectivity assumptions. A change of contacts, a switch between equal scores and a jump of the optimum have separate roles. Run `python3 -I scripts/check_central_chains.py` after the surface checks. The script verifies constant margins with rational intervals, tests four feasible zigzags and checks finite projection and energy identities. It does not solve for global maximizers or verify the asymptotic proofs. No Lean results were added.

**Central motion and angular rates.** The [disk area estimate](papers/square/HoleRate.md), [radial motion](papers/square/RadialMotion.md), [transport formula](papers/square/HoleTransport.md), [angular growth](papers/square/AngularGrowth.md), [switch costs](papers/square/SwitchLocalization.md), [velocity inequality](papers/square/VelocityGap.md) and [projection estimate](papers/square/ProjectionGap.md) are analytic proofs outside the Lean replay. Run `python3 -I scripts/check_projection_gap.py` after the surface checks. It computes rational lower sums for two integrals on a $256\times256$ grid, with cell error bounds, and checks the numerical margins. It leaves the geometric and asymptotic arguments to the proofs. The angular growth conclusion requires a bound on switching and permits singular endpoint velocities. The motion criteria in these notes are sufficient conditions. The separate [Pell construction](#infinitely-many-populations-with-jumps) proves that infinitely many populations admit a jump. The [count at a single population](papers/paths/WholePeak.md) uses a separate argument.

### Static certificates and moving fronts

Run the following from the repository root with standard Python 3 and assertions enabled.

~~~sh
python3 -I scripts/check_mirror_competitors.py
python3 -I scripts/check_resonant_rows.py
python3 -I scripts/check_moving_front.py
python3 -I scripts/check_front_examples.py
~~~

* [Mirror and deletion certificates](papers/square/MirrorCompetitors.md) use geometric exclusions proved in the note and integer box subdivision on all remaining strict competitors. The jump lower bounds are 0.075, 0.035 and 0.115.
* [Resonant cores](papers/square/ResonantCores.md), [phases](papers/square/RowPhase.md), [zigzags](papers/square/ZigzagTest.md) and [independent bends](papers/square/BentRows.md) have rational constant checks and finite tests. The arguments for large arrays and the [two-gap rigidity bound](papers/square/TwoStep.md) are analytic.
* [Moving fronts](papers/square/MovingFront.md) use a cyclic growth rule. The script checks 1978 instances, four Pell samples and uniform rational bounds in Section 5. The combinatorial and gradient arguments are in the proof.
* [Finite constructions](papers/square/FrontExamples.md) have a separate, self-contained integer check of all 28 configurations. The first set for each size is compared with a stored decimal from the linked table. The second is compared with the analytic straight array. Export either set with the commands in the note.

The [capacity comparison](papers/square/StaticCapacity.md) uses the surface estimates. These results are outside the Lean replay.

## Vacancies and unequal rows

~~~sh
python3 -I scripts/check_diagonal_wave.py
python3 -I scripts/check_row_population.py
python3 -I scripts/check_wave_examples.py
python3 -I scripts/check_wave_examples.py --points 3402 > points3402.txt
~~~

The [diagonal displacement test](papers/square/DiagonalWave.md) uses integer comparisons in the quadratic field to check 20,088 reduced cases. The finite amplitude tests after eight iterations and the 188 exact rank tests supplement the general proofs. The second script checks the seeds in the [counting theorem](papers/square/RowPopulation.md), a finite sample of populations, and finite endpoint and wall counts for the [front](papers/square/FrontLock.md) and [mixed row](papers/square/MixedRows.md) arguments. The geometry, asymptotic estimates and [vacancy theorem](papers/square/Vacancy.md) are proved analytically. No Lean changes are required to run the scripts.

The [nine examples](papers/square/WaveExamples.md) have integer checks of the boundaries, separations and distance-sum improvements. The reference distances are stored decimals from the linked table. The last command writes a common denominator followed by one integer numerator pair per point. Replace 3402 with any population listed in the note.

## Contacts that skip levels in both directions

~~~sh
python3 -I scripts/check_cross_fold.py
python3 -I scripts/check_cross_nodes.py
~~~

Both programs use the Python standard library. The first is the finite part of the proof in [CrossFold](papers/square/CrossFold.md), Section 4. It checks leading signs and degrees for 288 representative coefficients in a Laurent polynomial calculation over the rational numbers with the square root of three adjoined. The argument reducing every sufficiently large case to these checks is analytic.

The second evaluates those weights at four finite sizes and adds the forces directly at each site. It checks both components exactly. It uses the rational moving fronts in [check_front_examples.py](scripts/check_front_examples.py), verifies separation and bounds the distance-sum differences by direct integer square roots over 6,129,772 pairs. The gain lower bounds are 4, 114, 219 and 334.

The [corner deletion](papers/square/CrossDomain.md), [score transfer](papers/square/CrossExchange.md), [boundary strip](papers/square/LatticeBoundary.md) and [geometric median](papers/square/CrossScore.md) arguments are analytic. The new proofs are outside the Lean replay.

## Central cavities and endpoint tests

~~~sh
python3 -I scripts/check_central_room.py
python3 -I scripts/check_hollow_core.py
python3 -I scripts/check_median_gain.py
python3 -I scripts/check_two_waves.py
~~~

These checks use the Python standard library. The first checks [the 27-site cell](papers/square/CentralRoom.md) over the rationals with the square root of three adjoined. It verifies the contacts, face partition, equilibrium, side constraints, ranks and spacing margins. Rigidity for arbitrarily many cells uses the proof of gluing in Section 3.

The second verifies [the central deletion](papers/square/HollowCore.md) on 284 sites, checks the signs of the equilibrium weights and enumerates the possible chordless convex faces of the folded array. The third certifies numerical inequalities in [the median test](papers/square/MedianGain.md), [the nonagon estimate](papers/square/Nonagon.md) and [the rectangle integral](papers/square/MedianRectangles.md) using fractions.

The last checks two [continued fronts](papers/square/TwoWaves.md) at finite sizes. It bounds old coordinates over the same quadratic field, tests every new pair with integer arithmetic and encloses the two distance sums after rounding. It also checks a modification that removes the upper right site and four central sites, then places one free site in the central hole.

The asymptotic comparisons, [distance bound](papers/square/DistanceDefect.md) and [central face alternatives](papers/square/HoleRigidity.md) use analytic proofs. These additions are outside the Lean replay.

## Midpoint and remaining candidates

Run the [midpoint certificate](scripts/check_midpoint.cpp) with a C++17 compiler supporting signed 128-bit integers and assertions enabled. Run the other checks with standard Python 3.9 or later.

~~~
g++ -std=c++17 -O3 -Wall -Wextra scripts/check_midpoint.cpp -o /tmp/check-midpoint
/tmp/check-midpoint
python3 -I scripts/check_diagonal_wave.py
python3 -I scripts/check_residual_rows.py
python3 -I scripts/check_row_population.py
~~~

The first program encloses every solution of the [midpoint equation](papers/square/MidpointTransition.md) on the 768-row grid. It compares integers to certify a contraction factor below $0.68$ and the area interval $[8215993768,8249090796]/58982400000$. The floating square root supplies an initial guess corrected by integer comparisons. The last three commands check the original 34 exceptions, the [second arithmetic test](papers/square/ResidualRows.md) leaving seven checkerboard sequences, and the [revised population count](papers/square/RowPopulation.md). Each sequence can have infinitely many members.

The passage to discrete optima, the [analytic area bound](papers/square/HoleObstruction.md), the [wall tests](papers/square/EndpointObstruction.md), the [face estimates](papers/square/TraceClasses.md), the [nonperiodic degree bounds](papers/square/GrainBoundary.md) and the deformation and isolation estimates are mathematical arguments. The scripts check their stated finite subcalculations. No Lean proof of these additions or of eventual continuity is claimed.

## Defect exchanges and reflected counts

Run the following commands from the repository root with Python 3.9 or later.

~~~
python3 -I scripts/check_residual_rows.py
python3 -I scripts/check_row_population.py
python3 -I scripts/check_boundary_exchange.py
~~~

The [boundary exchange check](scripts/check_boundary_exchange.py) uses integer and rational arithmetic. It checks the local inequalities, including the strict clearance from the outside row, and 330 parity, reflection, area and phase cases drawn from the seven families. It constructs the three [480-site configurations](papers/square/ExposedSeam.md), checks all 114,960 original and all 114,960 modified squared distances, bounds both distance sums by integer square roots and checks the dilation against the walls. The final distances and score scale by exactly the same rational factor. The two score improvement lower bounds in units of $10^{-9}$ are 1,058,653,951 and 1,059,396,121.

The [critical-band estimate](papers/square/DefectExchange.md), [exposed chains](papers/square/ExposedSeam.md), [edge isolation](papers/square/ResidualModes.md), [strip comparison](papers/square/CheckerComparison.md), [reflected capacity](papers/square/ReflectedCapacity.md), [score bounds](papers/square/CheckerScore.md) and [boundary reduction](papers/square/BoundaryReduction.md) use analytic proofs. The finite samples check identities and examples. These additions have no Lean replay.

The [half-plane and corner theorem](papers/square/WallFlux.md) uses three interval inequalities. Run the [integer checker](scripts/check_wall_flux.cpp) with assertions enabled and a compiler supporting signed 128-bit integers and arithmetic right shift.

~~~
clang++ -std=c++17 -O3 scripts/check_wall_flux.cpp -o wall
./wall
~~~

The two wall checks cover 10,949 and 526 boxes, the bottom-wall phase check 66,913 and the triangle check 22,368. Section 7 explains the derivative tests at equality, the angular interpolation and the three-parameter cover. The geometric deduction from the inequalities and the use of the earlier boundary reduction are written proofs. This check does not decide the packing limit or compare arbitrary competitors with unbounded shortfall.

For [the square packing bound](papers/square/SquareSurface.md) the same command also checks a second set of coefficients on 36,957 and 686 wall boxes and 47,120 triangle boxes. This second argument uses the two wall estimates and the interior estimate. Only the first set is used for the boundary phase inequality. The spatial interpolation, area estimate and common orientation argument are analytic.

The [matching theorem and packing endpoints](papers/square/SurfaceMatching.md) use both sets through the preceding results. The remaining steps are analytic. The reflection used for matching moves sites within depth $1/4$ and permits short edges. The count estimate for the earlier separation-preserving reflection is not needed.

The [full row endpoints](papers/square/RowEndpoints.md) use the matching theorem and the two-gap estimate. The signed summation and the treatment of the first and last rows are analytic. The final strict comparison is $13^2<192$. The conclusion for witnesses uses the classification and both arithmetic lists in [the population bound](papers/square/RowPopulation.md).

Run `python3 -I scripts/check_vacancy_phase.py` for the [one-vacancy spacing bounds](papers/square/VacancyPhase.md). This checks the limiting constants with rational arithmetic, the phase intervals in 20 Pell samples and every phase in the first two samples. The estimates for arbitrary displacements and the limiting argument are analytic. The test makes no score comparison.

Run `python3 -I scripts/check_vacancy_score.py` for [the score comparison with one missing site](papers/square/VacancyScore.md). The code uses exact integer square roots, integer cosine enclosures and rational estimates of the Fourier coefficients. It bounds the drop from the center of the periodic primitive by $0.030$. The passage from the discrete scores to the primitive is analytic. This comparison requires the matching specified in the theorem.

The [macroscopic location and conditional reduction](papers/square/VacancyLocation.md) use an analytic argument. No program verifies the one-vacancy hypothesis.

Run `python3 -I scripts/check_vacancy_degrees.py` for the two triangle inequalities in [the degree bounds](papers/square/VacancyDegrees.md). The integer interval check visits 205, 2123, 179 and 61 boxes by number of long sides. The exact area sum and the transport argument are analytic.

Run `python3 -I scripts/check_two_peaks.py` for the [two spacing peaks](papers/square/TwoPeaks.md). The first part checks the strict constant comparisons by rational bounds. The second reproduces the finite two-length construction numerically on seven Pell samples. Existence of the exact solution uses the implicit function theorem. The score bounds use the same primitive as the single-vacancy comparison.

The same rational bounds include the last strict inequality in [the four-atom gap test](papers/square/PeakSeparation.md). The two limiting arguments are analytic.

## Infinitely many populations with jumps

The [main proof](papers/square/InfiniteJumps.md) concerns the full population $(M+1)(k+1)/2$ with $M+k\sqrt3=(3+4\sqrt3)(2+\sqrt3)^{2j}$. It gives a lower bound $1/(100k)$ for a genuine interior jump for all sufficiently large $j$. It supplies no effective starting index. The proof is mathematical and includes computer-assisted inequalities.

Read the following parts in order.

1. [Wall and triangle inequalities](papers/square/WallFlux.md), including the recovery of the four kinds of unbounded domains. [Square boundary term](papers/square/SquareSurface.md) uses the second set of coefficients. [Matching](papers/square/SurfaceMatching.md), Sections 1–4, uses the periodic displacement estimate from [BoundaryReduction](papers/square/BoundaryReduction.md), Section 2.
2. [Two spacing peaks](papers/square/TwoPeaks.md) uses the projection and sampling estimates from [ResidualModes](papers/square/ResidualModes.md), Sections 3–5, and the discrete primitive in [VacancyScore](papers/square/VacancyScore.md), Section 2. The latter section supplies a Fourier estimate that also applies at full population. The explicit bounds 6.4 and 1.4 use the numerical enclosures for the primitive. Section 3 of the main proof gives an alternative using only its negative minimum.
3. [Four-atom gap](papers/square/PeakSeparation.md) and [localization on the finite grid](papers/square/PeakLocalization.md) allow arbitrarily small strict gains in separation. The second argument includes the cases in which a window can meet two atoms at its endpoints.
4. [Right-limit comparison](papers/square/InfiniteJumps.md) uses the first moment about four integer indices, then a horizontal second difference of the score primitive. The last comparison is against all strictly feasible competitors. No one-vacancy rigidity statement is assumed.

Run the following commands at the repository root, keeping all assertions enabled.

~~~sh
clang++ -std=c++17 -O3 scripts/check_wall_flux.cpp -o wall
./wall
python3 -I scripts/check_vacancy_score.py
python3 -I scripts/check_two_peaks.py
python3 -I scripts/check_peak_shifts.py
~~~

The last script checks the three rows of the horizontal-shift table exactly, by rational inequalities on the four vertices of each trapezoid. The three weighted sums are $380,421,419$. The step from the interval checks to statements about all large populations uses analytic arguments. The complete proof is outside the Lean replay.

### Lean extension for the infinite sequence

The [orbit](papers/square/lean/Orbit.lean) proves the closed form, norm, parity, Bézout identities and strict growth of the population. The [cut estimates](papers/square/lean/Cuts.lean) certify the horizontal step ratio for $j\ge3$ and handle the integer errors in choosing the initial phase. This index applies only to the ratio estimate.

The [integer phases](papers/square/lean/Phase.lean) and [choice lemma](papers/square/lean/Shifts.lean) prove the last shift comparison from a one-sided curvature bound. They use $8q+\text{error}\le 2.202$, require no bound on the first difference and keep the offset $-1$ in reflected indices.

The [two peaks](papers/square/lean/Peaks.lean) include the exact constants, the integral four-window inequality, the gap between the peaks and the final contraction inequality of `PeakSeparation`. The [equality theorem](papers/square/lean/Atoms.lean) proves the four-atom classification for a right-continuous lifted profile. It uses the density of the subgroup generated by $1$ and $z$ and an explicit level-crossing argument. The passage from a sequence of packings to such a profile is a separate analytic step.

The [finite interior witness](papers/square/RoomWitness.md) uses a split sawtooth on the complete grid. [SquareWitness](papers/square/lean/SquareWitness.lean) gives a unit-square packing at squared separation parameter $11$ for each $j\ge 3$, hence room at every parameter in $[0,11)$. [RightTrace](papers/square/lean/RightTrace.lean) proves the pointwise competitor criterion for the original optimum and the deduction of infinitude from eventual interiority and the exclusion of all challengers. The competitor exclusion is a hypothesis in this deduction.

The [finite four-wave proof](papers/square/FiniteFour.md) solves both edge equations by a scalar intermediate value argument. [FourPack](papers/square/lean/FourPack.lean) gives an exact pair attaining the common spacing and a strictly better-spaced packing. [Comparison](papers/square/lean/Comparison.lean) derives a genuine event and infinitude subject to `WeightBound` and `PairBound`, two estimates on the actual scores. Neither estimate is discharged in that module. The kernel check covers conditional theorems with their hypotheses.

[TaylorScore](papers/square/lean/TaylorScore.lean) controls the first variation error uniformly at the scale of the four waves. [ScoreReduction](papers/square/lean/ScoreReduction.lean) reduces the two estimates to bounds involving the linearized score. [Rect](papers/square/lean/Rect.lean) and [RectScore](papers/square/lean/RectScore.lean) unfold the two reflected layers into an exact rectangular sum, including boundary multiplicities.

[Boundary](papers/square/lean/Boundary.lean) and [Mixed](papers/square/lean/Mixed.lean) give the exact decomposition of the horizontal second difference. [Sparse](papers/square/lean/Sparse.lean) bounds the correction by counting its two possible targets. [Variation](papers/square/lean/Variation.lean), [WaveLine](papers/square/lean/WaveLine.lean), [Rotation](papers/square/lean/Rotation.lean) and [Oscillation](papers/square/lean/Oscillation.lean) prove a uniform row bound by finite sums and an explicit small rotation. [BorderError](papers/square/lean/BorderError.lean) bounds the combined remainder outside the target corners by $10^{-10}$ times the population for both dimensions at least $10^{55}$ and phases clear of the walls.

The [finite curvature proof](papers/square/FiniteCurvature.md) uses supporting lines for the Euclidean norm to bound each parity sum, then evaluates the signed contribution from all sixteen target corners. [Curvature](papers/square/lean/Curvature.lean) proves `weightBound` for the original nonlinear scores. Its theorem `infinite_of_pairs` still assumes the estimate for arbitrary strictly better-spaced competitors.

[Residues](papers/square/lean/Residues.lean), [Density](papers/square/lean/Density.lean) and [DualScore](papers/square/lean/DualScore.lean) prove an exact signed expansion of the first variation for any odd periodic profile. [Fiber](papers/square/lean/Fiber.lean) and [Uniform](papers/square/lean/Uniform.lean) bound the unit increment and the horizontal second difference including at the walls. [PhaseCover](papers/square/lean/PhaseCover.lean) and [Minimum](papers/square/lean/Minimum.lean) establish sublinear oscillation relative to the period, and find a pair in the required phase arc within bounded cost of the minimum.

[The discrete minimum argument](papers/square/FiniteMinimum.md) uses [WallJump](papers/square/lean/WallJump.lean), [SlopeSum](papers/square/lean/SlopeSum.lean) and [Flat](papers/square/lean/Flat.lean) to keep near-minimizers away from all fixed wall strips. [Clusters](papers/square/lean/Clusters.lean) compares two nearby trials using a first-moment bound. [Restoration](papers/square/lean/Restoration.lean) controls the change of first variation under restoration of wall normals. The remaining hypothesis of `infinite_of_matched` requires matching and localization of strict competitors.

[Lifts](papers/square/lean/Lifts.lean) and [Coordinates](papers/square/lean/Coordinates.lean) construct an odd periodic profile from every labeling. [Order](papers/square/lean/Order.lean) and [Physical](papers/square/lean/Physical.lean) derive strict inequalities on every oblique edge and each horizontal edge clear of its specified wall exceptions. [Challenger](papers/square/lean/Challenger.lean) and [ProfileBounds](papers/square/lean/ProfileBounds.lean) center these equations at the trial parameters and bound the signed increments.

[Depth](papers/square/lean/Depth.lean) proves divergence of the negative minimum using the slope drop at walls. [Probe](papers/square/lean/Probe.lean) and [Mix](papers/square/lean/Mix.lean) control the distribution of the conjugate phase against slowly varying weights. The tests include [the cost above the minimum](papers/square/lean/CostMix.lean) and [arbitrary intervals](papers/square/lean/Segments.lean).

The [finite binary-window proof](papers/square/FiniteBinary.md) uses [WindowVariation](papers/square/lean/WindowVariation.lean), [Mask](papers/square/lean/Mask.lean) and [RowMean](papers/square/lean/RowMean.lean) to bound the negative parts of the horizontal and oblique windows in mean. [WindowLower](papers/square/lean/WindowLower.lean) and [Contraction](papers/square/lean/Contraction.lean) control the negative penalty. With [MeanLoss](papers/square/lean/MeanLoss.lean), [Binary](papers/square/lean/Binary.lean) proves vanishing total negative density for challengers and asymptotically binary window masses for challengers with bounded expense.

[ModMass](papers/square/lean/ModMass.lean) and [ModShift](papers/square/lean/ModShift.lean) propagate the modulo-amplitude estimate to every shift. [Envelope](papers/square/lean/Envelope.lean), [Stairs](papers/square/lean/Stairs.lean) and [Rounding](papers/square/lean/Rounding.lean) construct a monotone integer approximation with four levels per period. [GapBound](papers/square/lean/GapBound.lean) proves the macroscopic gap bounds directly on the grid. The error at this stage may still grow with the period.

The [finite contraction at the scale of the error](papers/square/FiniteFeedback.md) uses [Scale](papers/square/lean/Scale.lean) and [StrictScale](papers/square/lean/StrictScale.lean) to bound the residual in the plateau interiors and prove positivity of its normalization. [LowMean](papers/square/lean/LowMean.lean), [Feedback](papers/square/lean/Feedback.lean), [CoreLink](papers/square/lean/CoreLink.lean) and [Transfer](papers/square/lean/Transfer.lean) quantify the four-window argument on a clipped profile. [GapForced](papers/square/lean/GapForced.lean) proves that strict improvement requires a positive discrepancy relative to this normalization.

[FiveSample](papers/square/lean/FiveSample.lean) through [TailPoint](papers/square/lean/TailPoint.lean) control cumulative mass near the cuts. [SpikeMass](papers/square/lean/SpikeMass.lean) forces concentration in negative windows. [SpikeUpper](papers/square/lean/SpikeUpper.lean), [DeepCut](papers/square/lean/DeepCut.lean) and [NearGap](papers/square/lean/NearGap.lean) bound the error times the period and force a near-horizontal pair of cuts. [ExactGaps](papers/square/lean/ExactGaps.lean) gives a uniform constant for all these estimates.

With dependencies resolved, run the following in the project root.

~~~sh
lake build Separation.JumpCount
lake env python3 -I scripts/check_infinite_lean.py
~~~

The [driver](scripts/check_infinite_lean.py) compiles all extension sources into an isolated directory, treating warnings as errors. [Kernel replay](scripts/ReplayInfinite.lean) then checks their declarations against the imported libraries and traverses the transitive axiom dependencies. The permitted set consists of `propext`, `Classical.choice` and `Quot.sound`. This check is separate from the Paper II replay.

## Square fourth roots

The [fourth-root extension](papers/fourth-root/) has its own Lean root and audit. Its counts are separate from the main Paper II build. Run `bash scripts/fourth.sh` to check the source manifest, pinned inputs and integer certificates. Run `bash scripts/fourth.sh --kernel` for the Lean rebuild and replay as well.

| Scope | Evidence |
|---|---|
| Unit-square right limit, global criterion and necessary conditions | [Criterion](papers/fourth-root/Separation/FourthSquare.lean), [rank](papers/fourth-root/Separation/FourthRank.lean), [contact count](papers/fourth-root/Separation/FourthCount.lean) |
| Local fourth roots, exact coefficients and exclusions | [Local limit theorem](papers/fourth-root/Separation/FourthLocal.lean), [16 sites](papers/fourth-root/Separation/Fourth16Projection.lean), [19 sites](papers/fourth-root/Separation/Fourth19Coeff.lean), [competitors](papers/fourth-root/Separation/FourthExclusion.lean), [10-site flex](papers/fourth-root/Separation/Fourth10Exclusion.lean) |
| Lean 4.24.0 | 34 extension modules and 53 pinned imports plus the root, [20 selected declarations](papers/fourth-root/logs/allaxioms.log) and [kernel replay of 2,470 logical declarations](papers/fourth-root/logs/kernel.log) |
| Directions in multiples of 30 degrees | [Python integer checker](papers/fourth-root/certificates/NextAngles.py) and [2,121 cases](papers/fourth-root/logs/next.log) for the indicated stress component above the spacing threshold in the report |

The [report](papers/fourth-root/SquareFourthLean.pdf) gives the geometric reduction for the angle check, the spanning-tree construction and the relocation bound as written arguments. [FourthTree](papers/fourth-root/Separation/FourthTree.lean) verifies the arithmetic implication of the tree estimate. The local examples do not establish a fourth root of the unrestricted global envelope.

## Paper II

The development has 271 Lean modules under [Separation](Separation), with 454 declarations selected in [Audit.lean](Audit.lean). The [replay log](verification/lean.txt) records the results. Follow the [build instructions](README.md#checking-the-lean-proofs) to reproduce the checks.

### Clean build

The [first clean run](https://github.com/RunxuanMa/dyadic-separation/actions/runs/51748678555) passed on commit [ecc9d2a](https://github.com/RunxuanMa/dyadic-separation/commit/ecc9d2a32df3dd6e5c95e1fe4d325290ab116303), including the audit of 217 declarations and kernel replay of 2,223 logical constants.

The [workflow](.github/workflows/lean.yml) runs on pushes to main or a Lean verification branch, on pull requests and on manual dispatch. [Run history](https://github.com/RunxuanMa/dyadic-separation/actions/workflows/lean.yml) shows the result for each tested commit. It checks out the source without persisted credentials and rejects an existing Lake build directory or project object files. The Linux Lean 4.24.0 release is checked by SHA-256. Mathlib v4.24.0 must resolve to `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. Its external compiled dependencies are obtained with the Mathlib cache tool. The workflow neither restores nor publishes a cache of project objects.

The [build script](scripts/recheck.sh) also runs locally with Lean and the matching external packages on `LEAN_PATH`. It excludes project object paths and builds the 271 modules and root in a new temporary directory with warnings as errors. It checks for proof placeholders and compares the names, order and axiom dependencies of the audited declarations. With `--kernel`, it replays these same objects before removing the temporary directory. The live index check compares the actual declarations with the proof index, verifies the kernel counts against the saved record and checks the axiom union. An archived log alone cannot satisfy this workflow.

### Kernel replay

[KernelReplay.lean](scripts/KernelReplay.lean) reads the project object files as data and builds a fresh environment from the external imports. It rejects project imports in that environment, duplicate names, new axioms, placeholders, partial definitions and unsafe declarations. The one explicit exclusion is the compiler-generated executable helper `Separation.Deletion.iterate._unsafe_rec`. Its logical definition `Separation.Deletion.iterate` is included. Lean's `Environment.replay` checks the declarations and compares generated constructors and recursors with their stored versions. A final pass traverses the dependencies of every reconstructed logical constant with Lean's axiom collector. The [kernel log](verification/kernel.txt) reports 4,103 logical constants, including 3,025 theorem declarations. These counts include generated declarations. Their axiom union is exactly `propext`, `Classical.choice` and `Quot.sound`.

### Theorem map

The [numbered index](papers/polytopes/AUDIT.md#numbered-results-in-sections-15) maps all 17 numbered propositions, theorems, lemmas and corollaries to their proofs. The command `python3 scripts/check_paper_ii.py` checks the order of the results in the TeX source, the index references and the identities of the audited declarations in the transcript. The check does not compare mathematical meanings.

Names below are relative to `Separation`. The two main conclusions appear together in [EnvelopeFormula.lean](Separation/EnvelopeFormula.lean).

| Claim | Lean statements |
|---|---|
| Feasible interval, monotonicity, upper semicontinuity, left continuity and continuity at zero | `Geometry.feasible_interval`, `Geometry.upper_semicontinuous`, `Geometry.left_continuous`, `Geometry.zero_continuous` |
| Both values and solution correspondences, including strict superlevel closure, in the ordered field | `Field.score_graph`, `Field.trace`, `Field.four_graphs`, `Field.local_graph` |
| Doubled Cauchy index, Sturm–Tarski formula and uniform sign tests | `Signs.reciprocity`, `Signs.sturm_tarski`, `Signs.indexTest`, `Signs.queryTest`, `Signs.all_patterns` |
| Projection and quantifier elimination, including both values and three solution families | `Field.project_real`, `Field.project`, `Field.eliminate`, `Field.semialgebraic_graphs` |
| One-dimensional finiteness and analytic selections | `Field.Formula.partition`, `Field.Graph.continuity`, `Field.enumerate`, `Field.Graph.nash`, `Field.Graph.nash_block` |
| Common finite exceptions, envelope on all feasible positive fibres and active sets | `Field.value_nash`, `Field.envelope_partition`, `Field.Graph.active_partition` |
| Analytic centring, edge rescaling, bounded root and multiplicity descent | `Ramification.Good.centre`, `Ramification.face_data`, `Ramification.bounded_zoom`, `Ramification.Good.lim`, `Ramification.drop`, `Ramification.analytic_polynomial` |
| Convergent one-sided expansions for both values | `Field.Graph.puiseux`, `Field.value_puiseux` |
| Algebraic coefficients, tests at transcendental inputs and algebraic specialization | `Ground.overK_best`, `Ground.OverK.analytic`, `Ground.algebraic_partition`, `Ground.OverK.coefficient`, `Ground.packing_end`, `Ground.value_specialization` |
| Regular real roots of square quadratic systems | `Quadratic.generic_bound`, `Quadratic.persists_distinct`, `Quadratic.real_bezout` |
| Explicit bound for the entire set of weak local maxima | `Geometry.regular_subsystem`, `Geometry.local_maxima_count` |
| Vertex or strictly decreasing, strictly convex score on a smooth piece with fixed active sets | `Geometry.branch_curvature`, `Geometry.vertex_of_slack`, `Geometry.branch_shape`, `Geometry.strict_decrease` |
| Sparse stresses, alternative, fixed support and count of levels | `Geometry.sparse_stress`, `Geometry.stress_iff`, `Geometry.support_unique`, `Geometry.stress_count` |
| Relative balls, fixed labels and span at every radius | `Geometry.relative_ball`, `Geometry.fixed_iff`, `Geometry.component_dimension`, `Geometry.closure_of_relative_interior` |
| Local dimension by projections and full dimension exactly on the trace | `Geometry.projection_dimension`, `Geometry.trace_full_dimension` |
| Uniform margin for the components meeting strict superlevels | `Geometry.peak_in_obstruction`, `Geometry.uniform_survival`, `Geometry.component_cokernel` |
| Paths by radial descent, length bound and finiteness of connected components | `Descent.timed_join`, `Geometry.local_length`, `Descent.join`, `Geometry.inward_secant`, `Geometry.local_join`, `Geometry.paths_in_piece`, `Geometry.component_open`, `Geometry.finite_components` |
| Point chains modulo endpoint boundaries, naturality and cokernel at ordinary spacing | `Singular.boundary_kernel`, `Singular.natural`, `Singular.cokernel`, `Geometry.homology_cokernel` |
| Rigidity bound and equality of the level with its trace in the cube | `Cube.cube_bound`, `Cube.full_trace` |
| Forward velocity program and quadratic right error | `Geometry.finite_right_slope`, `Geometry.regular_right` |
| Duality and the two multiplier endpoints | `finite_dual`, `active_dual`, `Geometry.least_multiplier`, `Geometry.greatest_multiplier` |
| Slope comparison under affine symmetries | `Geometry.multiplier_range`, `Geometry.inequivalent_optimizers` |
| Parity, analytic extension and rank obstruction at a fractional leading loss | `Geometry.crossing_parity`, `Geometry.analytic_continuation`, `Geometry.rank_loss` |
| Square loss slope at zero for $n\ge200$, with bounds $n^2\sqrt n/4800$ and $2n^2\sqrt n$ | `Square.cost_lower`, `Square.mass_lower`, `Square.grid_launch`, `Square.growth` |
| Three points in the rational trapezoid, exact plateau, unique global orbit just above one and error at most $4\sqrt h$ | `Trapezoid.initial_value`, `Trapezoid.global_optimum`, `Trapezoid.quartic_error` |
| Exact finite wall description from the vertices | `Path.cut_ray`, `Path.cut_span`, `Path.wall_exists` |
| Surviving contact prefix and depth of the very same polytope | `Path.deletion_prefix`, `Path.exact_rounds`, `Path.realized_depth` |
| Every convergent selection of right optimizers has the least trace depth and two-sided displacement bounds | `Geometry.optimizer_scale` |
| Characterization of every depth by the surviving stress supports and a square-root equivalence | `Geometry.residual_alternative`, `Geometry.depth_by_stresses`, `Geometry.square_root_test` |
| Weak local maximum, strict first variation and linear loss | `Geometry.sharp_iff`, `Geometry.negative_of_max`, `Geometry.sharpness_of_max` |
| Active rank, finite maximizing sets and global linear error bounds | `Geometry.rank_dimension`, `Geometry.old_sharpness`, `Geometry.trace_sharpness` |
| Graph bound including isolated labels | `Deletion.depth_add_count`, `Deletion.depth_le_card_sub_one` |
| Simultaneous opening and an upper bound for all perturbations | `Arc.Witness.hasArc`, `Contact.Chain.upper`, `Geometry.real_exact_order` |
| Attainment and two-sided ball estimates in ordinary spacing | `Geometry.opening_max`, `Geometry.ordinary_opening` |
| Locking and component invariance | `Geometry.no_gain_iff_core_nonempty`, `Geometry.locatedCore_eq_of_connectedComponent` |
| Right limit, jump criterion and logarithmic exponent | `Geometry.trace_zero`, `Geometry.right_trace_value`, `Geometry.jump_iff_all_locked`, `Geometry.right_log_order` |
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
| Algebraic starts and signed-root recovery | `Square.six_endpoint`, `Square.simple`, `Square.chart_start`, `Square.chart_readout` |
| Chart regularity and joint orders | `Square.linear_differentiable`, `Square.regular_motion`, `Square.root_motion`, `Square.root_row_order`, `Square.linear_row_order` |
| Post-jump score and depth of a winning branch | `Square.branch_analysis`, `Square.branch_depth`, `Square.root_loss`, `Square.linear_loss`, `Square.atlas_depth`, `Square.depth_le_one` |
| Twelve-site transitions, no jumps and singular set | `Square.Twelve.counts`, `Square.Twelve.transition`, `Square.Twelve.no_jump`, `Square.Twelve.singular_iff` |
| Twelve-site jet minimization and depth on every maximizing orbit | `Square.Twelve.classify`, `Square.Twelve.root_bounds`, `Square.Twelve.depth_le_one`, `Square.Twelve.all_optima` |
| Three reduced coefficient programs, including exact six-site weights | `WorkedJets.five_min`, `WorkedJets.six_geometry`, `WorkedJets.six_projection`, `WorkedJets.six_weights`, `WorkedJets.six_min`, `WorkedJets.trapezoid_min` |

### Reading the hypotheses

**General model.** The sites and walls are finite. The ambient space is a finite-dimensional real inner product space. A wall is an inward inequality. The pair set covers every unordered pair and excludes loops. Taking one orientation per pair recovers the distance sum. The right expansion assumes a positive spacing, a compact baseline level, a feasible higher level and a container lying in no line. The left theorem uses `LeftData` with a compact zero level and a nonempty positive level. The collision theorem uses `ZeroData` with a compact zero level and some positive feasible spacing. For the left vertex obstruction, the extreme-point set is assumed finite.

**Endpoint at zero.** A positive feasible tuple makes the trace nonempty. Relative openness and closedness in the convex zero level then give the entire level. The ordinary right limit in `Geometry.right_trace_value` covers the full half-open feasible domain, including the collision endpoint.

**Normalization.** The active pair row in Lean is $2(x_i-x_j)\cdot D_ez$, and the gain parameter is squared spacing. For $u=(s+h)^2-s^2$ and $q=2^{-k}$, the ordinary leading coefficient is $(2s)^q$ times the minimum returned by `squaredCoefficient`. The admissible velocity at level $j$ is multiplied by $(2s)^{2^{j-k}}$ to get the manuscript normalization. The theorem `right_expansion` is stated directly for $F(s)-F(s+h)$ after subtracting the jump. Its proof uses no hypothesis on the existence of a Puiseux expansion or a normalized limit.

**Unit square through nine sites.** The [atlas transfer](Separation/SquareDepth.lean) assumes `AtlasAt` at each positive spacing with room to increase. The input consists of a branch that is globally optimal on a punctured right interval and either differentiability at the base spacing or one of the 17 chart descriptions. The descriptions use the algebraic endpoint conditions, isolating intervals and, for six-site row VII, the positive derivative of the implicit coordinate. Paper I supplies this input. Its computer-assisted proof of global optimality and completeness is separate from the Lean proof. No rate, loss coefficient or deletion depth occurs in the atlas hypothesis.

The joint motion is the maximum of the spacing increment and the site displacement. This includes the constant rows. For the 12 singular charts a recovered scalar forces square-root order. For the five smooth charts an explicit varying coordinate excludes a constant optimum. Assuming the row wins to the right, `root_loss` and `linear_loss` give a strictly positive finite normalized limit measured from the right trace. `PositiveLoss` divides the ordered sum by two. The bound concerns the least depth over trace maximizers and the depth at the incoming optimal tuple. It does not bound the depth of arbitrary feasible configurations. The Taylor remainder and the direct noncancellation proof appear in Paper I, §9.

**Solved coefficient programs.** Paper II, §5.2 derives the reductions. [WorkedJets](Separation/WorkedJets.lean) starts from the resulting inequalities and proves exact lower bounds and attainment in ordinary spacing units. The five-site coefficient is $4/\sqrt5$, the six-site coefficient after the second jump is $2w_K$ and the trapezoid coefficient is $2^{1/4}$. These are already normalized for unordered pairs. For the six-site example Lean also checks the nontrivial pair distances, strict opening at the interior site and the exact projection of the three inequalities onto the two leading velocities.

**Concrete family.** The ambient coordinate implementation is in $\mathbb R^{d+2}$. The hull contains zero and its span has dimension $d$. There are $d+2$ extreme points and $d+1$ labels. The score is half the sum over all ordered pairs. `Optimal` includes feasibility, the upper bound for every tuple at the same spacing and equality exactly on the label-permutation orbit. The positive interval length may depend on $d$. The exponent and coefficient describe the supremum over the product of the convex hulls.

**Depth and choice of walls.** The vertices define a convex hull in the ambient space. Homogenization and elimination of one nonnegative scalar at a time construct an exact finite halfspace representation. The prefix theorem accepts every such representation. At round $k$ the graph consists of the first $d-k$ edges and isolated sites. Every original incident wall remains at the sites of the prefix. The theorem `Path.realized_depth` assumes $d\ge2$ and proves both existence of the wall system and depth $d$. Ambient equalities can be encoded by opposite walls. This argument does not require a strict ambient interior.

**Components.** For each positive radius around a tuple, Lean finds the greatest integer $m$ for which a linear image of the component inside the ball has interior in $\mathbb R^m$. Extending coordinates on the free subspace gives the lower bound, including $m=0$. Any map with such an image is surjective on the span of differences. This gives the upper bound and the trace criterion. The length bound holds for every ordered subdivision of a joining path. The Lean proof of the homology result uses the degree-zero definition with rational point chains modulo the span of endpoint differences of paths. It checks compatibility with inclusion on the quotient. This is a direct construction in degree zero. No comparison with a separate category-theoretic homology API is used.

**From formulas to analytic branches.** `Field.Formula` uses polynomial comparisons, negation, conjunction, linear substitution and projection over finite-dimensional real blocks. `Field.Semialgebraic` means that a finite list of signs of polynomial functions decides membership. The elimination proof handles vanishing leading coefficients, common roots and degree drops. It proves existence of finite tests without requiring an external quantifier elimination oracle. `Field.envelope_partition` gives a finite set of selections and a common finite exceptional set for both values, all selected tuples, scores and membership in the three solution families. Finite fibres are enumerated by successive lexicographic minima. A zero filling an unused slot counts only if it passes the membership test. `Field.Graph.active_partition` gives the finite refinement fixing the active pairs and walls. The pointwise covering and envelope include the exceptional positive fibres. `Geometry.branch_shape` applies on an open convex piece with differentiable optimizers and fixed incidences.

**One-sided limits.** For a germ $f$, `Ramification.Convergent` asserts the existence of an integer $m>0$ and a real analytic $g$ at zero with $f(u^m)=g(u)$ for all sufficiently small $u>0$. Thus $g(0)$ is determined by the punctured side. The proof first treats a bounded continuous root on the punctured interval of a polynomial in the dependent variable with analytic coefficients and bounded degree. It uses an analytic centre, a power substitution and strict descent in root multiplicity. The optimization theorem applies to $F(s+d t)$ and the value on the right trace, including $d=1$ and $d=-1$. The total functions used by Lean assign zero on empty fibres. Only the feasible sides are interpreted as optimization values.

**Algebraic input.** `Ground.Input` requires algebraic wall offsets and algebraic coordinates of each normal in a specified orthonormal basis. The algebraic exceptional set is for $F$. The packing endpoint, values at algebraic parameters and finite one-sided limits there are algebraic. If $s,d$ are algebraic and $L$ is the limit of $F(s+d t)$ as $t$ decreases to zero, every finite limit of $(F(s+d t^m)-L)/t^j$ for natural $m,j$ is algebraic. This handles the signed coefficient after a jump. Neither this proof nor the contact proof relies on a preselected optimizer arc.

**Manuscript coverage.** The 17 numbered results are represented by groups of Lean statements. Changes of normalization, equivalent definitions and combinations of lemmas are explained above and in the [audit](papers/polytopes/AUDIT.md). The optional refinement by simultaneous Hardt triviality is a cited result, unused by the formal proofs. The illustrative counterexamples in Sections 3 and 4 and the literature comparisons are paper arguments. The 25 branches through nine sites and the twelve-site addendum use the separate global certificates described above.
