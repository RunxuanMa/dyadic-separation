# Maximum Sum of Pairwise Euclidean Distances in the Unit Square Under a Minimum Separation Constraint

**Paper I · 最小间距约束下单位正方形内点的最大欧氏距离和**

[Read Paper I (PDF)](papers/square/UnitSquareDistances.pdf) · [LaTeX](papers/square/UnitSquareDistances.tex) · [Proof supplements](papers/square/supplement) · [Integer certificates](papers/square/certificates)

For each admissible minimum separation $t$, which configurations in the unit square maximize the sum of all pairwise Euclidean distances? Paper I gives **25 analytic pieces** for two through nine sites. The atlas on page 2 shows an example from every piece. The classification distinguishes a value at a jump from the limiting value to its right.

| Sites | Pieces | Right jumps | Ties between inequivalent maximizers | Proof |
|---:|---:|---:|---:|---|
| 2 | 1 | 0 | 0 | [Small cases](papers/square/supplement/two-to-five.md) |
| 3 | 2 | 0 | 0 | [Small cases](papers/square/supplement/two-to-five.md) |
| 4 | 1 | 0 | 0 | [Small cases](papers/square/supplement/two-to-five.md) |
| 5 | 2 | 0 | 0 | [Five sites](papers/square/supplement/two-to-five.md) |
| 6 | 8 | 2 | 2 | [R6](papers/square/supplement/six.md) |
| 7 | 6 | 1 | 1 | [R7](papers/square/supplement/seven.md) |
| 8 | 2 | 0 | 0 | [R8](papers/square/supplement/eight.md) |
| 9 | 3 | 0 | 0 | [R9](papers/square/supplement/nine.md) |

The English paper is accompanied by the detailed Chinese case proofs for R6–R9. Their finite checks use Python 3.10+ and C++17 with support for signed 128-bit integers. From the repository root run

```sh
bash scripts/square.sh
```

To add runtime checks for undefined C++ behaviour use `bash scripts/square.sh --sanitize`. The supplement driver compares its six outputs against archived transcripts. The five-slab check and the independent terminal and six-site certificates follow. The [verification notes](VERIFICATION.md) explain the role of each test.

## Separation and Total Euclidean Distance in Polytopes

**Paper II · 多面体中的点间距与欧氏距离和**

[Read Paper II (PDF)](papers/polytopes/SeparationPolytopes.pdf) · [LaTeX](papers/polytopes/SeparationPolytopes.tex) · [Literature and proof audit](papers/polytopes/AUDIT.md) · [Lean theorems](Separation/Main.lean)

The companion paper treats a compact full-dimensional polytope in dimension at least two. For a positive interior spacing $s$, let $D(h)=F(s+)-F(s+h)$. Either $D$ vanishes locally, or its leading exponent is $2^{-k_*}$, with $k_*$ the least deletion depth among all maximizers on the right trace. The bound $k_*\le n-1$ is attained by a unique global orbit in dimension $n-1$ for every $n\ge3$. This construction varies the dimension. The general rate proof is independent of the square computations.

### Checking the Lean proofs

With elan installed, run

```sh
lake update
lake exe cache get
lake build
lake env lean Audit.lean
lake env bash scripts/recheck.sh
```

The last command recompiles the project into a temporary directory with warnings as errors. It checks the axiom dependencies of selected results. Lean and Mathlib are pinned to v4.24.0.

| Result | Main file |
|---|---|
| Sharpness from a weak local maximum | [Exclusion](Separation/Exclusion.lean) |
| Parallel deletion and the graph bound | [Deletion](Separation/Deletion.lean) |
| Euclidean opening order and locking | [Geometry](Separation/Geometry.lean) |
| Located core and trace | [Trace](Separation/Trace.lean) |
| Global two-sided estimate | [Main](Separation/Main.lean) |
| Right limit, jump criterion and logarithmic order | [Limits](Separation/Limits.lean) |
| Path geometry, terminal comparison and nested radicals | [Path](Separation/Path.lean) and [Family](Separation/Family.lean) |

The two-sided estimate and logarithmic exponent have no Puiseux assumption. The coefficient minimization, the final geometric assembly of the sharpness family and the computer-assisted square catalogue are paper proofs. See [verification boundaries](VERIFICATION.md).

### Building the manuscripts

Each manuscript has a self-contained TeX source. Run `bash scripts/papers.sh` with pdfLaTeX, Latin Modern, microtype, titlesec and TikZ installed. No data download is needed for the figures.

