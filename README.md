# Maximum Sum of Pairwise Euclidean Distances in the Unit Square Under a Minimum Separation Constraint

**Paper I · 最小间距约束下单位正方形内点的最大欧氏距离和**

The original problem asks which configurations of 2 through 9 sites in the unit square maximize total pairwise distance for each admissible minimum spacing. The classification consists of 25 analytic pieces. Endpoints, one-sided limits and tied orbits are kept separate.

**Paper II · Separation and Total Euclidean Distance in Polytopes**  
多面体中的点间距与欧氏距离和

The companion paper studies the same objective on a full-dimensional polytope. Its general proof is independent of the square catalogue.

## Lean 4 proofs

Run the following commands with elan installed. The project pins Lean and Mathlib to v4.24.0.

```sh
lake update
lake exe cache get
lake build
lake env lean Audit.lean
lake env bash scripts/recheck.sh
```

The last command recompiles the project into a temporary directory with warnings as errors. It uses Python 3 to check the dependencies reported by Lean.

- [Geometry](Separation/Geometry.lean) connects the finite deletion rule to Euclidean separation constraints.
- [Trace](Separation/Trace.lean) treats the closure of strict superlevels and the located rigid core.
- [Main](Separation/Main.lean) proves the global plateau or two-sided power law for the actual distance sum, and identifies every nonzero leading power.
- [Family](Separation/Family.lean) and [Path](Separation/Path.lean) formalize components of the sharpness construction.

The analytic existence of Puiseux expansions, the coefficient minimization formula, the complete geometric assembly of the sharpness example and the square catalogue remain outside the kernel proof. The general two-sided estimate itself does not assume a Puiseux expansion.
