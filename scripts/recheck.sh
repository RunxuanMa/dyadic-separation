#!/usr/bin/env bash
# After lake build run lake env bash scripts/recheck.sh.
# Also works with lean on PATH and the matching mathlib on LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")/.."
target=$(mktemp -d)
trap 'rm -rf "$target"' EXIT
mkdir -p "$target/Separation"
export LEAN_PATH="$target:${LEAN_PATH:-}"
lean --version
if grep -nE '(^|[^a-zA-Z_])(sorry|admit|axiom|native_decide)([^a-zA-Z_]|$)' Separation/*.lean Separation.lean; then
  echo 'Unexpected declaration or proof shortcut' >&2
  exit 1
fi
modules=(Hoffman Chain Upper Generic Arc Opening Deletion Geometry Trace Obstruction Parallel Sharpness Distance Rates Envelope Param Maxima Exclusion Main Limits Family Path Jets Recovery Comparison Coefficient Polytope Faces Branch Terminal OffFace Domination GlobalFamily Dimension SecondVariation LeftModel LeftCompact LeftExpansion LeftPlateau Collision Vertex ZeroLimit ZeroExpansion Clusters EnvelopeFormula Value Interior LocalDimension Margin Components Curvature RightSlope Alternative Multipliers Coexistence Reduction Stress StressCount CubeGrowth CubeEquality Cube Monomials QuadraticRank Persistence Bezout IndependentRows MaximaCount SquareCost SquareExchange SquarePacking SquareGrowth TrapezoidBase TrapezoidComparison Trapezoid Continuation Field Descriptions ValueGraphs Descent Radial LocalPaths SingularZero Homology RegularRight LocalGraph RankLoss Halfspaces PathWalls Prefix PathDepth Localization ResidualStress SignedJumps CauchyIndex SignTests RootPatterns SignSampling Projection Elimination Line Selections Nash EnvelopePartition AnalyticPolynomial RootLimit WeightedScale NewtonEdge ScaleBound Puiseux ValuePuiseux Ground AlgebraicWalls Transcendental AlgebraicLimits ProjectionDimension ActivePartition BranchShape LocalLength OrdinaryOpening Characterizations SquareRates SquareRadicals SquareReadout SquareLinear SquareBranch SquareDepth WorkedJets)
diff -u <(printf '%s\n' "${modules[@]}" | LC_ALL=C sort) \
  <(for file in Separation/*.lean; do basename "$file" .lean; done | LC_ALL=C sort)
for name in "${modules[@]}"; do
  echo "Checking Separation.$name"
  lean -DwarningAsError=true -o "$target/Separation/$name.olean" "Separation/$name.lean"
done
lean -DwarningAsError=true -o "$target/Separation.olean" Separation.lean
lean -DwarningAsError=true Audit.lean | tee "$target/audit"
python3 - "$target/audit" <<'PY'
import re, sys
from pathlib import Path
log = Path(sys.argv[1]).read_text()
deps = re.findall(r'depends on axioms:\s*\[([^\]]+)\]', log)
assert len(deps) == Path("Audit.lean").read_text().count("#print axioms")
for row in deps:
    assert set(map(str.strip, row.split(','))) <= {'propext', 'Classical.choice', 'Quot.sound'}, row
print(f'Passed {len(deps)} declaration audits.')
PY
