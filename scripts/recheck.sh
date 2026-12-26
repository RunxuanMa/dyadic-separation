#!/usr/bin/env bash
# After resolving dependencies, --kernel replays these exact fresh objects.
# Also works with lean on PATH and the matching mathlib on LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")/.."
if (( $# > 1 )) || [[ $# == 1 && $1 != --kernel ]]; then
  echo "usage: bash scripts/recheck.sh [--kernel]" >&2
  exit 2
fi
target=$(mktemp -d)
trap 'rm -rf "$target"' EXIT
mkdir -p "$target/Separation"
# A stale project object must never fill a gap in this build.
IFS=: read -ra paths <<< "${LEAN_PATH:-}"
export LEAN_PATH="$target"
for dir in "${paths[@]}"; do
  [[ -n "$dir" ]] || continue
  if [[ -e "$dir/Separation.olean" || -d "$dir/Separation" ]]; then continue; fi
  LEAN_PATH="$LEAN_PATH:$dir"
done
lean --version
if grep -nE '(^|[^a-zA-Z_])(sorry|admit|axiom|native_decide)([^a-zA-Z_]|$)' Separation/*.lean Separation.lean; then
  echo 'Unexpected declaration or proof shortcut' >&2
  exit 1
fi
modules=(Hoffman Chain Upper Generic Arc Opening Deletion Geometry Trace Obstruction Parallel Sharpness Distance Rates Envelope Param Maxima Exclusion Main Limits Family Path Jets Recovery Comparison Coefficient Polytope Faces Branch Terminal OffFace Domination GlobalFamily Dimension SecondVariation LeftModel LeftCompact LeftExpansion LeftPlateau Collision Vertex ZeroLimit ZeroExpansion Clusters EnvelopeFormula Value Interior LocalDimension Margin Components Curvature RightSlope Alternative Multipliers Coexistence Reduction Stress StressCount CubeGrowth CubeEquality Cube Monomials QuadraticRank Persistence Bezout IndependentRows MaximaCount SquareCost SquareExchange SquarePacking SquareGrowth TrapezoidBase TrapezoidComparison Trapezoid Continuation Field Descriptions ValueGraphs Descent Radial LocalPaths SingularZero Homology RegularRight LocalGraph RankLoss Halfspaces PathWalls Prefix PathDepth Localization ResidualStress SignedJumps CauchyIndex SignTests RootPatterns SignSampling Projection Elimination Line Selections Nash EnvelopePartition AnalyticPolynomial RootLimit WeightedScale NewtonEdge ScaleBound Puiseux ValuePuiseux Ground AlgebraicWalls Transcendental AlgebraicLimits ProjectionDimension ActivePartition BranchShape LocalLength OrdinaryOpening Characterizations SquareRates SquareRadicals SquareReadout SquareLinear SquareBranch SquareDepth WorkedJets TwelveLift TwelveCost TwelveFirst TwelveMiddle TwelveWeight TwelveSecond TwelveTail TwelveSlope TwelveSeventh TwelveRelease TwelveAtlas TwelveKinks TwelveClassification TwelveOrbit TwelveAll JumpCuts JumpHall JumpSize JumpCornerGap JumpCornerGrid JumpCorner JumpWindow JumpStaggerBase JumpPopulation JumpStagger JumpStaggerRigid JumpLocal JumpGridPacking JumpOddRigid JumpGridRigid JumpOddTrim JumpOddBounds JumpOddTransfer JumpOddFamily JumpGridRadius JumpGridOrbit JumpGrid JumpOdd JumpTriples JumpCapacityBox JumpConcavity JumpEnergyBase JumpGlueSlopes JumpHoleTrace JumpMesh JumpTriangular JumpCapacity JumpConcavitySquare JumpCount JumpEnergyLine JumpEnergyShifts JumpGlue JumpHoleMove JumpWeightsBase JumpCross JumpEnergy JumpFill JumpHole JumpRate JumpSlopeCover JumpTransport JumpUniform JumpWeightsLocal JumpCrossSize JumpGridMoment JumpGridTable JumpPeriod JumpRound JumpScale JumpUniformOrbit JumpWeightsShape JumpCrossWindow JumpGridMomentPair JumpGridTableReal JumpPhases JumpRoundScore JumpWeights JumpGridConstants JumpPackError JumpUniformGap JumpGridError JumpApprox JumpGrowth JumpGaps JumpLoss JumpBudget JumpBalance JumpBall JumpCutLine JumpLocalBudget JumpPotentialBase JumpTriangleCapacity JumpBallCapacity JumpBallMin JumpPotentialAxis JumpPotentialUpper JumpSlice JumpSwapBase JumpPotentialStrip JumpSlicePair JumpSwap JumpSwapAnnulus JumpPotential JumpSwapScale JumpSwapDisk JumpDirections JumpBand JumpWindows JumpSubsequence JumpAxisChain JumpComparison JumpExposed JumpMixBase JumpMixCycle JumpNormalize JumpSymmetric JumpTilt JumpAxis JumpExposedBudget JumpMix JumpTiltCover JumpAxisPatch JumpAxisTurn JumpLowerGrid JumpTiltBend JumpWidth JumpAxisExchange JumpCeiling JumpSupport JumpWidthUpper JumpAxisOblique JumpSpan JumpSupportSequence JumpMass JumpMassBounds JumpSecantLower JumpSecantUpper JumpMassLower JumpDistribution JumpDeficit JumpSamples JumpStability JumpProfile JumpLaw)
diff -u <(printf '%s\n' "${modules[@]}" | LC_ALL=C sort) \
  <(for file in Separation/*.lean; do basename "$file" .lean; done | LC_ALL=C sort)
for name in "${modules[@]}"; do
  echo "Checking Separation.$name"
  lean -DwarningAsError=true -o "$target/Separation/$name.olean" "Separation/$name.lean"
done
lean -DwarningAsError=true -o "$target/Separation.olean" Separation.lean
lean -DwarningAsError=true Audit.lean | tee "$target/audit"
python3 -I - "$target/audit" <<'PY'
import re, sys
from pathlib import Path
log = Path(sys.argv[1]).read_text()
deps = re.findall(r'depends on axioms:\s*\[([^\]]+)\]', log)
names = re.findall(r"^#print axioms (\S+)$", Path("Audit.lean").read_text(), re.M)
reported = re.findall(r"^'Separation\.([^']+)' depends on axioms:", log, re.M)
if not names or len(set(names)) != len(names) or names != reported or len(deps) != len(names):
    raise SystemExit("Audit output does not match the requested declarations")
for row in deps:
    if not set(map(str.strip, row.split(','))) <= {'propext', 'Classical.choice', 'Quot.sound'}:
        raise SystemExit(f'Unexpected axiom dependency: {row}')
print(f'Passed {len(deps)} declaration audits.')
PY
if [[ ${1:-} == --kernel ]]; then
  lean -DwarningAsError=true --run scripts/KernelReplay.lean
fi
