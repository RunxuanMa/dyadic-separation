#!/usr/bin/env bash
# Run from any directory. Only the imported repository target uses Lake's cache.
set -euo pipefail
cd "$(dirname "$0")/../../.."
lake build Separation.JumpWidth
out=$(mktemp -d)
trap 'rm -f "$out"/{Orbit,ScoreCover,PellWindow}.olean "$out"/Audit.lean; rmdir "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lake env lean -DwarningAsError=true -R papers/square/lean -o "$out/Orbit.olean" papers/square/lean/Orbit.lean
lake env lean -DwarningAsError=true -R papers/square/lean papers/square/lean/SplitPenalty.lean
lake env lean -DwarningAsError=true -R papers/paths/lean -o "$out/ScoreCover.olean" papers/paths/lean/ScoreCover.lean
lake env lean -DwarningAsError=true -R papers/paths/lean -o "$out/PellWindow.olean" papers/paths/lean/PellWindow.lean
cat > "$out/Audit.lean" <<'EOF'
import PellWindow
open Separation.Square.Jump
#print axioms ScoreCover.loss
#print axioms ScoreCover.unbounded
#print axioms PellWindow.root_lower
#print axioms PellWindow.both_residues
EOF
lake env lean -DwarningAsError=true -R "$out" "$out/Audit.lean"
