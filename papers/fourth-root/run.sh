#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 prepare.py "$@"
export MATHLIB_NO_CACHE_ON_UPDATE=1
lake update
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = f897ebcf72cd16f89ab4577d0c826cd14afaafc7
mapfile -t roots < <(sed -n -E 's/^import (Mathlib\.[[:alnum:]_.]+).*/\1/p' Separation/*.lean | sort -u)
lake exe cache get "${roots[@]}"
lake env python3 check.py
(cd certificates && python3 -I NextAngles.py)
