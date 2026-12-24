#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../papers/square"
python3 -B supplement/replay.py "$@"
cd certificates
for checker in five_slabs check strip test depth; do
  python3 -B -S "$checker.py"
done
