#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../papers/square"
if (( $# == 0 )) || [[ $# == 1 && $1 == --sanitize ]]; then
  bash ../../scripts/check_search.sh --test "$@"
fi
python3 -B supplement/replay.py "$@"
cd certificates
for checker in five_slabs check strip test depth; do
  python3 -B -S "$checker.py"
done
