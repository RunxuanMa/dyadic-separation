#!/usr/bin/env bash
# Replay each uniform enclosure and the complete spatial cover.
set -eu
cd "$(dirname "$0")/../papers/square/twelve"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export PYTHONDONTWRITEBYTECODE=1
flags=(-std=c++17 -O3 -Wall -Wextra -fno-fast-math)
if [ "${1:-}" = --sanitize ]; then
    flags+=(-fno-sanitize-recover=all -fsanitize=undefined,float-cast-overflow)
elif [ "$#" -gt 0 ]; then
    echo 'usage: bash scripts/twelve.sh [--sanitize]' >&2
    exit 1
fi
for file in verify_middle.py first.py jets.py verify_tail.py; do
    echo "=== $file ==="
    python3 "$file"
done
for file in local cover; do
    echo "=== $file.cpp ==="
    "${CXX:-g++}" "${flags[@]}" "$file.cpp" -o "$work/$file"
    "$work/$file"
done
