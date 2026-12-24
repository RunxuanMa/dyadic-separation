#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
for paper in papers/square/UnitSquareDistances.tex papers/square/OnlineResource1.tex papers/polytopes/SeparationPolytopes.tex; do
  (
    cd "$(dirname "$paper")"
    for pass in 1 2 3; do
      pdflatex -interaction=nonstopmode -halt-on-error "$(basename "$paper")" > /dev/null
    done
    echo "Built ${paper%.tex}.pdf"
  )
done
