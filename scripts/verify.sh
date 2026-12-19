#!/usr/bin/env bash
# Run from any directory. Optional arguments are project slugs or paths.
set -euo pipefail
cd "$(dirname "$0")/.."
if (( $# == 0 )); then set -- problems/[0-9][0-9][0-9]-*; fi
for slug in "$@"; do
  p="problems/${slug##*/}"
  echo "Verifying $p"
  (
    cd "$p/lean"
    lean --version
    if [[ ${USE_MATHLIB_CACHE:-0} == 1 ]]; then
      lake exe cache get $(cat cache-modules.txt) || echo 'Cache unavailable. Building from source.'
    fi
    lake build
    mkdir -p .lake
    lake env lean Audit.lean | tee .lake/audit.txt
    diff -u ../checkpoints/axioms.txt .lake/audit.txt
    python3 ../../../scripts/audit.py
  )
  (
    cd "$p/experiments"
    python3 run.py | diff -u results.json -
    if [[ -f width.py ]]; then python3 width.py | diff -u width.json -; fi
    if [[ -f certificates.py ]]; then
      python3 certificates.py | diff -u ../lean/Separator/Perfection.lean -
    fi
  )
  (
    cd "$p/paper"
    export SOURCE_DATE_EPOCH=1797638400 FORCE_SOURCE_DATE=1 TZ=UTC
    latexmk -gg -pdf -interaction=nonstopmode -halt-on-error main.tex
    if grep -E 'undefined (references|citations)|Citation .* undefined|Reference .* undefined|Overfull' main.log; then
      exit 1
    fi
    test -s main.pdf
  )
done
