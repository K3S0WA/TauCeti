#!/usr/bin/env bash
set -euo pipefail
ROOT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo
WRAP="$ROOT/.skill/tauceti-contribute/scripts/tauceti.py"
CANDIDATE=68cf8e4f24df6c39f64b0c188893c6be406e0007
EXPECTED=43553d81f0
LOG="$ROOT/.scratch/integrated-mc-3.2.4/logs"
export TMPDIR="$ROOT/.scratch"
cd "$ROOT"
test "$(git rev-parse HEAD)" = "$(git rev-parse "$EXPECTED")"
git diff --quiet && git diff --cached --quiet
git diff --exit-code "$CANDIDATE" HEAD -- TauCeti/
df -h . > "$LOG/df-before-build.log"
python3 "$WRAP" --repo "$ROOT" lake build \
  TauCeti.AlgebraicTopology.ModelCategory.HomotopyCocartesianPasting \
  TauCeti.AlgebraicTopology.ModelCategory.HomotopyCocartesianPastingConsumer \
  > "$LOG/build.log" 2>&1
printf 'PASS integrated ordinary two-module build\n'
for f in \
  TauCeti/AlgebraicTopology/ModelCategory/HomotopyCocartesianPasting.lean \
  TauCeti/AlgebraicTopology/ModelCategory/HomotopyCocartesianPastingConsumer.lean; do
  base=$(basename "$f" .lean)
  python3 "$WRAP" --repo "$ROOT" lake env lean -DwarningAsError=true "$f" \
    > "$LOG/$base-warning-fatal.log" 2>&1
done
printf 'PASS both integrated warning-fatal replays\n'
python3 "$WRAP" --repo "$ROOT" lake env lean \
  "$ROOT/.scratch/coordinator-review-smy11e6dg-m1/Axioms.lean" \
  > "$LOG/public-api.log" 2>&1
test "$(rg -c 'depends on axioms' "$LOG/public-api.log")" -eq 22
! rg -n 'sorryAx|Lean\.ofReduceBool|Lean\.ofReduceNat|Lean\.trustCompiler' "$LOG/public-api.log"
printf 'PASS integrated ordinary-import API and all consumers\n'
git diff --exit-code "$CANDIDATE" HEAD -- TauCeti/
{
  git rev-parse HEAD
  sha256sum TauCeti/AlgebraicTopology/ModelCategory/HomotopyCocartesianPasting.lean \
    TauCeti/AlgebraicTopology/ModelCategory/HomotopyCocartesianPastingConsumer.lean
  df -h .
} > "$LOG/final-state.log"
printf 'INTEGRATED REVIEW CHECKS PASS\n'
