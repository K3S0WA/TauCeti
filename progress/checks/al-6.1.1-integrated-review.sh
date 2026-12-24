#!/usr/bin/env bash
set -euo pipefail
ROOT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo
WRAP="$ROOT/.skill/tauceti-contribute/scripts/tauceti.py"
CANDIDATE=6aebb05153bda318e837d9a58312434080420ee2
EXPECTED=b6daf0449b
LOG="$ROOT/.scratch/integrated-al-6.1.1/logs"
export TMPDIR="$ROOT/.scratch"
cd "$ROOT"
test "$(git rev-parse HEAD)" = "$(git rev-parse "$EXPECTED")"
git diff --quiet && git diff --cached --quiet
git diff --exit-code "$CANDIDATE" HEAD -- TauCeti/
df -h . > "$LOG/df-before-build.log"
python3 "$WRAP" --repo "$ROOT" lake build \
  TauCeti.CategoryTheory.Inserter.AccessibleLimits \
  TauCeti.CategoryTheory.Presentable.EquifierAccessible \
  TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.AccessibleLimits \
  TauCeti.CategoryTheory.Presentable.AlgebraAccessible \
  TauCeti.CategoryTheory.Presentable.CoalgebraAccessible \
  TauCeti.CategoryTheory.Presentable.AccessibleLimitTheoremChecks \
  > "$LOG/build.log" 2>&1
printf 'PASS integrated ordinary six-module build\n'
for f in \
  TauCeti/CategoryTheory/Inserter/AccessibleLimits.lean \
  TauCeti/CategoryTheory/Presentable/EquifierAccessible.lean \
  TauCeti/CategoryTheory/Limits/Shapes/Pullback/Categorical/AccessibleLimits.lean \
  TauCeti/CategoryTheory/Presentable/AlgebraAccessible.lean \
  TauCeti/CategoryTheory/Presentable/CoalgebraAccessible.lean \
  TauCeti/CategoryTheory/Presentable/AccessibleLimitTheoremChecks.lean; do
  base=$(basename "$f" .lean)
  python3 "$WRAP" --repo "$ROOT" lake env lean -DwarningAsError=true "$f" \
    > "$LOG/$base-warning-fatal.log" 2>&1
done
printf 'PASS all six integrated warning-fatal replays\n'
python3 "$WRAP" --repo "$ROOT" lake env lean \
  "$ROOT/.scratch/coordinator-review-smy0vgrsm-m1/Axioms.lean" \
  > "$LOG/public-api.log" 2>&1
test "$(rg -c 'depends on axioms' "$LOG/public-api.log")" -eq 28
! rg -n 'sorryAx|Lean\.ofReduceBool|Lean\.ofReduceNat|Lean\.trustCompiler' "$LOG/public-api.log"
printf 'PASS integrated ordinary-import API and all nine consumers\n'
git diff --exit-code "$CANDIDATE" HEAD -- TauCeti/
{
  git rev-parse HEAD
  sha256sum \
    TauCeti/CategoryTheory/Inserter/AccessibleLimits.lean \
    TauCeti/CategoryTheory/Presentable/EquifierAccessible.lean \
    TauCeti/CategoryTheory/Limits/Shapes/Pullback/Categorical/AccessibleLimits.lean \
    TauCeti/CategoryTheory/Presentable/AlgebraAccessible.lean \
    TauCeti/CategoryTheory/Presentable/CoalgebraAccessible.lean \
    TauCeti/CategoryTheory/Presentable/AccessibleLimitTheoremChecks.lean
  df -h .
} > "$LOG/final-state.log"
printf 'INTEGRATED REVIEW CHECKS PASS\n'
