#!/usr/bin/env bash
set -euo pipefail
ROOT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo
WRAP="$ROOT/.skill/tauceti-contribute/scripts/tauceti.py"
CANDIDATE=5e849e602535bc3f7df6d614cf9fb10aee5d00ef
EXPECTED=e3f82f6644
LOG="$ROOT/.scratch/integrated-mc-3.2.2/logs"
export TMPDIR="$ROOT/.scratch"
cd "$ROOT"
test "$(git rev-parse HEAD)" = "$(git rev-parse "$EXPECTED")"
git diff --quiet && git diff --cached --quiet
git diff --exit-code "$CANDIDATE" HEAD -- TauCeti/
df -h . > "$LOG/df-before-build.log"
python3 "$WRAP" --repo "$ROOT" lake build \
  TauCeti.CategoryTheory.Localization.HomotopyColimitsOpposite \
  TauCeti.AlgebraicTopology.ModelCategory.HomotopySquare \
  TauCeti.AlgebraicTopology.ModelCategory.HomotopySquareConsumer \
  > "$LOG/build.log" 2>&1
printf 'PASS integrated ordinary three-module build\n'
for f in \
  TauCeti/CategoryTheory/Localization/HomotopyColimitsOpposite.lean \
  TauCeti/AlgebraicTopology/ModelCategory/HomotopySquare.lean \
  TauCeti/AlgebraicTopology/ModelCategory/HomotopySquareConsumer.lean; do
  base=$(basename "$f" .lean)
  python3 "$WRAP" --repo "$ROOT" lake env lean -DwarningAsError=true "$f" \
    > "$LOG/$base-warning-fatal.log" 2>&1
done
printf 'PASS all three integrated warning-fatal replays\n'
python3 "$WRAP" --repo "$ROOT" lake env lean \
  "$ROOT/.scratch/coordinator-review-smy0rd186-m1/Axioms.lean" \
  > "$LOG/public-api.log" 2>&1
test "$(rg -c 'depends on axioms' "$LOG/public-api.log")" -eq 49
! rg -n 'sorryAx|Lean\.ofReduceBool|Lean\.ofReduceNat|Lean\.trustCompiler' "$LOG/public-api.log"
printf 'PASS integrated ordinary-import API and canonical consumers\n'
git diff --exit-code "$CANDIDATE" HEAD -- TauCeti/
{
  git rev-parse HEAD
  sha256sum TauCeti/CategoryTheory/Localization/HomotopyColimitsOpposite.lean \
    TauCeti/AlgebraicTopology/ModelCategory/HomotopySquare.lean \
    TauCeti/AlgebraicTopology/ModelCategory/HomotopySquareConsumer.lean
  df -h .
} > "$LOG/final-state.log"
printf 'INTEGRATED REVIEW CHECKS PASS\n'
