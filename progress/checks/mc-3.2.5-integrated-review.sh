#!/usr/bin/env bash
set -euo pipefail
ROOT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo
WRAP="$ROOT/.skill/tauceti-contribute/scripts/tauceti.py"
CANDIDATE=9ecad2a1e60995546696113d948855ab827a8742
EXPECTED=1a123fab79
LOG="$ROOT/.scratch/integrated-mc-3.2.5/logs"
export TMPDIR="$ROOT/.scratch"
cd "$ROOT"
test "$(git rev-parse HEAD)" = "$(git rev-parse "$EXPECTED")"
git diff --quiet && git diff --cached --quiet
git diff --exit-code "$CANDIDATE" HEAD -- TauCeti/
df -h . > "$LOG/df-before-build.log"
python3 "$WRAP" --repo "$ROOT" lake build \
  TauCeti.AlgebraicTopology.ModelCategory.CofibrantSpanGluing \
  TauCeti.AlgebraicTopology.ModelCategory.CofibrantSpanGluingConsumer \
  > "$LOG/build.log" 2>&1
printf 'PASS integrated ordinary two-module build\n'
for f in \
  TauCeti/AlgebraicTopology/ModelCategory/CofibrantSpanGluing.lean \
  TauCeti/AlgebraicTopology/ModelCategory/CofibrantSpanGluingConsumer.lean; do
  base=$(basename "$f" .lean)
  python3 "$WRAP" --repo "$ROOT" lake env lean -DwarningAsError=true "$f" \
    > "$LOG/$base-warning-fatal.log" 2>&1
done
printf 'PASS both integrated warning-fatal replays\n'
python3 "$WRAP" --repo "$ROOT" lake env lean \
  "$ROOT/.scratch/coordinator-review-smy14n68b-m1/Axioms.lean" \
  > "$LOG/public-api.log" 2>&1
test "$(rg -c 'depends on axioms' "$LOG/public-api.log")" -eq 7
! rg -n 'sorryAx|Lean\.ofReduceBool|Lean\.ofReduceNat|Lean\.trustCompiler' "$LOG/public-api.log"
printf 'PASS integrated ordinary-import API and all consumers\n'
git diff --exit-code "$CANDIDATE" HEAD -- TauCeti/
{
  git rev-parse HEAD
  sha256sum TauCeti/AlgebraicTopology/ModelCategory/CofibrantSpanGluing.lean \
    TauCeti/AlgebraicTopology/ModelCategory/CofibrantSpanGluingConsumer.lean
  df -h .
} > "$LOG/final-state.log"
printf 'INTEGRATED REVIEW CHECKS PASS\n'
