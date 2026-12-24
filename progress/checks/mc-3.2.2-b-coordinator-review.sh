#!/usr/bin/env bash
set -euo pipefail
ROOT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo
WT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/verify-homotopy-cocartesian-alt
REVIEW="$ROOT/.scratch/coordinator-review-smy0rd186-m2"
WRAP="$ROOT/.skill/tauceti-contribute/scripts/tauceti.py"
BASE=49ab60578ab2e21d1b38417077876ea8d0ddf1a7
HEAD=7e7bd5e20d80f7594d52142c1744fc03675a58f9
CORE=TauCeti/AlgebraicTopology/ModelCategory/HomotopySquare.lean
CONSUMER=TauCeti/AlgebraicTopology/ModelCategory/HomotopySquareConsumer.lean
CORE_HASH=adb22b09006aece024c8e97d8191409bd3b4f76babe070f529b47f571110ac2b
CONSUMER_HASH=d6ce6f3605e7d2d135a44864ed803a11fb5d6fe19f0a577ef451d0c3139ea6fe
CHECKER="$ROOT/../.cache/tauceti/local-axioms/415af1829f155d3599f8b15b6f1f981c66c7cdba769d906fb9d23a35fc04707e"
LONG_LINES="$ROOT/../.cache/uv/git-v2/checkouts/b7be95417f7fc7fa/c00ad20/tauceti_tools/assets/scripts/long_lines.py"
export TMPDIR="$ROOT/.scratch"
cd "$ROOT"
{
  date -u +'%Y-%m-%dT%H:%M:%SZ'
  df -h "$WT"
  git -C "$WT" status --short --branch
  git -C "$WT" rev-parse HEAD
} > "$REVIEW/logs/df-before.log"
test "$(git -C "$WT" rev-parse HEAD)" = "$HEAD"
test "$(git -C "$WT" merge-base "$BASE" "$HEAD")" = "$BASE"
test -z "$(git -C "$WT" status --porcelain=v1)"
test "$(df -Pk "$WT" | awk 'NR==2 {print $4}')" -ge $((15 * 1024 * 1024))
printf '%s  %s\n' \
  "$CORE_HASH" "$REVIEW/src/$CORE" \
  "$CONSUMER_HASH" "$REVIEW/src/$CONSUMER" \
  "$CORE_HASH" "$WT/$CORE" \
  "$CONSUMER_HASH" "$WT/$CONSUMER" | sha256sum -c -
printf '%s\n' "$CORE" "$CONSUMER" | sort > "$REVIEW/changed-files.txt"
git -C "$WT" diff --name-only "$BASE..$HEAD" | sort > "$REVIEW/actual-changed-files.txt"
cmp "$REVIEW/changed-files.txt" "$REVIEW/actual-changed-files.txt"
git -C "$WT" diff --check "$BASE..$HEAD"
! rg -n '^[[:space:]]*(meta|axiom)\b|\b(sorry|native_decide|set_option)\b' \
  "$REVIEW/src/$CORE" "$REVIEW/src/$CONSUMER"
printf 'PASS exact commit, hashes, scope, and forbidden-construct scan\n'
python3 "$LONG_LINES" "$WT/$CORE" "$WT/$CONSUMER" \
  > "$REVIEW/logs/long-lines.log" 2>&1
printf 'PASS actual long_lines.py\n'
df -h "$WT" > "$REVIEW/logs/df-before-build.log"
python3 "$WRAP" --repo "$WT" lake build --wfail \
  TauCeti.AlgebraicTopology.ModelCategory.HomotopySquare \
  TauCeti.AlgebraicTopology.ModelCategory.HomotopySquareConsumer \
  > "$REVIEW/logs/named-build.log" 2>&1
printf 'PASS named two-module --wfail build\n'
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$REVIEW/src/$CORE" \
  > "$REVIEW/logs/core-warning-fatal.log" 2>&1
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$REVIEW/src/$CONSUMER" \
  > "$REVIEW/logs/consumer-warning-fatal.log" 2>&1
printf 'PASS both exact-source warning-fatal replays\n'
python3 "$WRAP" --repo "$WT" lake env lean "$REVIEW/Axioms.lean" \
  > "$REVIEW/logs/public-signatures-and-axioms.log" 2>&1
test "$(rg -c 'depends on axioms' "$REVIEW/logs/public-signatures-and-axioms.log")" -eq 20
! rg -n 'sorryAx|Lean\.ofReduceBool|Lean\.ofReduceNat|Lean\.trustCompiler' \
  "$REVIEW/logs/public-signatures-and-axioms.log"
printf 'PASS 20 ordinary-import signature/axiom reports\n'
"$CHECKER" "$REVIEW/modules.txt" TauCeti "$WT/.lake/build/lib/lean" \
  > "$REVIEW/logs/native-axioms.log" 2>&1
rg -q '60 declaration\(s\); 0 violation\(s\)' "$REVIEW/logs/native-axioms.log"
printf 'PASS native LocalAxioms (60 declarations, zero violations)\n'
python3 "$WRAP" --repo "$WT" lake env lean --run "$REVIEW/ModuleSystemFocused.lean" \
  > "$REVIEW/logs/module-system-focused.log" 2>&1
rg -q 'all 2 TauCeti module\(s\) opt into the module system' \
  "$REVIEW/logs/module-system-focused.log"
printf 'PASS focused two-module module-system check\n'
python3 "$REVIEW/declaration_spans.py" "$REVIEW/src/$CORE" "$REVIEW/src/$CONSUMER" \
  > "$REVIEW/logs/declaration-spans.log" 2>&1
printf 'PASS declaration spans (all at most 50)\n'
df -h "$WT" > "$REVIEW/logs/df-before-lint.log"
test "$(df -Pk "$WT" | awk 'NR==2 {print $4}')" -ge $((10 * 1024 * 1024))
python3 "$WRAP" --repo "$WT" lake lint -- --base "$BASE" \
  > "$REVIEW/logs/scoped-lint.log" 2>&1
rg -q 'scope: scoped: against 49ab60578ab2e21d1b38417077876ea8d0ddf1a7' \
  "$REVIEW/logs/scoped-lint.log"
rg -q 'local-lint: checked 2 changed module\(s\), 58 declarations' \
  "$REVIEW/logs/scoped-lint.log"
printf 'PASS exact-base scoped lint\n'
test "$(git -C "$WT" rev-parse HEAD)" = "$HEAD"
test -z "$(git -C "$WT" status --porcelain=v1)"
printf '%s  %s\n' \
  "$CORE_HASH" "$WT/$CORE" \
  "$CONSUMER_HASH" "$WT/$CONSUMER" | sha256sum -c -
{
  date -u +'%Y-%m-%dT%H:%M:%SZ'
  git -C "$WT" status --short --branch
  git -C "$WT" rev-parse HEAD
  sha256sum "$WT/$CORE" "$WT/$CONSUMER"
  df -h "$WT"
} > "$REVIEW/logs/final-state.log"
printf 'COORDINATOR REVIEW CHECKS PASS\n'
