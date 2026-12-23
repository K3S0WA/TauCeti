#!/usr/bin/env bash
set -euo pipefail
ROOT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo
WT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/verify-iso-inserter-accessible
REVIEW="$ROOT/.scratch/coordinator-review-smy0cca8d-m1"
WRAP="$ROOT/.skill/tauceti-contribute/scripts/tauceti.py"
BASE=f60b3cef9889131e0b3317734347d3aeb5f7e9ca
HEAD=c524217198b9f0e3047fccb872582d1d01efaa37
BASIC=TauCeti/CategoryTheory/Inserter/Iso/Basic.lean
TARGET=TauCeti/CategoryTheory/Inserter/Iso/AccessibleLimits.lean
BASIC_HASH=745d9003414a8fcef47605a364fd7cfbc651bedef381331d41d0e5672e31f738
TARGET_HASH=f3e223a69142002acfea9aedb4af1e3b087a625f235c5ce0464a6379b0aa7d91
CONSUMER_HASH=9e37ef6ae3bfc78a9b059dda756cb8c4c1515cdccae9a9c485b32532618fdb88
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
  "$BASIC_HASH" "$REVIEW/src/$BASIC" \
  "$TARGET_HASH" "$REVIEW/src/$TARGET" \
  "$CONSUMER_HASH" "$REVIEW/consumer.lean" \
  "$BASIC_HASH" "$WT/$BASIC" \
  "$TARGET_HASH" "$WT/$TARGET" | sha256sum -c -
printf '%s\n' "$BASIC" "$TARGET" | sort > "$REVIEW/changed-files.txt"
git -C "$WT" diff --name-only "$BASE..$HEAD" | sort > "$REVIEW/actual-changed-files.txt"
cmp "$REVIEW/changed-files.txt" "$REVIEW/actual-changed-files.txt"
git -C "$WT" diff --check "$BASE..$HEAD"
! rg -n '^[[:space:]]*(meta|axiom)\b|\b(sorry|native_decide|set_option)\b' \
  "$REVIEW/src/$BASIC" "$REVIEW/src/$TARGET" "$REVIEW/consumer.lean"
printf 'PASS exact commit, hashes, scope, and forbidden-construct scan\n'
python3 "$LONG_LINES" "$REVIEW/src/$BASIC" "$REVIEW/src/$TARGET" "$REVIEW/consumer.lean" \
  > "$REVIEW/logs/long-lines.log" 2>&1
printf 'PASS actual long_lines.py\n'
df -h "$WT" > "$REVIEW/logs/df-before-build.log"
python3 "$WRAP" --repo "$WT" lake build --wfail \
  TauCeti.CategoryTheory.Inserter.Iso.Basic \
  TauCeti.CategoryTheory.Inserter.Iso.AccessibleLimits \
  > "$REVIEW/logs/named-build.log" 2>&1
printf 'PASS named two-module --wfail build\n'
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$REVIEW/src/$BASIC" \
  > "$REVIEW/logs/basic-warning-fatal.log" 2>&1
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$REVIEW/src/$TARGET" \
  > "$REVIEW/logs/target-warning-fatal.log" 2>&1
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$REVIEW/consumer.lean" \
  > "$REVIEW/logs/consumer-warning-fatal.log" 2>&1
printf 'PASS all three exact-source warning-fatal replays\n'
python3 "$WRAP" --repo "$WT" lake env lean "$REVIEW/Axioms.lean" \
  > "$REVIEW/logs/public-signatures-and-axioms.log" 2>&1
test "$(rg -c 'depends on axioms' "$REVIEW/logs/public-signatures-and-axioms.log")" -eq 8
! rg -n 'sorryAx|Lean\.ofReduceBool|Lean\.ofReduceNat|Lean\.trustCompiler' \
  "$REVIEW/logs/public-signatures-and-axioms.log"
printf 'PASS 8 ordinary-import signature/axiom reports\n'
"$CHECKER" "$REVIEW/modules.txt" TauCeti "$WT/.lake/build/lib/lean" \
  > "$REVIEW/logs/native-axioms.log" 2>&1
rg -q '180 declaration\(s\); 0 violation\(s\)' "$REVIEW/logs/native-axioms.log"
printf 'PASS native LocalAxioms (180 declarations, zero violations)\n'
python3 "$WRAP" --repo "$WT" lake env lean --run "$REVIEW/ModuleSystemFocused.lean" \
  > "$REVIEW/logs/module-system-focused.log" 2>&1
rg -q 'all 2 TauCeti module\(s\) opt into the module system' \
  "$REVIEW/logs/module-system-focused.log"
printf 'PASS focused two-module module-system check\n'
python3 "$REVIEW/declaration_spans.py" "$REVIEW/src/$BASIC" "$REVIEW/src/$TARGET" \
  "$REVIEW/consumer.lean" > "$REVIEW/logs/declaration-spans.log" 2>&1
rg -q 'maximum span: 18' "$REVIEW/logs/declaration-spans.log"
rg -q 'maximum span: 27' "$REVIEW/logs/declaration-spans.log"
rg -q 'maximum span: 11' "$REVIEW/logs/declaration-spans.log"
printf 'PASS declaration spans (maximum 18 Basic, 27 target, 11 consumer)\n'
df -h "$WT" > "$REVIEW/logs/df-before-lint.log"
test "$(df -Pk "$WT" | awk 'NR==2 {print $4}')" -ge $((10 * 1024 * 1024))
python3 "$WRAP" --repo "$WT" lake lint -- --base "$BASE" \
  > "$REVIEW/logs/scoped-lint.log" 2>&1
rg -q 'scope: scoped: against f60b3cef9889131e0b3317734347d3aeb5f7e9ca' \
  "$REVIEW/logs/scoped-lint.log"
rg -q 'local-lint: checked 2 changed module\(s\), 180 declarations' \
  "$REVIEW/logs/scoped-lint.log"
printf 'PASS exact-base scoped lint\n'
test "$(git -C "$WT" rev-parse HEAD)" = "$HEAD"
test -z "$(git -C "$WT" status --porcelain=v1)"
printf '%s  %s\n' \
  "$BASIC_HASH" "$WT/$BASIC" \
  "$TARGET_HASH" "$WT/$TARGET" | sha256sum -c -
{
  date -u +'%Y-%m-%dT%H:%M:%SZ'
  git -C "$WT" status --short --branch
  git -C "$WT" rev-parse HEAD
  sha256sum "$WT/$BASIC" "$WT/$TARGET"
  df -h "$WT"
} > "$REVIEW/logs/final-state.log"
printf 'COORDINATOR REVIEW CHECKS PASS\n'
