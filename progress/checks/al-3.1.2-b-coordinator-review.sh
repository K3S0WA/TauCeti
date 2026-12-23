#!/usr/bin/env bash
set -euo pipefail
ROOT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo
WT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/verify-iso-inserter-accessible-alt
REVIEW="$ROOT/.scratch/coordinator-review-smy0cca8d-m2"
WRAP="$ROOT/.skill/tauceti-contribute/scripts/tauceti.py"
BASE=f60b3cef9889131e0b3317734347d3aeb5f7e9ca
HEAD=72e6e6b3238eabe38775237914e2c76c5df9d0c8
BASIC=TauCeti/CategoryTheory/IsoInserter/Basic.lean
TARGET=TauCeti/CategoryTheory/IsoInserter/AccessibleLimits.lean
PI=TauCeti/CategoryTheory/Presentable/Pi.lean
BASIC_HASH=fca30824c74df5d2aed3bc1ee6dc16622f5c39c5df0c85b202d569c25907ca1b
TARGET_HASH=1f2ec27900247ed9beaaa749e0a577c5c98c3352c6a080d6d0c742ed526af61f
PI_HASH=2e28babf7e34d19d17224233d75d8e1ee5bf3967d6775440ead1ef63ec7e7f33
CONSUMER_HASH=4529bf73a40d037a5787a0715b0695f9bb265083420c17b8995aa1f8b6015c7a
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
  "$PI_HASH" "$REVIEW/src/$PI" \
  "$CONSUMER_HASH" "$REVIEW/Consumer.lean" \
  "$BASIC_HASH" "$WT/$BASIC" \
  "$TARGET_HASH" "$WT/$TARGET" \
  "$PI_HASH" "$WT/$PI" | sha256sum -c -
printf '%s\n' "$BASIC" "$TARGET" "$PI" | sort > "$REVIEW/changed-files.txt"
git -C "$WT" diff --name-only "$BASE..$HEAD" | sort > "$REVIEW/actual-changed-files.txt"
cmp "$REVIEW/changed-files.txt" "$REVIEW/actual-changed-files.txt"
git -C "$WT" diff --check "$BASE..$HEAD"
! rg -n '^[[:space:]]*(meta|axiom)\b|\b(sorry|native_decide|set_option)\b' \
  "$REVIEW/src/$BASIC" "$REVIEW/src/$TARGET" "$REVIEW/src/$PI" "$REVIEW/Consumer.lean"
printf 'PASS exact commit, hashes, scope, and forbidden-construct scan\n'
python3 "$LONG_LINES" "$REVIEW/src/$BASIC" "$REVIEW/src/$TARGET" "$REVIEW/src/$PI" \
  "$REVIEW/Consumer.lean" > "$REVIEW/logs/long-lines.log" 2>&1
printf 'PASS actual long_lines.py\n'
df -h "$WT" > "$REVIEW/logs/df-before-build.log"
python3 "$WRAP" --repo "$WT" lake build --wfail \
  TauCeti.CategoryTheory.IsoInserter.Basic \
  TauCeti.CategoryTheory.IsoInserter.AccessibleLimits \
  TauCeti.CategoryTheory.Presentable.Pi \
  > "$REVIEW/logs/named-build.log" 2>&1
printf 'PASS named three-module --wfail build\n'
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$REVIEW/src/$BASIC" \
  > "$REVIEW/logs/basic-warning-fatal.log" 2>&1
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$REVIEW/src/$TARGET" \
  > "$REVIEW/logs/target-warning-fatal.log" 2>&1
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$REVIEW/src/$PI" \
  > "$REVIEW/logs/pi-warning-fatal.log" 2>&1
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$REVIEW/Consumer.lean" \
  > "$REVIEW/logs/consumer-warning-fatal.log" 2>&1
printf 'PASS all four exact-source warning-fatal replays\n'
python3 "$WRAP" --repo "$WT" lake env lean "$REVIEW/Axioms.lean" \
  > "$REVIEW/logs/public-signatures-and-axioms.log" 2>&1
test "$(rg -c 'depends on axioms' "$REVIEW/logs/public-signatures-and-axioms.log")" -eq 12
! rg -n 'sorryAx|Lean\.ofReduceBool|Lean\.ofReduceNat|Lean\.trustCompiler' \
  "$REVIEW/logs/public-signatures-and-axioms.log"
printf 'PASS 12 ordinary-import signature/axiom reports\n'
"$CHECKER" "$REVIEW/modules.txt" TauCeti "$WT/.lake/build/lib/lean" \
  > "$REVIEW/logs/native-axioms.log" 2>&1
rg -q '192 declaration\(s\); 0 violation\(s\)' "$REVIEW/logs/native-axioms.log"
printf 'PASS native LocalAxioms (192 declarations, zero violations)\n'
python3 "$WRAP" --repo "$WT" lake env lean --run "$REVIEW/ModuleSystemFocused.lean" \
  > "$REVIEW/logs/module-system-focused.log" 2>&1
rg -q 'all 3 TauCeti module\(s\) opt into the module system' \
  "$REVIEW/logs/module-system-focused.log"
printf 'PASS focused three-module module-system check\n'
python3 "$REVIEW/declaration_spans.py" "$REVIEW/src/$BASIC" "$REVIEW/src/$TARGET" \
  "$REVIEW/src/$PI" > "$REVIEW/logs/declaration-spans.log" 2>&1
rg -q 'maximum span: 13' "$REVIEW/logs/declaration-spans.log"
rg -q 'maximum span: 30' "$REVIEW/logs/declaration-spans.log"
rg -q 'maximum span: 45' "$REVIEW/logs/declaration-spans.log"
printf 'PASS declaration spans (maximum 13 Basic, 30 target, 45 Pi)\n'
df -h "$WT" > "$REVIEW/logs/df-before-lint.log"
test "$(df -Pk "$WT" | awk 'NR==2 {print $4}')" -ge $((10 * 1024 * 1024))
python3 "$WRAP" --repo "$WT" lake lint -- --base "$BASE" \
  > "$REVIEW/logs/scoped-lint.log" 2>&1
rg -q 'scope: scoped: against f60b3cef9889131e0b3317734347d3aeb5f7e9ca' \
  "$REVIEW/logs/scoped-lint.log"
rg -q 'local-lint: checked 3 changed module\(s\), 189 declarations' \
  "$REVIEW/logs/scoped-lint.log"
printf 'PASS exact-base scoped lint\n'
test "$(git -C "$WT" rev-parse HEAD)" = "$HEAD"
test -z "$(git -C "$WT" status --porcelain=v1)"
printf '%s  %s\n' \
  "$BASIC_HASH" "$WT/$BASIC" \
  "$TARGET_HASH" "$WT/$TARGET" \
  "$PI_HASH" "$WT/$PI" | sha256sum -c -
{
  date -u +'%Y-%m-%dT%H:%M:%SZ'
  git -C "$WT" status --short --branch
  git -C "$WT" rev-parse HEAD
  sha256sum "$WT/$BASIC" "$WT/$TARGET" "$WT/$PI"
  df -h "$WT"
} > "$REVIEW/logs/final-state.log"
printf 'COORDINATOR REVIEW CHECKS PASS\n'
