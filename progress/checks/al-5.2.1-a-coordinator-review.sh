#!/usr/bin/env bash
set -euo pipefail
ROOT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo
WT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/verify-coalgebra-accessible
REVIEW="$ROOT/.scratch/coordinator-review-smy0hdh8l-m1"
WRAP="$ROOT/.skill/tauceti-contribute/scripts/tauceti.py"
BASE=8782b72f1a1f16d9e2530f1e14201cc28317304f
HEAD=e165e644411e9d40a79567ffa95e7c8fee65bf18
TARGET=TauCeti/CategoryTheory/Presentable/CoalgebraAccessible.lean
JOINT=TauCeti/CategoryTheory/Presentable/JointEquifierAccessible.lean
TARGET_HASH=97b84e3c0f64aa2cb74c9e869c6a018c6cfdd79e15370faee30c0711878d9896
JOINT_HASH=b4eb0e26b1a0e6d028f3ac462538ce73e0b1a0a0d27fa4a5b19362422d8d8145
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
  "$TARGET_HASH" "$REVIEW/src/$TARGET" \
  "$JOINT_HASH" "$REVIEW/src/$JOINT" \
  "$TARGET_HASH" "$WT/$TARGET" \
  "$JOINT_HASH" "$WT/$JOINT" | sha256sum -c -
printf '%s\n' "$TARGET" "$JOINT" | sort > "$REVIEW/changed-files.txt"
git -C "$WT" diff --name-only "$BASE..$HEAD" | sort > "$REVIEW/actual-changed-files.txt"
cmp "$REVIEW/changed-files.txt" "$REVIEW/actual-changed-files.txt"
git -C "$WT" diff --check "$BASE..$HEAD"
! rg -n '^[[:space:]]*(meta|axiom)\b|\b(sorry|native_decide|set_option)\b' \
  "$REVIEW/src/$TARGET" "$REVIEW/src/$JOINT"
printf 'PASS exact commit, hashes, scope, and forbidden-construct scan\n'
python3 "$LONG_LINES" "$REVIEW/src/$TARGET" "$REVIEW/src/$JOINT" \
  > "$REVIEW/logs/long-lines.log" 2>&1
printf 'PASS actual long_lines.py\n'
df -h "$WT" > "$REVIEW/logs/df-before-build.log"
python3 "$WRAP" --repo "$WT" lake build --wfail \
  TauCeti.CategoryTheory.Presentable.CoalgebraAccessible \
  TauCeti.CategoryTheory.Presentable.JointEquifierAccessible \
  > "$REVIEW/logs/named-build.log" 2>&1
printf 'PASS named two-module --wfail build\n'
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$REVIEW/src/$TARGET" \
  > "$REVIEW/logs/target-warning-fatal.log" 2>&1
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$REVIEW/src/$JOINT" \
  > "$REVIEW/logs/joint-warning-fatal.log" 2>&1
printf 'PASS both exact-source warning-fatal replays\n'
python3 "$WRAP" --repo "$WT" lake env lean "$REVIEW/Axioms.lean" \
  > "$REVIEW/logs/public-signatures-and-axioms.log" 2>&1
test "$(rg -c 'depends on axioms' "$REVIEW/logs/public-signatures-and-axioms.log")" -eq 20
! rg -n 'sorryAx|Lean\.ofReduceBool|Lean\.ofReduceNat|Lean\.trustCompiler' \
  "$REVIEW/logs/public-signatures-and-axioms.log"
printf 'PASS 20 ordinary-import signature/axiom reports\n'
"$CHECKER" "$REVIEW/modules.txt" TauCeti "$WT/.lake/build/lib/lean" \
  > "$REVIEW/logs/native-axioms.log" 2>&1
rg -q '33 declaration\(s\); 0 violation\(s\)' "$REVIEW/logs/native-axioms.log"
printf 'PASS native LocalAxioms (33 declarations, zero violations)\n'
python3 "$WRAP" --repo "$WT" lake env lean --run "$REVIEW/ModuleSystemFocused.lean" \
  > "$REVIEW/logs/module-system-focused.log" 2>&1
rg -q 'all 2 TauCeti module\(s\) opt into the module system' \
  "$REVIEW/logs/module-system-focused.log"
printf 'PASS focused two-module module-system check\n'
python3 "$REVIEW/declaration_spans.py" "$REVIEW/src/$TARGET" "$REVIEW/src/$JOINT" \
  > "$REVIEW/logs/declaration-spans.log" 2>&1
rg -q 'maximum span: 38' "$REVIEW/logs/declaration-spans.log"
rg -q 'maximum span: 27' "$REVIEW/logs/declaration-spans.log"
printf 'PASS declaration spans (maximum 38 target, 27 joint)\n'
df -h "$WT" > "$REVIEW/logs/df-before-lint.log"
test "$(df -Pk "$WT" | awk 'NR==2 {print $4}')" -ge $((10 * 1024 * 1024))
python3 "$WRAP" --repo "$WT" lake lint -- --base "$BASE" \
  > "$REVIEW/logs/scoped-lint.log" 2>&1
rg -q 'scope: scoped: against 8782b72f1a1f16d9e2530f1e14201cc28317304f' \
  "$REVIEW/logs/scoped-lint.log"
rg -q 'local-lint: checked 2 changed module\(s\), 32 declarations' \
  "$REVIEW/logs/scoped-lint.log"
printf 'PASS exact-base scoped lint\n'
test "$(git -C "$WT" rev-parse HEAD)" = "$HEAD"
test -z "$(git -C "$WT" status --porcelain=v1)"
printf '%s  %s\n' \
  "$TARGET_HASH" "$WT/$TARGET" \
  "$JOINT_HASH" "$WT/$JOINT" | sha256sum -c -
{
  date -u +'%Y-%m-%dT%H:%M:%SZ'
  git -C "$WT" status --short --branch
  git -C "$WT" rev-parse HEAD
  sha256sum "$WT/$TARGET" "$WT/$JOINT"
  df -h "$WT"
} > "$REVIEW/logs/final-state.log"
printf 'COORDINATOR REVIEW CHECKS PASS\n'
