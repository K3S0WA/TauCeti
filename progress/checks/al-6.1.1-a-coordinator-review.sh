#!/usr/bin/env bash
set -euo pipefail
ROOT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo
WT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/verify-accessible-limit-theorem
REVIEW="$ROOT/.scratch/coordinator-review-smy0vgrsm-m1"
WRAP="$ROOT/.skill/tauceti-contribute/scripts/tauceti.py"
BASE=c444a7adfe2e54e33b086c00d3ec8a8e5a851e48
HEAD=6aebb05153bda318e837d9a58312434080420ee2
FILES=(
  TauCeti/CategoryTheory/Inserter/AccessibleLimits.lean
  TauCeti/CategoryTheory/Presentable/EquifierAccessible.lean
  TauCeti/CategoryTheory/Limits/Shapes/Pullback/Categorical/AccessibleLimits.lean
  TauCeti/CategoryTheory/Presentable/AlgebraAccessible.lean
  TauCeti/CategoryTheory/Presentable/CoalgebraAccessible.lean
  TauCeti/CategoryTheory/Presentable/AccessibleLimitTheoremChecks.lean
)
HASHES=(
  3a314b1be620af5e2047004a9245aa3217ec091031b563f7566be9993f2c12fa
  6577b3aef68b58d591c33f294f430b8cd25e7b214aaacb3d0dbdea8fa5bc854d
  22a70b340abf5ff450d1cf44783bf9f7650e018445968a857dc95dfc3689db22
  ecccb8cd24388709e9bf70a7b8745642682f6622acd3c1a8ae6b8e0b972e4b5a
  c8d0b2a4dca31450b9ce1ecbe4f6777ec931d9926cd3711de0486aefc13df9b1
  8f3e45b292b7a2d361e776072694c17220d059994d893b003cbe6c5ac115227c
)
LABELS=(inserter equifier pullback algebra coalgebra checks)
MODULES=(
  TauCeti.CategoryTheory.Inserter.AccessibleLimits
  TauCeti.CategoryTheory.Presentable.EquifierAccessible
  TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.AccessibleLimits
  TauCeti.CategoryTheory.Presentable.AlgebraAccessible
  TauCeti.CategoryTheory.Presentable.CoalgebraAccessible
  TauCeti.CategoryTheory.Presentable.AccessibleLimitTheoremChecks
)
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
test "$(git -C "$WT" rev-list --count "$BASE..$HEAD")" -eq 2
test -z "$(git -C "$WT" rev-list --merges "$BASE..$HEAD")"
test "$(git -C "$WT" merge-base "$BASE" "$HEAD")" = "$BASE"
test -z "$(git -C "$WT" status --porcelain=v1)"
test "$(df -Pk "$WT" | awk 'NR==2 {print $4}')" -ge $((15 * 1024 * 1024))
for i in 0 1 2 3 4 5; do
  printf '%s  %s\n' "${HASHES[$i]}" "$REVIEW/src/${FILES[$i]}"
  printf '%s  %s\n' "${HASHES[$i]}" "$WT/${FILES[$i]}"
done | sha256sum -c -
printf '%s\n' "${FILES[@]}" | sort > "$REVIEW/changed-files.txt"
git -C "$WT" diff --name-only "$BASE..$HEAD" | sort > "$REVIEW/actual-changed-files.txt"
cmp "$REVIEW/changed-files.txt" "$REVIEW/actual-changed-files.txt"
git -C "$WT" diff --check "$BASE..$HEAD"
SRC=(); WT_SRC=()
for f in "${FILES[@]}"; do SRC+=("$REVIEW/src/$f"); WT_SRC+=("$WT/$f"); done
! rg -n '^[[:space:]]*(meta|axiom)\b|\b(sorry|native_decide|set_option)\b' "${SRC[@]}"
printf 'PASS exact commit, hashes, scope, and forbidden-construct scan\n'
python3 "$LONG_LINES" "${WT_SRC[@]}" > "$REVIEW/logs/long-lines.log" 2>&1
printf 'PASS actual long_lines.py\n'
df -h "$WT" > "$REVIEW/logs/df-before-build.log"
python3 "$WRAP" --repo "$WT" lake build --wfail "${MODULES[@]}" \
  > "$REVIEW/logs/named-build.log" 2>&1
printf 'PASS named six-module --wfail build\n'
for i in 0 1 2 3 4 5; do
  python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "${SRC[$i]}" \
    > "$REVIEW/logs/${LABELS[$i]}-warning-fatal.log" 2>&1
done
printf 'PASS all six exact-source warning-fatal replays\n'
python3 "$WRAP" --repo "$WT" lake env lean "$REVIEW/Axioms.lean" \
  > "$REVIEW/logs/public-signatures-and-axioms.log" 2>&1
test "$(rg -c 'depends on axioms' "$REVIEW/logs/public-signatures-and-axioms.log")" -eq 28
! rg -n 'sorryAx|Lean\.ofReduceBool|Lean\.ofReduceNat|Lean\.trustCompiler' \
  "$REVIEW/logs/public-signatures-and-axioms.log"
printf 'PASS 28 ordinary-import signature/axiom reports and all nine consumers\n'
"$CHECKER" "$REVIEW/modules.txt" TauCeti "$WT/.lake/build/lib/lean" \
  > "$REVIEW/logs/native-axioms.log" 2>&1
rg -q '216 declaration\(s\); 0 violation\(s\)' "$REVIEW/logs/native-axioms.log"
printf 'PASS native LocalAxioms (216 declarations, zero violations)\n'
python3 "$WRAP" --repo "$WT" lake env lean --run "$REVIEW/ModuleSystemFocused.lean" \
  > "$REVIEW/logs/module-system-focused.log" 2>&1
rg -q 'all 6 TauCeti module\(s\) opt into the module system' \
  "$REVIEW/logs/module-system-focused.log"
printf 'PASS focused six-module module-system check\n'
python3 "$REVIEW/declaration_spans.py" "${SRC[@]}" \
  > "$REVIEW/logs/declaration-spans.log" 2>&1
printf 'PASS declaration spans (all at most 50)\n'
df -h "$WT" > "$REVIEW/logs/df-before-lint.log"
test "$(df -Pk "$WT" | awk 'NR==2 {print $4}')" -ge $((10 * 1024 * 1024))
python3 "$WRAP" --repo "$WT" lake lint -- --base "$BASE" \
  > "$REVIEW/logs/scoped-lint.log" 2>&1
rg -q 'scope: scoped: against c444a7adfe2e54e33b086c00d3ec8a8e5a851e48' \
  "$REVIEW/logs/scoped-lint.log"
rg -q 'local-lint: checked 6 changed module\(s\), 214 declarations' \
  "$REVIEW/logs/scoped-lint.log"
printf 'PASS exact-base scoped lint\n'
test "$(git -C "$WT" rev-parse HEAD)" = "$HEAD"
test -z "$(git -C "$WT" status --porcelain=v1)"
for i in 0 1 2 3 4 5; do printf '%s  %s\n' "${HASHES[$i]}" "$WT/${FILES[$i]}"; done | sha256sum -c -
{
  date -u +'%Y-%m-%dT%H:%M:%SZ'
  git -C "$WT" status --short --branch
  git -C "$WT" rev-parse HEAD
  sha256sum "${WT_SRC[@]}"
  df -h "$WT"
} > "$REVIEW/logs/final-state.log"
printf 'COORDINATOR REVIEW CHECKS PASS\n'
