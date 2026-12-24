#!/usr/bin/env bash
set -euo pipefail
ROOT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo
WT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/verify-accessible-limit-theorem-alt
REVIEW="$ROOT/.scratch/coordinator-review-smy0vgrsm-m2"
WRAP="$ROOT/.skill/tauceti-contribute/scripts/tauceti.py"
BASE=c444a7adfe2e54e33b086c00d3ec8a8e5a851e48
HEAD=b625bc20a4c28da7cd16be5d8dc29216e1f4434e
FILES=(
  TauCeti/CategoryTheory/Presentable/CommonCardinal.lean
  TauCeti/CategoryTheory/Presentable/AccessibleLimitTheorem.lean
  TauCeti/CategoryTheory/Presentable/AccessibleLimitTheoremChecks.lean
  TauCeti/CategoryTheory/Presentable/AlgebraAccessible.lean
  TauCeti/CategoryTheory/Presentable/CoalgebraAccessible.lean
)
HASHES=(
  a20497492c692b3999f6ae41b6c1963eb5c2edca61e6f45e67eb7b9975a27faa
  0d46aeffcf0366e7075e8022b176205b601639966048a79a0ff8370a14ad0286
  421e6293909a3dd516d34dcaa8fd5b6ee9eadd1c8ffa9b262796353a2ecde9dc
  b70a40d777e100797c579361be18ffebd8cce29fe03f217f9b09493f9acda319
  70639c677031a5f114f60bf607587375fc8692ca7cd4b3bb1262138b40407bbe
)
LABELS=(common main checks algebra coalgebra)
MODULES=(
  TauCeti.CategoryTheory.Presentable.CommonCardinal
  TauCeti.CategoryTheory.Presentable.AccessibleLimitTheorem
  TauCeti.CategoryTheory.Presentable.AccessibleLimitTheoremChecks
  TauCeti.CategoryTheory.Presentable.AlgebraAccessible
  TauCeti.CategoryTheory.Presentable.CoalgebraAccessible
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
test "$(git -C "$WT" rev-parse HEAD^)" = "$BASE"
test "$(git -C "$WT" merge-base "$BASE" "$HEAD")" = "$BASE"
test -z "$(git -C "$WT" status --porcelain=v1)"
test "$(df -Pk "$WT" | awk 'NR==2 {print $4}')" -ge $((15 * 1024 * 1024))
for i in 0 1 2 3 4; do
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
printf 'PASS named five-module --wfail build\n'
for i in 0 1 2 3 4; do
  python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "${SRC[$i]}" \
    > "$REVIEW/logs/${LABELS[$i]}-warning-fatal.log" 2>&1
done
printf 'PASS all five exact-source warning-fatal replays\n'
python3 "$WRAP" --repo "$WT" lake env lean "$REVIEW/Axioms.lean" \
  > "$REVIEW/logs/public-signatures-and-axioms.log" 2>&1
test "$(rg -c 'depends on axioms' "$REVIEW/logs/public-signatures-and-axioms.log")" -eq 34
! rg -n 'sorryAx|Lean\.ofReduceBool|Lean\.ofReduceNat|Lean\.trustCompiler' \
  "$REVIEW/logs/public-signatures-and-axioms.log"
printf 'PASS 34 ordinary-import signature/axiom reports and all nine consumers\n'
"$CHECKER" "$REVIEW/modules.txt" TauCeti "$WT/.lake/build/lib/lean" \
  > "$REVIEW/logs/native-axioms.log" 2>&1
rg -q '97 declaration\(s\); 0 violation\(s\)' "$REVIEW/logs/native-axioms.log"
printf 'PASS native LocalAxioms (97 declarations, zero violations)\n'
python3 "$WRAP" --repo "$WT" lake env lean --run "$REVIEW/ModuleSystemFocused.lean" \
  > "$REVIEW/logs/module-system-focused.log" 2>&1
rg -q 'all 5 TauCeti module\(s\) opt into the module system' \
  "$REVIEW/logs/module-system-focused.log"
printf 'PASS focused five-module module-system check\n'
python3 "$REVIEW/declaration_spans.py" "${SRC[@]}" \
  > "$REVIEW/logs/declaration-spans.log" 2>&1
printf 'PASS declaration spans (all at most 50)\n'
df -h "$WT" > "$REVIEW/logs/df-before-lint.log"
test "$(df -Pk "$WT" | awk 'NR==2 {print $4}')" -ge $((10 * 1024 * 1024))
python3 "$WRAP" --repo "$WT" lake lint -- --base "$BASE" \
  > "$REVIEW/logs/scoped-lint.log" 2>&1
rg -q 'scope: scoped: against c444a7adfe2e54e33b086c00d3ec8a8e5a851e48' \
  "$REVIEW/logs/scoped-lint.log"
rg -q 'local-lint: checked 5 changed module\(s\), 95 declarations' \
  "$REVIEW/logs/scoped-lint.log"
printf 'PASS exact-base scoped lint\n'
test "$(git -C "$WT" rev-parse HEAD)" = "$HEAD"
test -z "$(git -C "$WT" status --porcelain=v1)"
for i in 0 1 2 3 4; do printf '%s  %s\n' "${HASHES[$i]}" "$WT/${FILES[$i]}"; done | sha256sum -c -
{
  date -u +'%Y-%m-%dT%H:%M:%SZ'
  git -C "$WT" status --short --branch
  git -C "$WT" rev-parse HEAD
  sha256sum "${WT_SRC[@]}"
  df -h "$WT"
} > "$REVIEW/logs/final-state.log"
printf 'COORDINATOR REVIEW CHECKS PASS\n'
