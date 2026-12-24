#!/usr/bin/env bash
set -euo pipefail
ROOT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo
WT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/verify-cocartesian-pushout-alt
REVIEW="$ROOT/.scratch/coordinator-review-smy0ygp1s-m2"
WRAP="$ROOT/.skill/tauceti-contribute/scripts/tauceti.py"
BASE=8114f0a3cf3983666de442553cbc6ec9f0419495
HEAD=707779ef6f8321db7948efac2c3178831618268f
FILES=(TauCeti/AlgebraicTopology/ModelCategory/HomotopyCocartesianPushout.lean TauCeti/AlgebraicTopology/ModelCategory/HomotopyCocartesianPushoutConsumer.lean)
HASHES=(232c62595bbfe83cd3005ca36ec0fa8c66427dbdfab46ce335ac68d45946c2de c29d4709a3cecffee87a06bf1d540e271db283ec6e9b6569a1511cdaaa74c734)
LABELS=(main consumer)
MODULES=(TauCeti.AlgebraicTopology.ModelCategory.HomotopyCocartesianPushout TauCeti.AlgebraicTopology.ModelCategory.HomotopyCocartesianPushoutConsumer)
CHECKER="$ROOT/../.cache/tauceti/local-axioms/415af1829f155d3599f8b15b6f1f981c66c7cdba769d906fb9d23a35fc04707e"
LONG_LINES="$ROOT/../.cache/uv/git-v2/checkouts/b7be95417f7fc7fa/c00ad20/tauceti_tools/assets/scripts/long_lines.py"
export TMPDIR="$ROOT/.scratch"
cd "$ROOT"
{ date -u +'%Y-%m-%dT%H:%M:%SZ'; df -h "$WT"; git -C "$WT" status --short --branch; git -C "$WT" rev-parse HEAD; } > "$REVIEW/logs/df-before.log"
test "$(git -C "$WT" rev-parse HEAD)" = "$HEAD"
test "$(git -C "$WT" rev-parse HEAD^)" = "$BASE"
test "$(git -C "$WT" merge-base "$BASE" "$HEAD")" = "$BASE"
test -z "$(git -C "$WT" status --porcelain=v1)"
test "$(df -Pk "$WT" | awk 'NR==2 {print $4}')" -ge $((15 * 1024 * 1024))
for i in 0 1; do
  printf '%s  %s\n' "${HASHES[$i]}" "$REVIEW/src/${FILES[$i]}"
  printf '%s  %s\n' "${HASHES[$i]}" "$WT/${FILES[$i]}"
done | sha256sum -c -
printf '%s\n' "${FILES[@]}" | sort > "$REVIEW/changed-files.txt"
git -C "$WT" diff --name-only "$BASE..$HEAD" | sort > "$REVIEW/actual-changed-files.txt"
cmp "$REVIEW/changed-files.txt" "$REVIEW/actual-changed-files.txt"
git -C "$WT" diff --check "$BASE..$HEAD"
SRC=(); WT_SRC=(); for f in "${FILES[@]}"; do SRC+=("$REVIEW/src/$f"); WT_SRC+=("$WT/$f"); done
! rg -n '^[[:space:]]*(meta|axiom)\b|\b(sorry|native_decide|set_option)\b' "${SRC[@]}"
printf 'PASS exact commit, hashes, scope, and forbidden-construct scan\n'
python3 "$LONG_LINES" "${WT_SRC[@]}" > "$REVIEW/logs/long-lines.log" 2>&1
printf 'PASS actual long_lines.py\n'
df -h "$WT" > "$REVIEW/logs/df-before-build.log"
python3 "$WRAP" --repo "$WT" lake build --wfail "${MODULES[@]}" > "$REVIEW/logs/named-build.log" 2>&1
printf 'PASS named two-module --wfail build\n'
for i in 0 1; do
  python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "${SRC[$i]}" > "$REVIEW/logs/${LABELS[$i]}-warning-fatal.log" 2>&1
done
printf 'PASS both exact-source warning-fatal replays\n'
python3 "$WRAP" --repo "$WT" lake env lean "$REVIEW/Axioms.lean" > "$REVIEW/logs/public-signatures-and-axioms.log" 2>&1
test "$(rg -c 'depends on axioms' "$REVIEW/logs/public-signatures-and-axioms.log")" -eq 29
! rg -n 'sorryAx|Lean\.ofReduceBool|Lean\.ofReduceNat|Lean\.trustCompiler' "$REVIEW/logs/public-signatures-and-axioms.log"
printf 'PASS 29 ordinary-import signature/axiom reports and all consumers\n'
"$CHECKER" "$REVIEW/modules.txt" TauCeti "$WT/.lake/build/lib/lean" > "$REVIEW/logs/native-axioms.log" 2>&1
rg -q '55 declaration\(s\); 0 violation\(s\)' "$REVIEW/logs/native-axioms.log"
printf 'PASS native LocalAxioms (55 declarations, zero violations)\n'
python3 "$WRAP" --repo "$WT" lake env lean --run "$REVIEW/ModuleSystemFocused.lean" > "$REVIEW/logs/module-system-focused.log" 2>&1
rg -q 'all 2 TauCeti module\(s\) opt into the module system' "$REVIEW/logs/module-system-focused.log"
printf 'PASS focused two-module module-system check\n'
python3 "$REVIEW/declaration_spans.py" "${SRC[@]}" > "$REVIEW/logs/declaration-spans.log" 2>&1
printf 'PASS declaration spans (all at most 50)\n'
df -h "$WT" > "$REVIEW/logs/df-before-lint.log"
test "$(df -Pk "$WT" | awk 'NR==2 {print $4}')" -ge $((10 * 1024 * 1024))
python3 "$WRAP" --repo "$WT" lake lint -- --base "$BASE" > "$REVIEW/logs/scoped-lint.log" 2>&1
rg -q 'scope: scoped: against 8114f0a3cf3983666de442553cbc6ec9f0419495' "$REVIEW/logs/scoped-lint.log"
rg -q 'local-lint: checked 2 changed module\(s\), 54 declarations' "$REVIEW/logs/scoped-lint.log"
printf 'PASS exact-base scoped lint\n'
test "$(git -C "$WT" rev-parse HEAD)" = "$HEAD"
test -z "$(git -C "$WT" status --porcelain=v1)"
for i in 0 1; do printf '%s  %s\n' "${HASHES[$i]}" "$WT/${FILES[$i]}"; done | sha256sum -c -
{ date -u +'%Y-%m-%dT%H:%M:%SZ'; git -C "$WT" status --short --branch; git -C "$WT" rev-parse HEAD; sha256sum "${WT_SRC[@]}"; df -h "$WT"; } > "$REVIEW/logs/final-state.log"
printf 'COORDINATOR REVIEW CHECKS PASS\n'
