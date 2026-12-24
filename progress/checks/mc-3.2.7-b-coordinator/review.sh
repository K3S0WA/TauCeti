#!/usr/bin/env bash
set -euo pipefail
ROOT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo
WT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/verify-homotopy-cartesian-alt
REVIEW="$ROOT/.scratch/coordinator-review-smy1gghzg-m2"
WRAP="$ROOT/.skill/tauceti-contribute/scripts/tauceti.py"
BASE=8b1166b32e28407fae29e1a4ffc22de989b47a20
HEAD=7d2007d330310d350db499a73a5600d475545fb3
FILES=(
  TauCeti/CategoryTheory/Localization/HomotopyDerivedLimits.lean
  TauCeti/CategoryTheory/Localization/HomotopyLimitInvariance.lean
  TauCeti/AlgebraicTopology/ModelCategory/DerivedLimits.lean
  TauCeti/AlgebraicTopology/ModelCategory/Injective/Cospan.lean
  TauCeti/AlgebraicTopology/ModelCategory/HomotopyCartesian.lean
  TauCeti/AlgebraicTopology/ModelCategory/FibrantCospanGluing.lean
  TauCeti/AlgebraicTopology/ModelCategory/HomotopyCartesianPasting.lean
  TauCeti/AlgebraicTopology/ModelCategory/HomotopyCartesianConsumer.lean
)
HASHES=(
  d5c0fb952d47fbae31e9e2d2bb9aa6d426495acba0283f3173bc2768aec3d82a
  18b66aba9bbe8eb3f57068a2878f4738fe7f4eda2e8b5ed1370ade0816a43881
  214db2dbd8237dfab50a187e870c6d20de1aa28046154991b954366dae7637cb
  42da1dcc0e7b8bd5c7cac96595637c29de295e066e075bea0c4e32e703104509
  e9cd97497bfcc833628a8fb0333dfecd7b73213934d2a16a964be528451cb4c6
  2e2c924bd76e7cf3c13a7173898af87cc7bdcefff339cbd0484b6bd9f26eb6a9
  934a7b62c3e3f977204185b4da747b6b933e4cc8b45b830e3d8120ec592c3c25
  bf568c59b2c789d9381dc6eb2aa0b2472e131259d168793198d7487cdb7641e5
)
LABELS=(derived-limits-loc limit-invariance derived-limits-mc cospan main gluing pasting consumer)
MODULES=(
  TauCeti.CategoryTheory.Localization.HomotopyDerivedLimits
  TauCeti.CategoryTheory.Localization.HomotopyLimitInvariance
  TauCeti.AlgebraicTopology.ModelCategory.DerivedLimits
  TauCeti.AlgebraicTopology.ModelCategory.Injective.Cospan
  TauCeti.AlgebraicTopology.ModelCategory.HomotopyCartesian
  TauCeti.AlgebraicTopology.ModelCategory.FibrantCospanGluing
  TauCeti.AlgebraicTopology.ModelCategory.HomotopyCartesianPasting
  TauCeti.AlgebraicTopology.ModelCategory.HomotopyCartesianConsumer
)
CHECKER="$ROOT/../.cache/tauceti/local-axioms/415af1829f155d3599f8b15b6f1f981c66c7cdba769d906fb9d23a35fc04707e"
LONG_LINES="$ROOT/../.cache/uv/git-v2/checkouts/b7be95417f7fc7fa/c00ad20/tauceti_tools/assets/scripts/long_lines.py"
export TMPDIR="$ROOT/.scratch"
cd "$ROOT"
{ date -u +'%Y-%m-%dT%H:%M:%SZ'; df -h "$WT"; git -C "$WT" status --short --branch; git -C "$WT" rev-parse HEAD; } > "$REVIEW/logs/df-before.log"
test "$(git -C "$WT" rev-parse HEAD)" = "$HEAD"
test "$(git -C "$WT" rev-list --count "$BASE..$HEAD")" -eq 7
test -z "$(git -C "$WT" rev-list --merges "$BASE..$HEAD")"
test "$(git -C "$WT" merge-base "$BASE" "$HEAD")" = "$BASE"
test -z "$(git -C "$WT" status --porcelain=v1)"
test "$(df -Pk "$WT" | awk 'NR==2 {print $4}')" -ge $((15 * 1024 * 1024))
for i in "${!FILES[@]}"; do
  printf '%s  %s\n' "${HASHES[$i]}" "$REVIEW/src/${FILES[$i]}"
  printf '%s  %s\n' "${HASHES[$i]}" "$WT/${FILES[$i]}"
done | sha256sum -c -
printf '%s\n' "${FILES[@]}" | sort > "$REVIEW/changed-files.txt"
git -C "$WT" diff --name-only "$BASE..$HEAD" | sort > "$REVIEW/actual-changed-files.txt"
cmp "$REVIEW/changed-files.txt" "$REVIEW/actual-changed-files.txt"
git -C "$WT" diff --check "$BASE..$HEAD"
SRC=(); WT_SRC=(); for f in "${FILES[@]}"; do SRC+=("$REVIEW/src/$f"); WT_SRC+=("$WT/$f"); done
! rg -n '^[[:space:]]*(meta|axiom)\b|\b(sorry|native_decide|set_option)\b' "${SRC[@]}"
for f in "${WT_SRC[@]}"; do test "$(wc -l < "$f")" -lt 1250; done
printf 'PASS exact commit, hashes, scope, file caps, and forbidden-construct scan\n'
python3 "$LONG_LINES" "${WT_SRC[@]}" > "$REVIEW/logs/long-lines.log" 2>&1
printf 'PASS actual long_lines.py\n'
df -h "$WT" > "$REVIEW/logs/df-before-build.log"
python3 "$WRAP" --repo "$WT" lake build --wfail "${MODULES[@]}" > "$REVIEW/logs/named-build.log" 2>&1
printf 'PASS named eight-module --wfail build\n'
for i in "${!SRC[@]}"; do
  python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "${SRC[$i]}" > "$REVIEW/logs/${LABELS[$i]}-warning-fatal.log" 2>&1
done
printf 'PASS all eight exact-source warning-fatal replays\n'
python3 "$WRAP" --repo "$WT" lake env lean "$REVIEW/PublicAPI.lean" > "$REVIEW/logs/public-signatures-and-axioms.log" 2>&1
test "$(rg -c 'depends on axioms' "$REVIEW/logs/public-signatures-and-axioms.log")" -eq 23
! rg -n 'sorryAx|Lean\.ofReduceBool|Lean\.ofReduceNat|Lean\.trustCompiler' "$REVIEW/logs/public-signatures-and-axioms.log"
printf 'PASS 23 ordinary-import signature/axiom reports\n'
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$REVIEW/CoordinatorConsumers.lean" > "$REVIEW/logs/coordinator-consumers.log" 2>&1
printf 'PASS independent forward/backward rectangle consumers\n'
"$CHECKER" "$REVIEW/modules.txt" TauCeti "$WT/.lake/build/lib/lean" > "$REVIEW/logs/native-axioms.log" 2>&1
rg -q '221 declaration\(s\); 0 violation\(s\)' "$REVIEW/logs/native-axioms.log"
printf 'PASS native LocalAxioms (221 declarations, zero violations)\n'
python3 "$WRAP" --repo "$WT" lake env lean --run "$REVIEW/ModuleSystemFocused.lean" > "$REVIEW/logs/module-system-focused.log" 2>&1
rg -q 'all 8 TauCeti module\(s\) opt into the module system' "$REVIEW/logs/module-system-focused.log"
printf 'PASS focused eight-module module-system check\n'
python3 "$REVIEW/declaration_spans.py" "${SRC[@]}" > "$REVIEW/logs/declaration-spans.log" 2>&1
printf 'PASS declaration spans (all at most 50)\n'
df -h "$WT" > "$REVIEW/logs/df-before-lint.log"
test "$(df -Pk "$WT" | awk 'NR==2 {print $4}')" -ge $((10 * 1024 * 1024))
python3 "$WRAP" --repo "$WT" lake lint -- --base "$BASE" > "$REVIEW/logs/scoped-lint.log" 2>&1
rg -q 'scope: scoped: against 8b1166b32e28407fae29e1a4ffc22de989b47a20' "$REVIEW/logs/scoped-lint.log"
rg -q 'local-lint: checked 8 changed module\(s\), 220 declarations' "$REVIEW/logs/scoped-lint.log"
printf 'PASS exact-base scoped lint\n'
test "$(git -C "$WT" rev-parse HEAD)" = "$HEAD"
test -z "$(git -C "$WT" status --porcelain=v1)"
for i in "${!FILES[@]}"; do printf '%s  %s\n' "${HASHES[$i]}" "$WT/${FILES[$i]}"; done | sha256sum -c -
{ date -u +'%Y-%m-%dT%H:%M:%SZ'; git -C "$WT" status --short --branch; git -C "$WT" rev-parse HEAD; sha256sum "${WT_SRC[@]}"; df -h "$WT"; } > "$REVIEW/logs/final-state.log"
printf 'COORDINATOR REVIEW CHECKS PASS\n'
