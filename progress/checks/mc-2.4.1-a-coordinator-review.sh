#!/usr/bin/env bash
set -euo pipefail
ROOT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo
WT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/verify-quillen-bifunctor
REVIEW="$ROOT/.scratch/coordinator-review-smy0lq0nr-m1"
WRAP="$ROOT/.skill/tauceti-contribute/scripts/tauceti.py"
BASE=c85f85405a3030f2d58446004a06e89ac7b2c0f2
HEAD=a456081cd8b39e40cf26014b2d45ad4d9067e76f
CORE=TauCeti/AlgebraicTopology/ModelCategory/QuillenBifunctor.lean
CONSUMER=TauCeti/AlgebraicTopology/ModelCategory/QuillenBifunctorConsumer.lean
CORE_HASH=d583c3a0585d4ea18164564a0019fc100bef3ea249f92a42e2eabd7b427c0297
CONSUMER_HASH=c7fce5bde55f4720a69d1be0d6a4a860ef4b447fc62578a1d5a5490c58f6f892
PUBLIC_HASH=a059e26c048e59a755697b72fce88bfc78244ab214c9e7b70f8292f26be290af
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
  "$PUBLIC_HASH" "$REVIEW/PublicChecks.lean" \
  "$CORE_HASH" "$WT/$CORE" \
  "$CONSUMER_HASH" "$WT/$CONSUMER" | sha256sum -c -
printf '%s\n' "$CORE" "$CONSUMER" | sort > "$REVIEW/changed-files.txt"
git -C "$WT" diff --name-only "$BASE..$HEAD" | sort > "$REVIEW/actual-changed-files.txt"
cmp "$REVIEW/changed-files.txt" "$REVIEW/actual-changed-files.txt"
git -C "$WT" diff --check "$BASE..$HEAD"
! rg -n '^[[:space:]]*(meta|axiom)\b|\b(sorry|native_decide|set_option)\b' \
  "$REVIEW/src/$CORE" "$REVIEW/src/$CONSUMER"
printf 'PASS exact commit, hashes, scope, and forbidden-construct scan\n'
python3 "$LONG_LINES" "$REVIEW/src/$CORE" "$REVIEW/src/$CONSUMER" \
  > "$REVIEW/logs/long-lines.log" 2>&1
printf 'PASS actual long_lines.py\n'
df -h "$WT" > "$REVIEW/logs/df-before-build.log"
python3 "$WRAP" --repo "$WT" lake build --wfail \
  TauCeti.AlgebraicTopology.ModelCategory.QuillenBifunctor \
  TauCeti.AlgebraicTopology.ModelCategory.QuillenBifunctorConsumer \
  > "$REVIEW/logs/named-build.log" 2>&1
printf 'PASS named two-module --wfail build\n'
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$REVIEW/src/$CORE" \
  > "$REVIEW/logs/core-warning-fatal.log" 2>&1
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$REVIEW/src/$CONSUMER" \
  > "$REVIEW/logs/consumer-warning-fatal.log" 2>&1
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$REVIEW/PublicChecks.lean" \
  > "$REVIEW/logs/public-checks.log" 2>&1
printf 'PASS both source and public warning-fatal replays\n'
test "$(rg -c 'depends on axioms' "$REVIEW/logs/public-checks.log")" -eq 15
! rg -n 'sorryAx|Lean\.ofReduceBool|Lean\.ofReduceNat|Lean\.trustCompiler' \
  "$REVIEW/logs/public-checks.log"
rg -q '^IsLeftQuillenBifunctor.isLeftQuillen_obj' "$REVIEW/logs/public-checks.log"
rg -q '^IsLeftQuillenBifunctor.isLeftQuillen_flip_obj' "$REVIEW/logs/public-checks.log"
printf 'PASS 15 axiom reports and both fixed-variable instance syntheses\n'
"$CHECKER" "$REVIEW/modules.txt" TauCeti "$WT/.lake/build/lib/lean" \
  > "$REVIEW/logs/native-axioms.log" 2>&1
rg -q '30 declaration\(s\); 0 violation\(s\)' "$REVIEW/logs/native-axioms.log"
printf 'PASS native LocalAxioms (30 declarations, zero violations)\n'
python3 "$WRAP" --repo "$WT" lake env lean --run "$REVIEW/ModuleSystemFocused.lean" \
  > "$REVIEW/logs/module-system-focused.log" 2>&1
rg -q 'all 2 TauCeti module\(s\) opt into the module system' \
  "$REVIEW/logs/module-system-focused.log"
printf 'PASS focused two-module module-system check\n'
python3 "$REVIEW/declaration_spans.py" "$REVIEW/src/$CORE" "$REVIEW/src/$CONSUMER" \
  > "$REVIEW/logs/declaration-spans.log" 2>&1
rg -q 'maximum span: 20' "$REVIEW/logs/declaration-spans.log"
printf 'PASS declaration spans (maximum 20)\n'
df -h "$WT" > "$REVIEW/logs/df-before-lint.log"
test "$(df -Pk "$WT" | awk 'NR==2 {print $4}')" -ge $((10 * 1024 * 1024))
python3 "$WRAP" --repo "$WT" lake lint -- --base "$BASE" \
  > "$REVIEW/logs/scoped-lint.log" 2>&1
rg -q 'scope: scoped: against c85f85405a3030f2d58446004a06e89ac7b2c0f2' \
  "$REVIEW/logs/scoped-lint.log"
rg -q 'local-lint: checked 2 changed module\(s\), 30 declarations' \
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
