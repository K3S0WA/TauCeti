#!/usr/bin/env bash
set -euo pipefail
ROOT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo
WT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/verify-homotopy-colimit-quillen
REVIEW="$ROOT/.scratch/coordinator-review-smy0o9c2c-m1"
WRAP="$ROOT/.skill/tauceti-contribute/scripts/tauceti.py"
BASE=c4d4a5bba25aa047e56d6c2f90dc3b57a8abc3a8
HEAD=23f866cf48a31756b86991400a8fc435be84c4ee
BROWN=TauCeti/AlgebraicTopology/ModelCategory/Brown.lean
TARGET=TauCeti/AlgebraicTopology/ModelCategory/DerivedColimits.lean
CONSUMER=TauCeti/AlgebraicTopology/ModelCategory/DerivedColimitsConsumer.lean
QUILLEN=TauCeti/AlgebraicTopology/ModelCategory/Quillen.lean
BROWN_HASH=fee7c6917e4045a55b7ae61143efd34ef31bb7cbc91242768a6a96d06c9c8120
TARGET_HASH=839e7b059e5d4c1f98c0548d3c4c9b6cad4a5ea6487df51ef44d9eea9737be8a
CONSUMER_HASH=4ecface09c12da413ee3c8e3d4627c5fe2e77f9a132caeea426cfedebcd2c32b
QUILLEN_HASH=7aa90734bd2c0dbf62d39ee1e8e4e8f6f59d98ac1369771a316fd1c162ea8794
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
  "$BROWN_HASH" "$REVIEW/src/$BROWN" \
  "$TARGET_HASH" "$REVIEW/src/$TARGET" \
  "$CONSUMER_HASH" "$REVIEW/src/$CONSUMER" \
  "$QUILLEN_HASH" "$REVIEW/src/$QUILLEN" \
  "$BROWN_HASH" "$WT/$BROWN" \
  "$TARGET_HASH" "$WT/$TARGET" \
  "$CONSUMER_HASH" "$WT/$CONSUMER" \
  "$QUILLEN_HASH" "$WT/$QUILLEN" | sha256sum -c -
printf '%s\n' "$BROWN" "$TARGET" "$CONSUMER" "$QUILLEN" | sort > "$REVIEW/changed-files.txt"
git -C "$WT" diff --name-only "$BASE..$HEAD" | sort > "$REVIEW/actual-changed-files.txt"
cmp "$REVIEW/changed-files.txt" "$REVIEW/actual-changed-files.txt"
git -C "$WT" diff --check "$BASE..$HEAD"
! rg -n '^[[:space:]]*(meta|axiom)\b|\b(sorry|native_decide|set_option)\b' \
  "$REVIEW/src/$BROWN" "$REVIEW/src/$TARGET" "$REVIEW/src/$CONSUMER" "$REVIEW/src/$QUILLEN"
printf 'PASS exact commit, hashes, scope, and forbidden-construct scan\n'
python3 "$LONG_LINES" "$REVIEW/src/$BROWN" "$REVIEW/src/$TARGET" "$REVIEW/src/$CONSUMER" \
  "$REVIEW/src/$QUILLEN" > "$REVIEW/logs/long-lines.log" 2>&1
printf 'PASS actual long_lines.py\n'
df -h "$WT" > "$REVIEW/logs/df-before-build.log"
python3 "$WRAP" --repo "$WT" lake build --wfail \
  TauCeti.AlgebraicTopology.ModelCategory.Brown \
  TauCeti.AlgebraicTopology.ModelCategory.DerivedColimits \
  TauCeti.AlgebraicTopology.ModelCategory.DerivedColimitsConsumer \
  TauCeti.AlgebraicTopology.ModelCategory.Quillen \
  > "$REVIEW/logs/named-build.log" 2>&1
printf 'PASS named four-module --wfail build\n'
for pair in "BROWN:$BROWN" "TARGET:$TARGET" "CONSUMER:$CONSUMER" "QUILLEN:$QUILLEN"; do
  name=${pair%%:*}; file=${pair#*:}
  python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$REVIEW/src/$file" \
    > "$REVIEW/logs/${name,,}-warning-fatal.log" 2>&1
done
printf 'PASS all four exact-source warning-fatal replays\n'
python3 "$WRAP" --repo "$WT" lake env lean "$REVIEW/Axioms.lean" \
  > "$REVIEW/logs/public-signatures-and-axioms.log" 2>&1
test "$(rg -c 'depends on axioms' "$REVIEW/logs/public-signatures-and-axioms.log")" -eq 9
! rg -n 'sorryAx|Lean\.ofReduceBool|Lean\.ofReduceNat|Lean\.trustCompiler' \
  "$REVIEW/logs/public-signatures-and-axioms.log"
printf 'PASS 9 ordinary-import signature/axiom reports\n'
"$CHECKER" "$REVIEW/modules.txt" TauCeti "$WT/.lake/build/lib/lean" \
  > "$REVIEW/logs/native-axioms.log" 2>&1
rg -q '113 declaration\(s\); 0 violation\(s\)' "$REVIEW/logs/native-axioms.log"
printf 'PASS native LocalAxioms (113 declarations, zero violations)\n'
python3 "$WRAP" --repo "$WT" lake env lean --run "$REVIEW/ModuleSystemFocused.lean" \
  > "$REVIEW/logs/module-system-focused.log" 2>&1
rg -q 'all 4 TauCeti module\(s\) opt into the module system' \
  "$REVIEW/logs/module-system-focused.log"
printf 'PASS focused four-module module-system check\n'
python3 "$REVIEW/declaration_spans.py" "$REVIEW/src/$BROWN" "$REVIEW/src/$TARGET" \
  "$REVIEW/src/$CONSUMER" "$REVIEW/src/$QUILLEN" > "$REVIEW/logs/declaration-spans.log" 2>&1
printf 'PASS declaration spans (all at most 50)\n'
df -h "$WT" > "$REVIEW/logs/df-before-lint.log"
test "$(df -Pk "$WT" | awk 'NR==2 {print $4}')" -ge $((10 * 1024 * 1024))
python3 "$WRAP" --repo "$WT" lake lint -- --base "$BASE" \
  > "$REVIEW/logs/scoped-lint.log" 2>&1
rg -q 'scope: scoped: against c4d4a5bba25aa047e56d6c2f90dc3b57a8abc3a8' \
  "$REVIEW/logs/scoped-lint.log"
rg -q 'local-lint: checked 4 changed module\(s\), 113 declarations' \
  "$REVIEW/logs/scoped-lint.log"
printf 'PASS exact-base scoped lint\n'
test "$(git -C "$WT" rev-parse HEAD)" = "$HEAD"
test -z "$(git -C "$WT" status --porcelain=v1)"
printf '%s  %s\n' \
  "$BROWN_HASH" "$WT/$BROWN" \
  "$TARGET_HASH" "$WT/$TARGET" \
  "$CONSUMER_HASH" "$WT/$CONSUMER" \
  "$QUILLEN_HASH" "$WT/$QUILLEN" | sha256sum -c -
{
  date -u +'%Y-%m-%dT%H:%M:%SZ'
  git -C "$WT" status --short --branch
  git -C "$WT" rev-parse HEAD
  sha256sum "$WT/$BROWN" "$WT/$TARGET" "$WT/$CONSUMER" "$WT/$QUILLEN"
  df -h "$WT"
} > "$REVIEW/logs/final-state.log"
printf 'COORDINATOR REVIEW CHECKS PASS\n'
