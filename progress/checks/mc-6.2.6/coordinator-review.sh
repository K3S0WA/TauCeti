#!/usr/bin/env bash
set -euo pipefail
ROOT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo
WT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/verify-functor-tensor
S="$ROOT/.scratch/coordinator-review-mc-6.2.6-7a2d5384"
LOGS="$S/logs"
WRAP="$ROOT/.skill/tauceti-contribute/scripts/tauceti.py"
BASE=42bc9abaeb9a58d7a92ad2c1a71b0890caed0832
HEAD=7a2d5384fad2206cd77eb8a66eee2391487411ab
CHECKER="$ROOT/../.cache/tauceti/local-axioms/415af1829f155d3599f8b15b6f1f981c66c7cdba769d906fb9d23a35fc04707e"
LONG_LINES="$ROOT/../.cache/uv/git-v2/checkouts/b7be95417f7fc7fa/c00ad20/tauceti_tools/assets/scripts/long_lines.py"
export TMPDIR="$ROOT/.scratch"
mkdir -p "$LOGS"
: > "$LOGS/df-checks.log"
df_gate() {
  local label="$1" available
  available=$(df -Pk "$WT" | tail -1 | tr -s ' ' | cut -d' ' -f4)
  { date -u +'%Y-%m-%dT%H:%M:%SZ'; echo "$label: $available KiB available"; df -h "$WT"; } \
    | tee -a "$LOGS/df-checks.log"
  test "$available" -ge $((15 * 1024 * 1024))
}
cd "$WT"
df_gate 'exact-head audit start'
test "$(git rev-parse HEAD)" = "$HEAD"
test "$(git merge-base HEAD "$BASE")" = "$BASE"
test "$(git branch --show-current)" = mc/functor-tensor
test -z "$(git status --porcelain=v1)"
test "$(git show -s --format='%an <%ae>' HEAD)" = 'K3S0WA <40498367+K3S0WA@users.noreply.github.com>'
git diff --name-only "$BASE..$HEAD" | sort > "$S/actual-files.txt"
cmp "$S/expected-files.txt" "$S/actual-files.txt"
git diff --check "$BASE..$HEAD"
test "$(git diff --shortstat "$BASE..$HEAD")" = ' 3 files changed, 849 insertions(+), 5 deletions(-)'
while IFS= read -r file; do
  cmp <(git show "$HEAD:$file") "$WT/$file"
  cmp "$WT/$file" "$S/src/$file"
done < "$S/actual-files.txt"
! git diff "$BASE..$HEAD" | rg '^\+[^+].*(\bsorry\b|\badmit\b|native_decide|meta import|set_option|nolint|#eval|run_cmd|run_elab|run_tac|run_meta)'
printf 'PASS exact clean head, three-file +849/-5 scope, hashes and guards\n'

TC_REPO="$WT" TC_MAIN="$BASE" ML_REPO="$WT/.lake/packages/mathlib" ML_REV=HEAD \
  python3 "$ROOT/.scratch/mc-6.2.6/review.py" "$HEAD" "$BASE" > "$LOGS/review-actual.log" 2>&1
cmp "$LOGS/review-actual.log" "$ROOT/.scratch/mc-6.2.6/review-candidate-3.log"
printf 'PASS actual-head review inventory reproduced\n'

mapfile -t FILES < "$S/actual-files.txt"
python3 "$LONG_LINES" "${FILES[@]/#/$WT/}" "$S/FiniteConsumer.lean" "$S/EmptyConsumer.lean" \
  > "$LOGS/long-lines.log" 2>&1
printf 'PASS actual long-line checker\n'

rg -l '^public import TauCeti.CategoryTheory.Limits.Shapes.Coend.Tensor$|^import TauCeti.CategoryTheory.Limits.Shapes.Coend.Tensor$' \
  TauCeti -g '*.lean' | sort > "$S/tensor-importers.txt"
rg -l '^public import TauCeti.AlgebraicTopology.ModelCategory.QuillenBifunctor$|^import TauCeti.AlgebraicTopology.ModelCategory.QuillenBifunctor$' \
  TauCeti -g '*.lean' | sort > "$S/quillen-importers.txt"
printf 'Direct importers (tensor):\n'; cat "$S/tensor-importers.txt"
printf 'Direct importers (QuillenBifunctor):\n'; cat "$S/quillen-importers.txt"
rg -q '^TauCeti/AlgebraicTopology/ModelCategory/FunctorTensor.lean$' "$S/tensor-importers.txt"
rg -q '^TauCeti/AlgebraicTopology/ModelCategory/FunctorTensor.lean$' "$S/quillen-importers.txt"
rg -q '^TauCeti/AlgebraicTopology/ModelCategory/QuillenBifunctorConsumer.lean$' "$S/quillen-importers.txt"

git show "$BASE:TauCeti/AlgebraicTopology/ModelCategory/QuillenBifunctor.lean" > "$S/BaseQuillenBifunctor.lean"
if python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$S/BaseQuillenBifunctor.lean" \
    > "$LOGS/base-replay.log" 2>&1; then
  printf 'Base source replay unexpectedly passes; no source repair was necessary\n' | tee "$LOGS/base-disposition.log"
else
  rg -q 'IsLeftQuillen\.of|IsLeftQuillen\.map_trivialCofibration' "$LOGS/base-replay.log"
  printf 'Confirmed exact base fails on the pre-existing identifiers repaired by the candidate\n'
fi

mapfile -t MODULES < "$S/modules.txt"
df_gate 'warning-fatal changed/direct-importer build'
python3 "$WRAP" --repo "$WT" lake build --wfail "${MODULES[@]}" \
  TauCeti.AlgebraicTopology.ModelCategory.QuillenBifunctorConsumer > "$LOGS/build.log" 2>&1
printf 'PASS warning-fatal changed/direct-importer build\n'

for file in "${FILES[@]}"; do
  name=$(basename "$file" .lean)
  df_gate "independent warning-fatal source replay $name"
  python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$S/src/$file" \
    > "$LOGS/replay-$name.log" 2>&1
done
printf 'PASS all three independent exact-byte source replays\n'

for consumer in FiniteConsumer EmptyConsumer; do
  df_gate "ordinary $consumer"
  python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$S/$consumer.lean" \
    > "$LOGS/$consumer.log" 2>&1
done
printf 'PASS finite and empty ordinary consumers\n'

df_gate 'ordinary public signatures and axiom reports'
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$S/PublicAudit.lean" \
  > "$LOGS/public-axioms.log" 2>&1
python3 - "$LOGS/public-axioms.log" <<'PY'
from pathlib import Path
import re, sys
text = Path(sys.argv[1]).read_text()
reports = re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]", text, re.S)
assert len(reports) == 56, len(reports)
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for name, body in reports:
    axioms = set(re.findall(r'[A-Za-z_][A-Za-z0-9_.]*', body))
    assert axioms <= allowed, (name, axioms - allowed)
assert 'sorryAx' not in text and 'nativeDecide' not in text
print('PASS 56 public reports; standard axioms only')
PY

for module in "${MODULES[@]}"; do
  path=${module//./\/}
  for ext in olean olean.private olean.server; do
    test -s "$WT/.lake/build/lib/lean/$path.$ext"
  done
done
sha256sum "$WT"/.lake/build/lib/lean/TauCeti/CategoryTheory/Limits/Shapes/Coend/Tensor.olean* \
  "$WT"/.lake/build/lib/lean/TauCeti/AlgebraicTopology/ModelCategory/{QuillenBifunctor,FunctorTensor}.olean* \
  > "$LOGS/artifact-hashes.log"
df_gate 'native LocalAxioms'
"$CHECKER" "$S/modules.txt" TauCeti "$WT/.lake/build/lib/lean" > "$LOGS/native-axioms.log" 2>&1
rg -q 'checked 3 changed module\(s\), 151 declaration\(s\); 0 violation\(s\)' "$LOGS/native-axioms.log"
df_gate 'focused module-system checker'
python3 "$WRAP" --repo "$WT" lake env lean --run "$S/ModuleSystemFocused.lean" \
  > "$LOGS/module-system.log" 2>&1
rg -q 'all 3 TauCeti module\(s\)' "$LOGS/module-system.log"
printf 'PASS artifacts, native 151/0 and focused module-system\n'

df_gate 'exact-base scoped lint'
python3 "$WRAP" --repo "$WT" lake lint -- --base "$BASE" > "$LOGS/scoped-lint.log" 2>&1
rg -q "scope: scoped: against $BASE" "$LOGS/scoped-lint.log"
rg -q 'local-lint: checked 3 changed module\(s\), 150 declarations' "$LOGS/scoped-lint.log"
printf 'PASS exact-base scoped lint\n'

test "$(git rev-parse HEAD)" = "$HEAD"
test -z "$(git status --porcelain=v1)"
while IFS= read -r file; do cmp <(git show "$HEAD:$file") "$WT/$file"; done < "$S/actual-files.txt"
{
  date -u +'%Y-%m-%dT%H:%M:%SZ'
  git status --short --branch
  git rev-parse HEAD
  git diff --numstat "$BASE..$HEAD"
  sha256sum "${FILES[@]/#/$WT/}" "$S"/{FiniteConsumer,EmptyConsumer,PublicAudit}.lean
  df -h "$WT"
} > "$LOGS/final-state.log"
printf 'MC 6.2.6 EXACT-HEAD COORDINATOR AUDIT PASS\n'
