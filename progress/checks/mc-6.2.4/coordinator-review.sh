#!/usr/bin/env bash
set -euo pipefail
ROOT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo
WT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/verify-diagram-pointwise-kan
S="$ROOT/.scratch/coordinator-review-mc-6.2.4-a9bd1025"
LOGS="$S/logs"
WRAP="$ROOT/.skill/tauceti-contribute/scripts/tauceti.py"
BASE=cfdf2e72630b81767138552d4b9a661333267a6d
HEAD=a9bd1025b3d11cf379d0083f94408e05590bc306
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
test "$(git branch --show-current)" = mc/diagram-pointwise-kan
test -z "$(git status --porcelain=v1)"
test "$(git show -s --format='%an <%ae>' HEAD)" = 'K3S0WA <40498367+K3S0WA@users.noreply.github.com>'
git diff --name-only "$BASE..$HEAD" | sort > "$S/actual-files.txt"
cmp "$S/expected-files.txt" "$S/actual-files.txt"
git diff --check "$BASE..$HEAD"
test "$(git diff --shortstat "$BASE..$HEAD")" = ' 4 files changed, 969 insertions(+), 4 deletions(-)'
while IFS= read -r file; do
  cmp <(git show "$HEAD:$file") "$WT/$file"
  cmp "$WT/$file" "$S/src/$file"
done < "$S/actual-files.txt"
sha256sum $(cat "$S/hash-files.txt") > "$S/actual-hashes.txt"
cmp "$S/actual-hashes.txt" "$ROOT/.scratch/mc-6.2.4-continuation/final-hashes.txt"
! git diff "$BASE..$HEAD" | rg '^\+[^+].*(\bsorry\b|\badmit\b|native_decide|meta import|set_option|nolint|#eval|run_cmd|run_elab|run_tac|run_meta)'
printf 'PASS exact clean head, four-file +969/-4 scope, hashes and guards\n'

TC_REPO="$WT" TC_MAIN="$BASE" ML_REPO="$WT/.lake/packages/mathlib" ML_REV=HEAD \
  python3 "$S/review.py" "$HEAD" "$BASE" > "$LOGS/review-actual.log" 2>&1
cmp "$LOGS/review-actual.log" "$ROOT/.scratch/mc-6.2.4-continuation/review-final.log"
printf 'PASS final review inventory reproduced\n'

mapfile -t FILES < "$S/actual-files.txt"
python3 "$LONG_LINES" "${FILES[@]/#/$WT/}" "$S/Consumers.lean" "$S/LocalizationConsumers.lean" \
  > "$LOGS/long-lines.log" 2>&1
mapfile -t HASH_FILES < "$S/hash-files.txt"
python3 "$S/declaration_spans.py" "${HASH_FILES[@]/#/$WT/}" > "$LOGS/declaration-spans.log" 2>&1
cmp "$LOGS/declaration-spans.log" "$ROOT/.scratch/mc-6.2.4-continuation/declaration-spans.log"
printf 'PASS actual long-line and declaration-span checks\n'

rg -l '^(public )?import TauCeti.CategoryTheory.MorphismProperty.Colimits$' \
  TauCeti -g '*.lean' | sort > "$S/actual-colimits-importers.txt"
cmp "$S/expected-colimits-importers.txt" "$S/actual-colimits-importers.txt"
rg -l '^(public )?import TauCeti.CategoryTheory.Functor.KanExtension.MorphismProperty$' \
  TauCeti -g '*.lean' | sort > "$S/actual-kan-importers.txt"
printf '%s\n' TauCeti/CategoryTheory/Comma/StructuredArrow/KanExtension.lean > "$S/expected-kan-importers.txt"
cmp "$S/expected-kan-importers.txt" "$S/actual-kan-importers.txt"
rg -l '^(public )?import TauCeti.CategoryTheory.Comma.StructuredArrow.KanExtension$' \
  TauCeti -g '*.lean' | sort > "$S/actual-comma-importers.txt"
printf '%s\n' TauCeti/AlgebraicTopology/ModelCategory/AccessibleDiagram.lean > "$S/expected-comma-importers.txt"
cmp "$S/expected-comma-importers.txt" "$S/actual-comma-importers.txt"
if rg -l '^(public )?import TauCeti.AlgebraicTopology.ModelCategory.AccessibleDiagram$' \
    TauCeti -g '*.lean' > "$S/actual-accessible-importers.txt"; then
  test ! -s "$S/actual-accessible-importers.txt"
fi
printf 'PASS all direct-importer inventories\n'

mapfile -t MODULES < "$S/modules.txt"
df_gate 'warning-fatal changed/direct-importer build'
python3 "$WRAP" --repo "$WT" lake build --wfail "${MODULES[@]}" \
  TauCeti.CategoryTheory.Localization.Coproducts \
  TauCeti.Algebra.Homology.HomologicalComplex.QuasiIso \
  TauCeti.Algebra.Category.ModuleCat.Presheaf.IsMonoidalW > "$LOGS/build.log" 2>&1
printf 'PASS warning-fatal changed/direct-importer build\n'

for file in "${FILES[@]}"; do
  name=$(basename "$file" .lean)
  df_gate "independent warning-fatal source replay $name"
  python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$S/src/$file" \
    > "$LOGS/replay-$name.log" 2>&1
done
printf 'PASS all four independent exact-byte source replays\n'

for consumer in Consumers LocalizationConsumers; do
  df_gate "ordinary $consumer"
  python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$S/$consumer.lean" \
    > "$LOGS/$consumer.log" 2>&1
done
printf 'PASS finite/nonidentity/empty/terminal and arbitrary-localization consumers\n'

df_gate 'ordinary public axiom reports'
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$S/PublicAudit.lean" \
  > "$LOGS/public-audit.log" 2>&1
python3 - "$LOGS/public-audit.log" <<'PY'
from pathlib import Path
import re, sys
text = Path(sys.argv[1]).read_text()
reports = re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]", text, re.S)
assert len(reports) == 32, len(reports)
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for name, body in reports:
    axioms = set(re.findall(r'[A-Za-z_][A-Za-z0-9_.]*', body))
    assert axioms <= allowed, (name, axioms - allowed)
assert 'sorryAx' not in text and 'nativeDecide' not in text
print('PASS 32 public reports; standard axioms only')
PY

for module in "${MODULES[@]}"; do
  path=${module//./\/}
  for ext in olean olean.private olean.server; do
    test -s "$WT/.lake/build/lib/lean/$path.$ext"
  done
done
sha256sum "$WT"/.lake/build/lib/lean/TauCeti/AlgebraicTopology/ModelCategory/AccessibleDiagram.olean* \
  "$WT"/.lake/build/lib/lean/TauCeti/CategoryTheory/Comma/StructuredArrow/KanExtension.olean* \
  "$WT"/.lake/build/lib/lean/TauCeti/CategoryTheory/Functor/KanExtension/MorphismProperty.olean* \
  "$WT"/.lake/build/lib/lean/TauCeti/CategoryTheory/MorphismProperty/Colimits.olean* \
  > "$LOGS/artifact-hashes.log"
df_gate 'native LocalAxioms'
"$CHECKER" "$S/modules.txt" TauCeti "$WT/.lake/build/lib/lean" > "$LOGS/native-axioms.log" 2>&1
rg -q 'checked 4 changed module\(s\), 154 declaration\(s\); 0 violation\(s\)' "$LOGS/native-axioms.log"
df_gate 'focused module-system checker'
python3 "$WRAP" --repo "$WT" lake env lean --run "$S/ModuleSystemFocused.lean" \
  > "$LOGS/module-system.log" 2>&1
rg -q 'all 4 TauCeti module\(s\)' "$LOGS/module-system.log"
printf 'PASS artifacts, native 154/0 and focused module-system\n'

df_gate 'exact-base scoped lint'
python3 "$WRAP" --repo "$WT" lake lint -- --base "$BASE" > "$LOGS/scoped-lint.log" 2>&1
rg -q "scope: scoped: against $BASE" "$LOGS/scoped-lint.log"
rg -q 'local-lint: checked 4 changed module\(s\), 153 declarations' "$LOGS/scoped-lint.log"
printf 'PASS exact-base scoped lint\n'

test "$(git rev-parse HEAD)" = "$HEAD"
test -z "$(git status --porcelain=v1)"
while IFS= read -r file; do cmp <(git show "$HEAD:$file") "$WT/$file"; done < "$S/actual-files.txt"
{
  date -u +'%Y-%m-%dT%H:%M:%SZ'
  git status --short --branch
  git rev-parse HEAD
  git diff --numstat "$BASE..$HEAD"
  sha256sum $(cat "$S/hash-files.txt") "$S"/{Consumers,LocalizationConsumers,PublicAudit}.lean
  df -h "$WT"
} > "$LOGS/final-state.log"
printf 'MC 6.2.4 EXACT-HEAD COORDINATOR AUDIT PASS\n'
