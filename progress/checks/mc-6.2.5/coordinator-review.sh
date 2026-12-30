#!/usr/bin/env bash
set -euo pipefail
ROOT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo
WT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/verify-diagram-homotopy-colimits
S="$ROOT/.scratch/coordinator-review-mc-6.2.5-4c65f6b"
LOGS="$S/logs"
WRAP="$ROOT/.skill/tauceti-contribute/scripts/tauceti.py"
BASE=a9bd1025b3d11cf379d0083f94408e05590bc306
HEAD=4c65f6b562f5237b39c30cb596b1f92db31c9ce6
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
test "$(git branch --show-current)" = mc/diagram-homotopy-colimits
test -z "$(git status --porcelain=v1)"
test "$(git show -s --format='%an <%ae>' HEAD)" = 'K3S0WA <40498367+K3S0WA@users.noreply.github.com>'
git diff --name-only "$BASE..$HEAD" | sort > "$S/actual-files.txt"
cmp "$S/expected-files.txt" "$S/actual-files.txt"
git diff --check "$BASE..$HEAD"
test "$(git diff --shortstat "$BASE..$HEAD")" = ' 3 files changed, 310 insertions(+), 3 deletions(-)'
git diff "$BASE..$HEAD" > "$S/actual-final.diff"
cmp "$S/actual-final.diff" "$S/member-final.diff"
while IFS= read -r file; do
  cmp <(git show "$HEAD:$file") "$WT/$file"
  cmp "$WT/$file" "$S/src/$file"
done < "$S/actual-files.txt"
! git diff "$BASE..$HEAD" | rg '^\+[^+].*(\bsorry\b|\badmit\b|native_decide|meta import|set_option|nolint|#eval|run_cmd|run_elab|run_tac|run_meta)'
! rg 'Restriction is left Quillen.*exactly when' TauCeti/AlgebraicTopology/ModelCategory/DerivedColimits.lean
rg -q 'A left-Quillen restriction functor preserves cofibrant diagrams' \
  TauCeti/AlgebraicTopology/ModelCategory/DerivedColimits.lean
printf 'PASS exact clean head, three-file +310/-3 scope, doc fix, hashes and guards\n'

TC_REPO="$WT" TC_MAIN="$BASE" ML_REPO="$WT/.lake/packages/mathlib" ML_REV=HEAD \
  python3 "$S/review.py" "$HEAD" "$BASE" > "$LOGS/review-actual.log" 2>&1
cmp "$LOGS/review-actual.log" "$S/member-review-final.log"
printf 'PASS final review inventory reproduced\n'

python3 - <<'PY'
from pathlib import Path
root=Path('TauCeti')
s=Path('/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo/.scratch/coordinator-review-mc-6.2.5-4c65f6b')
changed=set((s/'modules.txt').read_text().splitlines())
imports={m:set() for m in changed}
for f in root.rglob('*.lean'):
    mod='.'.join(f.with_suffix('').parts)
    for line in f.read_text().splitlines():
        text=line.strip()
        if text.startswith('import ') or text.startswith('public import '):
            target=text.split()[-1]
            if target in changed and mod!=target:
                imports[target].add(mod)
expected=set(changed)
for mod in changed:
    expected |= imports[mod]
actual=set((s/'build-targets.txt').read_text().splitlines())
assert expected==actual, {'missing':sorted(expected-actual),'extra':sorted(actual-expected)}
assert len(actual)==6,len(actual)
print('PASS independently recomputed six changed/direct-importer targets')
PY

mapfile -t FILES < "$S/actual-files.txt"
python3 "$LONG_LINES" "${FILES[@]/#/$WT/}" "$S/Consumers.lean" \
  "$S/LocalizationConsumers.lean" "$S/PublicAudit.lean" > "$LOGS/long-lines.log" 2>&1
python3 "$S/declaration_spans.py" "${FILES[@]/#/$WT/}" > "$LOGS/declaration-spans.log" 2>&1
python3 - "$LOGS/declaration-spans.log" <<'PY'
from pathlib import Path
import re,sys
text=Path(sys.argv[1]).read_text()
spans=[int(x) for x in re.findall(r'maximum span: (\d+)',text)]
assert len(spans)==3,spans
assert max(spans)<=50,spans
print(f'PASS declaration-span maxima {spans}')
PY
printf 'PASS actual long-line and declaration-span checks\n'

mapfile -t MODULES < "$S/build-targets.txt"
df_gate 'warning-fatal changed/direct-importer build'
python3 "$WRAP" --repo "$WT" lake build --wfail "${MODULES[@]}" > "$LOGS/build.log" 2>&1
printf 'PASS warning-fatal changed/direct-importer build\n'

for file in "${FILES[@]}"; do
  name=$(basename "$file" .lean)
  df_gate "independent warning-fatal source replay $name"
  python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$S/src/$file" \
    > "$LOGS/replay-$name.log" 2>&1
done
printf 'PASS all three independent exact-byte source replays\n'

for consumer in Consumers LocalizationConsumers; do
  df_gate "ordinary $consumer"
  python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$S/$consumer.lean" \
    > "$LOGS/$consumer.log" 2>&1
done
printf 'PASS Type-0/nonidentity and arbitrary-localization consumers\n'

df_gate 'ordinary public axiom reports'
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$S/PublicAudit.lean" \
  > "$LOGS/public-audit.log" 2>&1
python3 - "$LOGS/public-audit.log" "$LOGS/Consumers.log" "$LOGS/LocalizationConsumers.log" <<'PY'
from pathlib import Path
import re,sys
allowed={'propext','Classical.choice','Quot.sound'}
for filename,expected in [(sys.argv[1],8),(sys.argv[2],8),(sys.argv[3],3)]:
    text=Path(filename).read_text()
    reports=re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]",text,re.S)
    assert len(reports)==expected,(filename,len(reports),expected)
    for name,body in reports:
        axioms=set(re.findall(r'[A-Za-z_][A-Za-z0-9_.]*',body))
        assert axioms<=allowed,(name,axioms-allowed)
    assert 'sorryAx' not in text and 'nativeDecide' not in text
    print(f'PASS {expected} standard-only axiom reports in {Path(filename).name}')
PY

mapfile -t CHANGED < "$S/modules.txt"
for module in "${CHANGED[@]}"; do
  path=${module//./\/}
  for ext in olean olean.private olean.server; do
    test -s "$WT/.lake/build/lib/lean/$path.$ext"
  done
done
sha256sum "$WT"/.lake/build/lib/lean/TauCeti/AlgebraicTopology/ModelCategory/{AccessibleDiagram,DerivedColimits}.olean* \
  "$WT"/.lake/build/lib/lean/TauCeti/CategoryTheory/Localization/HomotopyKanExtensions.olean* \
  > "$LOGS/artifact-hashes.log"
df_gate 'native LocalAxioms'
"$CHECKER" "$S/modules.txt" TauCeti "$WT/.lake/build/lib/lean" > "$LOGS/native-axioms.log" 2>&1
rg -q 'checked 3 changed module\(s\), 213 declaration\(s\); 0 violation\(s\)' "$LOGS/native-axioms.log"
df_gate 'focused module-system checker'
python3 "$WRAP" --repo "$WT" lake env bash scripts/local-checks.sh module-system \
  --base "$BASE" --modules "$S/modules.txt" --scoped > "$LOGS/module-system.log" 2>&1
rg -q 'all 3 TauCeti module\(s\)' "$LOGS/module-system.log"
printf 'PASS artifacts, native 213/0 and focused module-system\n'

df_gate 'exact-base scoped lint'
python3 "$WRAP" --repo "$WT" lake lint -- --base "$BASE" > "$LOGS/scoped-lint.log" 2>&1
rg -q "scope: scoped: against $BASE" "$LOGS/scoped-lint.log"
rg -q 'local-lint: checked 3 changed module\(s\), 210 declarations' "$LOGS/scoped-lint.log"
printf 'PASS exact-base scoped lint\n'

test "$(git rev-parse HEAD)" = "$HEAD"
test -z "$(git status --porcelain=v1)"
while IFS= read -r file; do cmp <(git show "$HEAD:$file") "$WT/$file"; done < "$S/actual-files.txt"
{
  date -u +'%Y-%m-%dT%H:%M:%SZ'
  git status --short --branch
  git rev-parse HEAD
  git diff --numstat "$BASE..$HEAD"
  sha256sum $(cat "$S/expected-files.txt") "$S"/{Consumers,LocalizationConsumers,PublicAudit}.lean
  sha256sum "$S/actual-final.diff"
  df -h "$WT"
} > "$LOGS/final-state.log"
printf 'MC 6.2.5 EXACT-HEAD COORDINATOR AUDIT PASS\n'
