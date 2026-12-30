#!/usr/bin/env bash
set -euo pipefail
ROOT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo
WT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/verify-ball-exterior-r5
S="$ROOT/.scratch/coordinator-review-ball-r5-94ef67ed"
LOGS="$S/logs"
WRAP="$ROOT/.skill/tauceti-contribute/scripts/tauceti.py"
BASE=3b8e3a1a5e2eba91c26ce3194549ead045dc29af
OLD=560981e9a53ad98869f21aa9364673ce2fdfa49c
HEAD=94ef67eda34c23721c97b46e1e01e23f9c8a1119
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
git merge-base --is-ancestor "$OLD" HEAD
test "$(git branch --show-current)" = pr/sub-ball-exterior-r5
test -z "$(git status --porcelain=v1)"
test "$(git show -s --format='%an <%ae>' HEAD)" = 'K3S0WA <40498367+K3S0WA@users.noreply.github.com>'
git diff --name-status "$BASE..$HEAD" > "$S/actual-name-status.txt"
git diff --name-only "$BASE..$HEAD" | sort > "$S/actual-files.txt"
cmp "$S/expected-files.txt" "$S/actual-files.txt"
git diff --check "$BASE..$HEAD"
test "$(git diff --shortstat "$BASE..$HEAD")" = ' 6 files changed, 970 insertions(+), 10 deletions(-)'
git diff "$BASE..$HEAD" > "$S/actual-target.diff"
cmp "$S/actual-target.diff" "$ROOT/.scratch/ball-exterior-r5/target.diff"
test "$(sha256sum "$S/actual-target.diff" | cut -d' ' -f1)" = 6fdcc3af9b25f54f3f7a81d0b72a895241460dad81e8c247912f7d7798afdcf7
while IFS= read -r file; do
  cmp <(git show "$HEAD:$file") "$WT/$file"
  cmp "$WT/$file" "$S/src/$file"
done < "$S/actual-files.txt"
! git diff "$BASE..$HEAD" | rg '^\+[^+].*(\bsorry\b|\badmit\b|native_decide|meta import|set_option|nolint|#eval|run_cmd|run_elab|run_tac|run_meta)'
DELETED=TauCeti/Geometry/Manifold/LocalDiffeomorph/Ball.lean
git cat-file -e "$OLD:$DELETED"
! git cat-file -e "$BASE:$DELETED"
! git cat-file -e "$HEAD:$DELETED"
! rg 'TauCeti\.Geometry\.Manifold\.LocalDiffeomorph\.Ball|Geometry/Manifold/LocalDiffeomorph/Ball\.lean' TauCeti -g '*.lean'
printf 'PASS exact clean head, six-file +970/-10 scope, diff hash, deletion and guards\n'

TC_REPO="$WT" TC_MAIN="$BASE" ML_REPO="$WT/.lake/packages/mathlib" ML_REV=HEAD \
  python3 "$S/review.py" "$HEAD" "$BASE" > "$LOGS/review-actual.log" 2>&1
cmp "$LOGS/review-actual.log" "$ROOT/.scratch/ball-exterior-r5/review-candidate-6.log"
printf 'PASS candidate review inventory reproduced\n'

python3 - <<'PY'
from pathlib import Path
root=Path('TauCeti')
changed=set(Path('/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo/.scratch/coordinator-review-ball-r5-94ef67ed/changed-modules.txt').read_text().splitlines())
imports={m:set() for m in changed}
for f in root.rglob('*.lean'):
    mod='.'.join(f.with_suffix('').parts)
    for line in f.read_text().splitlines():
        s=line.strip()
        if s.startswith('import ') or s.startswith('public import '):
            target=s.split()[-1]
            if target in changed and mod!=target: imports[target].add(mod)
expected=set(changed)
for mod in changed: expected |= imports[mod]
actual=set(Path('/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo/.scratch/coordinator-review-ball-r5-94ef67ed/build-targets.txt').read_text().splitlines())
assert expected==actual, {'missing':sorted(expected-actual),'extra':sorted(actual-expected)}
assert len(actual)==74, len(actual)
print('PASS independently recomputed 74 changed/direct-importer targets')
PY

mapfile -t FILES < "$S/actual-files.txt"
python3 "$LONG_LINES" "${FILES[@]/#/$WT/}" "$S"/{RadiusBallConsumer,BoundedConsumer,SideBoundaryConsumer}.lean \
  > "$LOGS/long-lines.log" 2>&1
WT="$WT" S="$S" REF="$HEAD" BASE="$BASE" python3 "$S/inventory.py" > "$LOGS/inventory.log" 2>&1
cmp "$S/declarations.tsv" "$ROOT/.scratch/ball-exterior-r5/declarations.tsv"
cmp "$S/Signatures.lean" "$ROOT/.scratch/ball-exterior-r5/Signatures.lean"
cmp "$S/LocalAxioms.lean" "$ROOT/.scratch/ball-exterior-r5/LocalAxioms.lean"
rg -q 'Changed declarations including proof-only changes: 68' "$LOGS/inventory.log"
rg -q 'Maximum declaration span: 38' "$LOGS/inventory.log"
printf 'PASS long lines and exact 68-declaration/max-38 inventory\n'

mapfile -t MODULES < "$S/build-targets.txt"
df_gate 'warning-fatal 74-target build'
python3 "$WRAP" --repo "$WT" lake build --wfail "${MODULES[@]}" > "$LOGS/build.log" 2>&1
printf 'PASS warning-fatal 74-target build\n'

mapfile -t CHANGED < "$S/changed-modules.txt"
for file in "${FILES[@]}"; do
  name=$(basename "$file" .lean)
  df_gate "independent warning-fatal source replay $name"
  python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$S/src/$file" \
    > "$LOGS/replay-$name.log" 2>&1
done
printf 'PASS all six independent exact-byte source replays\n'

for consumer in RadiusBallConsumer BoundedConsumer SideBoundaryConsumer; do
  df_gate "ordinary $consumer"
  python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$S/$consumer.lean" \
    > "$LOGS/$consumer.log" 2>&1
done
printf 'PASS all three external consumers\n'

df_gate 'public signatures and axiom reports'
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$S/Signatures.lean" \
  > "$LOGS/signatures.log" 2>&1
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$S/LocalAxioms.lean" \
  > "$LOGS/public-axioms.log" 2>&1
python3 - "$LOGS/public-axioms.log" <<'PY'
from pathlib import Path
import re, sys
text=Path(sys.argv[1]).read_text()
reports=re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]",text,re.S)
assert len(reports)==57,len(reports)
allowed={'propext','Classical.choice','Quot.sound'}
for name,body in reports:
    axioms=set(re.findall(r'[A-Za-z_][A-Za-z0-9_.]*',body))
    assert axioms<=allowed,(name,axioms-allowed)
assert 'sorryAx' not in text and 'nativeDecide' not in text
print('PASS 57 public reports; standard axioms only')
PY

for module in "${CHANGED[@]}"; do
  path=${module//./\/}
  for ext in olean olean.private olean.server; do
    test -s "$WT/.lake/build/lib/lean/$path.$ext"
  done
done
sha256sum "$WT"/.lake/build/lib/lean/TauCeti/Analysis/Normed/Module/Ball/Homeomorph.olean* \
  "$WT"/.lake/build/lib/lean/TauCeti/Geometry/Manifold/Boundary/{BallExterior,BicollarSide,BoundedBallExterior}.olean* \
  "$WT"/.lake/build/lib/lean/TauCeti/Geometry/Manifold/Instances/OpenBall/Diffeomorph.olean* \
  "$WT"/.lake/build/lib/lean/TauCeti/Geometry/Manifold/SmoothEmbedding/LocalDiffeomorph.olean* \
  > "$LOGS/artifact-hashes.log"
df_gate 'official native LocalAxioms'
"$CHECKER" "$S/changed-modules.txt" TauCeti "$WT/.lake/build/lib/lean" > "$LOGS/native-axioms.log" 2>&1
rg -q 'checked 6 changed module\(s\).*0 violation\(s\)' "$LOGS/native-axioms.log"
df_gate 'scoped module-system'
python3 "$WRAP" --repo "$WT" lake env bash scripts/local-checks.sh module-system \
  --base "$BASE" --modules "$S/changed-modules.txt" --scoped > "$LOGS/module-system.log" 2>&1
rg -q 'all 6 TauCeti module\(s\)' "$LOGS/module-system.log"
printf 'PASS artifacts, official native axioms and scoped module-system\n'

df_gate 'exact-base scoped lint'
python3 "$WRAP" --repo "$WT" lake lint -- --base "$BASE" > "$LOGS/scoped-lint.log" 2>&1
rg -q "scope: scoped: against $BASE" "$LOGS/scoped-lint.log"
rg -q 'local-lint: checked 6 changed module\(s\), 341 declarations' "$LOGS/scoped-lint.log"
printf 'PASS exact-base scoped lint\n'

test "$(git rev-parse HEAD)" = "$HEAD"
test -z "$(git status --porcelain=v1)"
while IFS= read -r file; do cmp <(git show "$HEAD:$file") "$WT/$file"; done < "$S/actual-files.txt"
{
  date -u +'%Y-%m-%dT%H:%M:%SZ'
  git status --short --branch
  git rev-parse HEAD
  git diff --numstat "$BASE..$HEAD"
  sha256sum $(cat "$S/expected-files.txt") "$S"/{RadiusBallConsumer,BoundedConsumer,SideBoundaryConsumer}.lean
  df -h "$WT"
} > "$LOGS/final-state.log"
printf 'BALL EXTERIOR R5 EXACT-HEAD COORDINATOR AUDIT PASS\n'
