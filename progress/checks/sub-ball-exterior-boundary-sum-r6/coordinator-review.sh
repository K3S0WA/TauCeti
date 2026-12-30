#!/usr/bin/env bash
set -euo pipefail
ROOT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo
WT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/verify-ball-exterior-boundary-sum-r6
S="$ROOT/.scratch/coordinator-review-boundary-sum-r6-0a42"
LOGS="$S/logs"
WRAP="$ROOT/.skill/tauceti-contribute/scripts/tauceti.py"
BASE=66a97bea044698a243b69e14ccddb6eb0f52fe4e
OLD=7db584f9f549941d7762270dfd069ab3942201d1
BALL=94ef67eda34c23721c97b46e1e01e23f9c8a1119
HEAD=$(cat "$S/head.txt")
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
! git merge-base --is-ancestor "$BALL" HEAD
test "$(git branch --show-current)" = pr/sub-ball-exterior-boundary-sum-r6
test -z "$(git status --porcelain=v1)"
test "$(git show -s --format='%an <%ae>' HEAD)" = 'K3S0WA <40498367+K3S0WA@users.noreply.github.com>'
git diff --name-only "$BASE..$HEAD" | sort > "$S/actual-files.txt"
cmp "$S/expected-files.txt" "$S/actual-files.txt"
git diff --check "$BASE..$HEAD"
test "$(git diff --shortstat "$BASE..$HEAD")" = ' 5 files changed, 1100 insertions(+), 303 deletions(-)'
git diff "$BASE..$HEAD" > "$S/actual-final.diff"
while IFS= read -r file; do
  cmp <(git show "$HEAD:$file") "$WT/$file"
  cmp "$WT/$file" "$S/src/$file"
done < "$S/actual-files.txt"
! git diff "$BASE..$HEAD" | rg '^\+[^+].*(\bsorry\b|\badmit\b|native_decide|meta import|set_option|nolint|#eval|run_cmd|run_elab|run_tac|run_meta)'
! rg 'collarDiffeomorph_symm_fst_mem_chartAt_target_of_mem_collarChart_target|exists_of_mem_collarChart_source' TauCeti -g '*.lean'
rg -q 'theorem collarPiece_mem_collarChart_source_iff' TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean
rg -q 'theorem mem_collarChart_target_iff' TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean
rg -q 'theorem IsLocalDiffeomorph.range_subset_interior' TauCeti/Geometry/Manifold/Boundary/Basic.lean
! rg 'private theorem range_subset_interior' TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean

python3 - "$WT/TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean" <<'PY'
from pathlib import Path
import sys
text=Path(sys.argv[1]).read_text()
start=text.index('theorem contMDiff_subtypeVal_ballExteriorChartedSpaceOfHalfSpace')
end=text.index('letI :=',start)
sig=text[start:end]
assert 'ContMDiff' in sig,sig
assert 'IsLocalDiffeomorph' not in sig,sig
assert 'hk' not in sig,sig
print('PASS weakened inclusion statement has only ContMDiff and no local-diffeomorphism/hk')
PY
python3 - "$S/QUALITY.md" "$S/elaborated-types.json" <<'PY'
from pathlib import Path
import json,re,sys
quality=Path(sys.argv[1]).read_text()
types=json.loads(Path(sys.argv[2]).read_text())
assert len(types)==83,len(types)
assert quality.count('the elaborated type and complete binder metadata above include every inherited section instance/binder')==83
assert quality.count('non-instance binders reviewed from Lean local declarations')==83
assert quality.count('instance binder types reviewed from Lean local declarations')==83
start=quality.index('## 7. `ballExteriorChartedSpaceOfHalfSpace`')
end=quality.index('## 8.',start)
section=quality[start:end]
for name in ['NormedAddCommGroup E','TopologicalSpace X','InnerProductSpace ℝ E',
             'Fact (Module.finrank ℝ E = n + 1)','T2Space X',
             'ChartedSpace (EuclideanHalfSpace (n + 1)) X']:
    assert name in section,name
assert "instance binders reviewed: ['simp']" not in quality
print('PASS 83 elaborated-type quality entries and explicit inherited-instance audit')
PY

printf 'PASS exact clean head, five-file +1100/-303 scope, required repairs, separation and guards\n'

TC_REPO="$WT" TC_MAIN="$BASE" ML_REPO="$WT/.lake/packages/mathlib" ML_REV=HEAD \
  python3 "$S/review.py" "$HEAD" "$BASE" > "$LOGS/review-actual.log" 2>&1
cmp "$LOGS/review-actual.log" "$S/member-review-final.log"
printf 'PASS final review inventory reproduced\n'

python3 - <<'PY'
from pathlib import Path
root=Path('TauCeti')
s=Path('/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo/.scratch/coordinator-review-boundary-sum-r6-0a42')
changed=set((s/'changed-modules.txt').read_text().splitlines())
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
assert len(actual)==24,len(actual)
print('PASS independently recomputed 24 changed/direct-importer targets')
PY

WT="$WT" S="$S" REF="$HEAD" BASE="$BASE" python3 "$S/inventory.py" \
  > "$LOGS/inventory.log" 2>&1
python3 - "$LOGS/inventory.log" <<'PY'
from pathlib import Path
import re,sys
text=Path(sys.argv[1]).read_text()
count=int(re.search(r'Changed declarations including proof-only changes: (\d+)',text).group(1))
span=int(re.search(r'Maximum declaration span: (\d+)',text).group(1))
assert count==83,count
assert span<=50,span
assert 'Spans over 50: []' in text
print(f'PASS 83 changed source declarations; maximum span {span}')
PY
mapfile -t FILES < "$S/actual-files.txt"
mapfile -t CONSUMERS < "$S/consumers.txt"
python3 "$LONG_LINES" "${FILES[@]/#/$WT/}" "${CONSUMERS[@]/#/$S/}" "$S/Signatures.lean" \
  > "$LOGS/long-lines.log" 2>&1
printf 'PASS actual long-line and changed-declaration-only span checks\n'

mapfile -t MODULES < "$S/build-targets.txt"
df_gate 'warning-fatal 24-target build'
python3 "$WRAP" --repo "$WT" lake build --wfail "${MODULES[@]}" > "$LOGS/build.log" 2>&1
printf 'PASS warning-fatal 24-target build\n'

for file in "${FILES[@]}"; do
  name=$(basename "$file" .lean)
  df_gate "independent warning-fatal source replay $name"
  python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$S/src/$file" \
    > "$LOGS/replay-$name.log" 2>&1
done
printf 'PASS all five independent exact-byte source replays\n'

for consumer in "${CONSUMERS[@]}"; do
  name=${consumer%.lean}
  df_gate "ordinary $name"
  python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$S/$consumer" \
    > "$LOGS/$name.log" 2>&1
done
df_gate 'ordinary generated public signatures'
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$S/Signatures.lean" \
  > "$LOGS/Signatures.log" 2>&1
printf 'PASS all eight external consumer replays and 47 generated public signatures\n'
python3 - "$LOGS/PublicAxioms.log" <<'PY'
from pathlib import Path
import re,sys
text=Path(sys.argv[1]).read_text()
reports=re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]",text,re.S)
assert len(reports)==47,len(reports)
allowed={'propext','Classical.choice','Quot.sound'}
for name,body in reports:
    axioms=set(re.findall(r'[A-Za-z_][A-Za-z0-9_.]*',body))
    assert axioms<=allowed,(name,axioms-allowed)
assert 'sorryAx' not in text and 'nativeDecide' not in text
print('PASS 47 standard-only public axiom reports')
PY

mapfile -t CHANGED < "$S/changed-modules.txt"
: > "$LOGS/artifact-hashes.log"
for module in "${CHANGED[@]}"; do
  path=${module//./\/}
  for ext in olean olean.private olean.server; do
    test -s "$WT/.lake/build/lib/lean/$path.$ext"
  done
  sha256sum "$WT"/.lake/build/lib/lean/"$path".olean* >> "$LOGS/artifact-hashes.log"
done
df_gate 'native LocalAxioms'
"$CHECKER" "$S/changed-modules.txt" TauCeti "$WT/.lake/build/lib/lean" > "$LOGS/native-axioms.log" 2>&1
rg -q 'checked 5 changed module\(s\), 245 declaration\(s\); 0 violation\(s\)' "$LOGS/native-axioms.log"
df_gate 'focused module-system checker'
python3 "$WRAP" --repo "$WT" lake env bash scripts/local-checks.sh module-system \
  --base "$BASE" --modules "$S/changed-modules.txt" --scoped > "$LOGS/module-system.log" 2>&1
rg -q 'all 5 (changed )?TauCeti module\(s\)|all 5 changed module\(s\)' "$LOGS/module-system.log"
printf 'PASS artifacts, native 245/0 and focused module-system\n'

df_gate 'exact-base scoped lint'
python3 "$WRAP" --repo "$WT" lake lint -- --base "$BASE" > "$LOGS/scoped-lint.log" 2>&1
rg -q "scope: scoped: against $BASE" "$LOGS/scoped-lint.log"
rg -q 'local-lint: checked 5 changed module\(s\), 237 declarations' "$LOGS/scoped-lint.log"
printf 'PASS exact-base scoped lint\n'

test "$(git rev-parse HEAD)" = "$HEAD"
test -z "$(git status --porcelain=v1)"
while IFS= read -r file; do cmp <(git show "$HEAD:$file") "$WT/$file"; done < "$S/actual-files.txt"
{
  date -u +'%Y-%m-%dT%H:%M:%SZ'
  git status --short --branch
  git rev-parse HEAD
  git diff --numstat "$BASE..$HEAD"
  sha256sum $(cat "$S/expected-files.txt") "${CONSUMERS[@]/#/$S/}" "$S/Signatures.lean"
  sha256sum "$S/actual-final.diff"
  df -h "$WT"
} > "$LOGS/final-state.log"
printf 'BOUNDARY SUM R6 EXACT-HEAD COORDINATOR AUDIT PASS\n'
