#!/usr/bin/env bash
set -euo pipefail
ROOT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo
WT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/verify-morse-triad-r5
S="$ROOT/.scratch/coordinator-review-morse-r5-e72fecff"
LOGS="$S/logs-r3"
WRAP="$ROOT/.skill/tauceti-contribute/scripts/tauceti.py"
BASE=e2c8ac2987a2e87e2003d6742532d36824f7ad20
OLD=2b17246dab9c14de2e45b1b9cffdaf66db78a8d9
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
test "$(git branch --show-current)" = pr/sub-morse-triad-r5
test -z "$(git status --porcelain=v1)"
test "$(git show -s --format='%an <%ae>' HEAD)" = 'K3S0WA <40498367+K3S0WA@users.noreply.github.com>'
git diff --name-only "$BASE..$HEAD" | sort > "$S/actual-files.txt"
cmp "$S/expected-files.txt" "$S/actual-files.txt"
git diff --check "$BASE..$HEAD"
test "$(git diff --shortstat "$BASE..$HEAD")" = ' 8 files changed, 656 insertions(+), 63 deletions(-)'
git diff "$BASE..$HEAD" > "$S/actual-final.diff"
while IFS= read -r file; do
  cmp <(git show "$HEAD:$file") "$WT/$file"
  cmp "$WT/$file" "$S/src/$file"
done < "$S/actual-files.txt"
! git diff "$BASE..$HEAD" | rg '^\+[^+].*(\bsorry\b|\badmit\b|native_decide|meta import|set_option|nolint|#eval|run_cmd|run_elab|run_tac|run_meta)'
! rg 'triadInterpolation' TauCeti/Geometry/Manifold/Morse/Triad/Existence.lean
! rg 'eventuallyEq_of_tsupport_sub_subset_compl' TauCeti/Topology/Algebra/Support.lean
! rg 'one_sub_mul_add_mul_eq_zero_iff' TauCeti/Algebra/Order/Ring/Basic.lean
rg -q 'public import TauCeti.Geometry.Manifold.ContMDiff.Splice' \
  TauCeti/Geometry/Manifold/Morse/Cerf/Splice.lean
rg -q 'mul_add_mul_eq_zero_iff_of_pos' TauCeti/Algebra/Order/Ring/Basic.lean
rg -q '@\[to_additive' TauCeti/Geometry/Manifold/Boundary/Interior.lean
rg -q 'Rewrite the pointwise splice as a splice of functions through the public evaluation equation' \
  TauCeti/Geometry/Manifold/Morse/Cerf/Splice.lean
printf 'PASS exact clean head, eight-file +656/-63 scope, required repairs and guards\n'

TC_REPO="$WT" TC_MAIN="$BASE" ML_REPO="$WT/.lake/packages/mathlib" ML_REV=HEAD \
  python3 "$S/review.py" "$HEAD" "$BASE" > "$LOGS/review-actual.log" 2>&1
cmp "$LOGS/review-actual.log" "$S/member-review-final.log"
printf 'PASS final review inventory reproduced\n'

python3 - <<'PY'
from pathlib import Path
root=Path('TauCeti')
s=Path('/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo/.scratch/coordinator-review-morse-r5-e72fecff')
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
assert len(actual)==139,len(actual)
print('PASS independently recomputed 139 changed/direct-importer targets')
PY

mapfile -t FILES < "$S/actual-files.txt"
mapfile -t CONSUMERS < "$S/consumers.txt"
python3 "$LONG_LINES" "${FILES[@]/#/$WT/}" "${CONSUMERS[@]/#/$S/}" > "$LOGS/long-lines.log" 2>&1
WT="$WT" S="$S" REF="$HEAD" BASE="$BASE" python3 "$S/inventory.py" \
  > "$LOGS/inventory.log" 2>&1
python3 - "$LOGS/inventory.log" <<'PY'
from pathlib import Path
import re,sys
text=Path(sys.argv[1]).read_text()
count=int(re.search(r'Changed declarations including proof-only changes: (\d+)',text).group(1))
span=int(re.search(r'Maximum declaration span: (\d+)',text).group(1))
assert count==39,count
assert span<=50,span
assert 'Spans over 50: []' in text
print(f'PASS 39 changed source declarations; maximum span {span}')
PY
rg -q 'mapsTo_criticalPoints_Ioo' "$S/PublicAxioms.lean"
printf 'PASS actual long-line and changed-declaration-only span checks\n'

mapfile -t MODULES < "$S/build-targets.txt"
df_gate 'warning-fatal 139-target build'
python3 "$WRAP" --repo "$WT" lake build --wfail "${MODULES[@]}" > "$LOGS/build.log" 2>&1
printf 'PASS warning-fatal 139-target build\n'

for file in "${FILES[@]}"; do
  name=$(basename "$file" .lean)
  df_gate "independent warning-fatal source replay $name"
  python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$S/src/$file" \
    > "$LOGS/replay-$name.log" 2>&1
done
printf 'PASS all eight independent exact-byte source replays\n'

for consumer in "${CONSUMERS[@]}"; do
  name=${consumer%.lean}
  df_gate "ordinary $name"
  python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$S/$consumer" \
    > "$LOGS/$name.log" 2>&1
done
printf 'PASS all eleven external consumer/signature/counterexample replays\n'
python3 - "$LOGS" "${CONSUMERS[@]}" <<'PY'
from pathlib import Path
import re,sys
logs=Path(sys.argv[1])
allowed={'propext','Classical.choice','Quot.sound'}
total=0
for consumer in sys.argv[2:]:
    name=consumer.removesuffix('.lean')
    text=(logs/f'{name}.log').read_text()
    reports=re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]",text,re.S)
    if name=='PublicAxioms':
        assert len(reports)==24,len(reports)
    for decl,body in reports:
        axioms=set(re.findall(r'[A-Za-z_][A-Za-z0-9_.]*',body))
        assert axioms<=allowed,(name,decl,axioms-allowed)
    assert 'sorryAx' not in text and 'nativeDecide' not in text
    total += len(reports)
print(f'PASS {total} standard-only axiom reports across consumers (24 principal)')
PY

mapfile -t CHANGED < "$S/modules.txt"
: > "$LOGS/artifact-hashes.log"
for module in "${CHANGED[@]}"; do
  path=${module//./\/}
  for ext in olean olean.private olean.server; do
    test -s "$WT/.lake/build/lib/lean/$path.$ext"
  done
  sha256sum "$WT"/.lake/build/lib/lean/"$path".olean* >> "$LOGS/artifact-hashes.log"
done
df_gate 'native LocalAxioms'
"$CHECKER" "$S/modules.txt" TauCeti "$WT/.lake/build/lib/lean" > "$LOGS/native-axioms.log" 2>&1
rg -q 'checked 8 changed module\(s\), 307 declaration\(s\); 0 violation\(s\)' "$LOGS/native-axioms.log"
df_gate 'focused module-system checker'
python3 "$WRAP" --repo "$WT" lake env bash scripts/local-checks.sh module-system \
  --base "$BASE" --modules "$S/modules.txt" --scoped > "$LOGS/module-system.log" 2>&1
rg -q 'all 8 (changed )?TauCeti module\(s\)|all 8 changed module\(s\)' "$LOGS/module-system.log"
printf 'PASS artifacts, native 307/0 and focused module-system\n'

df_gate 'exact-base scoped lint'
python3 "$WRAP" --repo "$WT" lake lint -- --base "$BASE" > "$LOGS/scoped-lint.log" 2>&1
rg -q "scope: scoped: against $BASE" "$LOGS/scoped-lint.log"
rg -q 'local-lint: checked 8 changed module\(s\), 301 declarations' "$LOGS/scoped-lint.log"
printf 'PASS exact-base scoped lint\n'

test "$(git rev-parse HEAD)" = "$HEAD"
test -z "$(git status --porcelain=v1)"
while IFS= read -r file; do cmp <(git show "$HEAD:$file") "$WT/$file"; done < "$S/actual-files.txt"
{
  date -u +'%Y-%m-%dT%H:%M:%SZ'
  git status --short --branch
  git rev-parse HEAD
  git diff --numstat "$BASE..$HEAD"
  sha256sum $(cat "$S/expected-files.txt") "${CONSUMERS[@]/#/$S/}"
  sha256sum "$S/actual-final.diff"
  df -h "$WT"
} > "$LOGS/final-state.log"
printf 'MORSE TRIAD R5 EXACT-HEAD COORDINATOR AUDIT PASS\n'
