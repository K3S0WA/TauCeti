#!/usr/bin/env bash
set -euo pipefail
ROOT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo
WT="$ROOT/../sub-morse-triad-r3"
D="$ROOT/progress/checks/sub-morse-triad-r3/coordinator"
WRAP="$ROOT/.skill/tauceti-contribute/scripts/tauceti.py"
TOOLS="$ROOT/../.cache/uv/git-v2/checkouts/b7be95417f7fc7fa/c00ad20/tauceti_tools/assets/scripts"
BASE=889d196cf3a0de6adc10f4af973ade7627be7052
HEAD=4c2bfdc499deae0c61c9ad81510f889a1be561bc
CONSUMER="$ROOT/progress/checks/sub-morse-triad-r3/Consumer.lean"
NEGATIVE="$ROOT/.scratch/sub-morse-triad-r3/NegativePrivate.lean"
export TMPDIR="$ROOT/.scratch"
FILES=(
  TauCeti/Algebra/Order/Ring/Basic.lean
  TauCeti/Geometry/Manifold/Boundary/Interior.lean
  TauCeti/Geometry/Manifold/Morse/CriticalPoints.lean
  TauCeti/Geometry/Manifold/Morse/Interior.lean
  TauCeti/Geometry/Manifold/Morse/Triad/Basic.lean
  TauCeti/Geometry/Manifold/Morse/Triad/Existence.lean
  TauCeti/Topology/Algebra/Support.lean
)
MODULES=(
  TauCeti.Algebra.Order.Ring.Basic
  TauCeti.Geometry.Manifold.Boundary.Interior
  TauCeti.Geometry.Manifold.Morse.CriticalPoints
  TauCeti.Geometry.Manifold.Morse.Interior
  TauCeti.Geometry.Manifold.Morse.Triad.Basic
  TauCeti.Geometry.Manifold.Morse.Triad.Existence
  TauCeti.Topology.Algebra.Support
)
require_disk() {
  local label="$1" available
  available="$(df -Pk "$WT" | awk 'NR==2 {print $4}')"
  { printf '%s %s\n' "$(date -u +'%Y-%m-%dT%H:%M:%SZ')" "$label"; df -B1 "$WT"; } | tee -a "$D/disk.log"
  test "$available" -ge $((15 * 1024 * 1024))
}
: > "$D/disk.log"
test "$(git -C "$WT" rev-parse HEAD)" = "$HEAD"
test -z "$(git -C "$WT" status --porcelain=v1)"
test "$(git -C "$WT" merge-base "$BASE" "$HEAD")" = "$BASE"
test "$(git -C "$WT" diff --name-only "$BASE..$HEAD")" = $'TauCeti/Algebra/Order/Ring/Basic.lean\nTauCeti/Geometry/Manifold/Boundary/Interior.lean\nTauCeti/Geometry/Manifold/Morse/CriticalPoints.lean\nTauCeti/Geometry/Manifold/Morse/Interior.lean\nTauCeti/Geometry/Manifold/Morse/Triad/Basic.lean\nTauCeti/Geometry/Manifold/Morse/Triad/Existence.lean\nTauCeti/Topology/Algebra/Support.lean'
git -C "$WT" diff --check "$BASE..$HEAD"
for f in "${FILES[@]}"; do cmp <(git -C "$WT" show "$HEAD:$f") "$WT/$f"; done
added=$(git -C "$WT" diff --numstat "$BASE..$HEAD" | awk '{s += $1} END {print s + 0}')
test "$added" -le 3000
! rg -n '^[[:space:]]*(meta|axiom)\b|\b(sorry|native_decide|set_option)\b|^[[:space:]]*example\b' "${FILES[@]/#/$WT/}"
printf 'PASS exact clean head, seven-file scope, +%s additions and source guards\n' "$added"
python3 "$TOOLS/long_lines.py" "${FILES[@]/#/$WT/}" "$CONSUMER" "$NEGATIVE" > "$D/long-lines.log" 2>&1
set +e
python3 "$ROOT/.scratch/sub-accessible-pi/declaration_spans.py" "${FILES[@]/#/$WT/}" > "$D/declaration-spans.log"
set -e
python3 "$ROOT/.scratch/sub-accessible-pi/declaration_spans.py" "$CONSUMER" > "$D/consumer-spans.log"
python3 - "$D/declaration-spans.log" "$D/existence-spans-current.log" <<'PY'
from pathlib import Path
import re,sys
text=Path(sys.argv[1]).read_text()
maxima=[int(x) for x in re.findall(r'declarations: \d+; maximum span: (\d+)',text)]
assert maxima == [24,80,37,42,42,48,29],maxima
current=Path(sys.argv[2]).read_text()
assert 'exists_extended_of_approximation: lines 342-389, span 48' in current
assert 'declarations: 26; maximum span: 48' in current
preflight=Path('/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo/.scratch/sub-morse-triad-r3/character-spans-preflight.log').read_text()
assert 'All measured spans <=50 and all source/consumer lines <=100 Unicode characters.' in preflight
print('PASS declaration spans; inherited Boundary/Interior parser artifact is documented separately')
PY
printf 'PASS line-length and declaration-span checks\n'
rg 'Build completed successfully \(13012 jobs\)' "$D/final-build-complete.log"
printf 'PASS exact-head warning-fatal 13012-job build\n'
for i in "${!FILES[@]}"; do
  f="${FILES[$i]}"
  label="${f//\//_}"
  require_disk "replay-$label"
  python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$WT/$f" > "$D/replay-$label.log" 2>&1
done
printf 'PASS all seven exact-source warning-fatal replays\n'
require_disk ordinary-consumer
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$CONSUMER" > "$D/consumer.log" 2>&1
python3 - "$D/consumer.log" <<'PY'
from pathlib import Path
import re,sys
text=Path(sys.argv[1]).read_text()
reports=re.findall(r'depends on axioms:\s*\[(.*?)\]',text,re.S)
assert len(reports)==15, f'expected 15 axiom reports, got {len(reports)}'
allowed={'propext','Classical.choice','Quot.sound'}
for report in reports:
    got={x.strip() for x in re.sub(r'\s+',' ',report).split(',')}
    assert got <= allowed, got-allowed
print('PASS ordinary-import consumer and 15 standard-only axiom reports')
PY
require_disk negative-private
set +e
python3 "$WRAP" --repo "$WT" lake env lean "$NEGATIVE" > "$D/negative-private.log" 2>&1
status=$?
set -e
test "$status" -ne 0
python3 - "$D/negative-private.log" <<'PY'
from pathlib import Path
import sys
text=Path(sys.argv[1]).read_text()
count=text.count('Unknown identifier')+text.count('Unknown constant')
assert count==23, f'expected 23 inaccessible private/deleted names, got {count}'
assert 'sorryAx' not in text
print('PASS all 23 private/deleted names are inaccessible')
PY
printf '%s\n' "${MODULES[@]}" > "$D/modules.txt"
require_disk native-local-axioms
python3 "$WRAP" --repo "$WT" lake env python3 "$TOOLS/local_axioms.py" \
  --modules "$D/modules.txt" --artifacts "$WT/.lake/build/lib/lean" > "$D/native-axioms.log" 2>&1
rg -q '0 violation\(s\)' "$D/native-axioms.log"
rg 'local-axioms:' "$D/native-axioms.log"
require_disk focused-module-system
python3 "$WRAP" --repo "$WT" lake env bash scripts/local-checks.sh module-system \
  --scoped --modules "$D/modules.txt" > "$D/module-system.log" 2>&1
rg -q 'module-system: all 7 TauCeti module\(s\) opt into the module system' "$D/module-system.log"
printf 'PASS native LocalAxioms and focused module-system check\n'
require_disk exact-base-lint
python3 "$WRAP" --repo "$WT" lake lint -- --base "$BASE" > "$D/lint.log" 2>&1
rg -q "scope: scoped: against $BASE" "$D/lint.log"
rg -q '0 new,' "$D/lint.log"
rg 'local-lint:|diff size:|lint-dot-notation: [0-9]+ total' "$D/lint.log"
printf 'PASS exact-base scoped lint\n'
test "$(git -C "$WT" rev-parse HEAD)" = "$HEAD"
test -z "$(git -C "$WT" status --porcelain=v1)"
test "$(df -Pk "$WT" | awk 'NR==2 {print $4}')" -ge $((10 * 1024 * 1024))
{
  date -u +'%Y-%m-%dT%H:%M:%SZ'
  git -C "$WT" status --short --branch
  git -C "$WT" rev-parse HEAD
  sha256sum "${FILES[@]/#/$WT/}" "$CONSUMER"
  rg 'maximum span:' "$D/declaration-spans.log" "$D/consumer-spans.log"
  df -B1 "$WT"
} | tee "$D/final-state.log"
printf 'ALL COORDINATOR EXACT-HEAD LOCAL CHECKS PASS\n'
