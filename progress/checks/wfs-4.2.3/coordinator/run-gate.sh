#!/usr/bin/env bash
set -euo pipefail
ROOT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo
WT="$ROOT/../verify-accessible-lifting"
D="$ROOT/progress/checks/wfs-4.2.3/coordinator"
S="$ROOT/.scratch/accessible-lifting-m1"
WRAP="$ROOT/.skill/tauceti-contribute/scripts/tauceti.py"
TOOLS="$ROOT/../.cache/uv/git-v2/checkouts/b7be95417f7fc7fa/c00ad20/tauceti_tools/assets/scripts"
BASE=97470e1b997e8fe16b206699936724fff8ccc0af
HEAD=fe09e95b0e6614f277850b7e4b8793f1facc74e0
L=TauCeti/CategoryTheory/MorphismProperty/LeftLiftedWeakFactorization.lean
R=TauCeti/CategoryTheory/MorphismProperty/RightLiftedWeakFactorization.lean
LM=TauCeti.CategoryTheory.MorphismProperty.LeftLiftedWeakFactorization
RM=TauCeti.CategoryTheory.MorphismProperty.RightLiftedWeakFactorization
export TMPDIR="$ROOT/.scratch"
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
test "$(git -C "$WT" diff --name-only "$BASE..$HEAD")" = "$L"$'\n'"$R"
git -C "$WT" diff --numstat "$BASE..$HEAD" > "$D/numstat.txt"
printf '47\t1\t%s\n47\t2\t%s\n' "$L" "$R" | cmp - "$D/numstat.txt"
git -C "$WT" diff --check "$BASE..$HEAD"
cmp <(git -C "$WT" show "$HEAD:$L") "$WT/$L"
cmp <(git -C "$WT" show "$HEAD:$R") "$WT/$R"
! rg -n '^[[:space:]]*(meta|axiom)\b|\b(sorry|native_decide|set_option)\b|^[[:space:]]*example\b' "$WT/$L" "$WT/$R"
printf 'PASS exact clean head, +94/-3 scope and source guards\n'
python3 "$TOOLS/long_lines.py" "$WT/$L" "$WT/$R" \
  "$S/GeneralConsumer.lean" "$S/TypeZeroConsumer.lean" \
  "$S/Counterexamples.lean" "$S/LocalPresentabilityCounterexample.lean" > "$D/long-lines.log" 2>&1
python3 "$ROOT/.scratch/sub-accessible-pi/declaration_spans.py" "$WT/$L" > "$D/left-spans.log"
python3 "$ROOT/.scratch/sub-accessible-pi/declaration_spans.py" "$WT/$R" > "$D/right-spans.log"
printf 'PASS long lines and declaration spans\n'
require_disk build
python3 "$WRAP" --repo "$WT" lake build --wfail "$LM" "$RM" > "$D/build.log" 2>&1
rg 'Build completed successfully' "$D/build.log"
require_disk left-replay
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$WT/$L" > "$D/left-replay.log" 2>&1
require_disk right-replay
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$WT/$R" > "$D/right-replay.log" 2>&1
printf 'PASS warning-fatal build and both source replays\n'
for name in GeneralConsumer TypeZeroConsumer Counterexamples LocalPresentabilityCounterexample SignatureAxioms; do
  require_disk "$name"
  python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$S/$name.lean" > "$D/$name.log" 2>&1
done
python3 - "$D/SignatureAxioms.log" <<'PY'
from pathlib import Path
import re,sys
s=Path(sys.argv[1]).read_text()
reports=re.findall(r'depends on axioms:\s*\[(.*?)\]',s,re.S)
assert len(reports)==2,len(reports)
allowed={'propext','Classical.choice','Quot.sound'}
for report in reports:
    got={x.strip() for x in re.sub(r'\s+',' ',report).split(',')}
    assert got<=allowed,got-allowed
print('PASS general/Type0 consumers, Q3 counterexamples and two standard-only axiom reports')
PY
require_disk native-local-axioms
printf '%s\n' "$LM" "$RM" > "$D/modules.txt"
python3 "$WRAP" --repo "$WT" lake env python3 "$TOOLS/local_axioms.py" \
  --modules "$D/modules.txt" --artifacts "$WT/.lake/build/lib/lean" > "$D/native-axioms.log" 2>&1
rg -q '238 declaration\(s\); 0 violation\(s\)' "$D/native-axioms.log"
require_disk focused-module-system
python3 "$WRAP" --repo "$WT" lake env bash scripts/local-checks.sh module-system \
  --scoped --modules "$D/modules.txt" > "$D/module-system.log" 2>&1
rg -q 'module-system: all 2 TauCeti module\(s\) opt into the module system' "$D/module-system.log"
printf 'PASS native LocalAxioms and focused module-system\n'
require_disk exact-base-lint
python3 "$WRAP" --repo "$WT" lake lint -- --base "$BASE" > "$D/lint.log" 2>&1
rg -q "scope: scoped: against $BASE" "$D/lint.log"
rg -q 'diff size: \+94 / -3 across 2 files' "$D/lint.log"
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
  sha256sum "$WT/$L" "$WT/$R"
  rg 'maximum span:' "$D/left-spans.log" "$D/right-spans.log"
  df -B1 "$WT"
} | tee "$D/final-state.log"
printf 'ALL COORDINATOR EXACT-HEAD LOCAL CHECKS PASS\n'
