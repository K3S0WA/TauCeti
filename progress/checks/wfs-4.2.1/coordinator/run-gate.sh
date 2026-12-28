#!/usr/bin/env bash
set -euo pipefail
ROOT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo
WT="$ROOT/../verify-cat-presentability"
D="$ROOT/progress/checks/wfs-4.2.1/coordinator"
WRAP="$ROOT/.skill/tauceti-contribute/scripts/tauceti.py"
TOOLS="$ROOT/../.cache/uv/git-v2/checkouts/b7be95417f7fc7fa/c00ad20/tauceti_tools/assets/scripts"
BASE=069475bc8dbc2e8d2a01e14e9a74ad98a3d10fcc
HEAD=2de8e7ccdbb5f82ad5d80c3110f8c4edb041f6e6
CLOVEN="$WT/TauCeti/CategoryTheory/MorphismProperty/Cloven.lean"
LIFTED="$WT/TauCeti/CategoryTheory/MorphismProperty/LiftedFactorization.lean"
CONSUMER="$ROOT/progress/checks/wfs-4.2.1/Consumer.lean"
AXIOMS="$ROOT/.ultramath/smy6sg5d8/m1/.scratch/Axioms.lean"
SIMP="$ROOT/.ultramath/smy6sg5d8/m1/.scratch/SimpAudit.lean"
export TMPDIR="$ROOT/.scratch"
require_disk() {
  local label="$1" available
  available="$(df -Pk "$WT" | awk 'NR==2 {print $4}')"
  { printf '%s %s\n' "$(date -u +'%Y-%m-%dT%H:%M:%SZ')" "$label"; df -B1 "$WT"; } | tee -a "$D/disk.log"
  test "$available" -ge $((15 * 1024 * 1024))
}
: > "$D/disk.log"
test "$(git -C "$WT" branch --show-current)" = wfs/cloven-factorization
test "$(git -C "$WT" rev-parse HEAD)" = "$HEAD"
git -C "$WT" merge-base --is-ancestor "$BASE" "$HEAD"
test -z "$(git -C "$WT" status --porcelain=v1)"
test "$(git -C "$WT" diff --name-only "$BASE..$HEAD")" = $'TauCeti/CategoryTheory/MorphismProperty/Cloven.lean\nTauCeti/CategoryTheory/MorphismProperty/LiftedFactorization.lean'
test "$(git -C "$WT" diff --numstat "$BASE..$HEAD")" = $'83\t0\tTauCeti/CategoryTheory/MorphismProperty/Cloven.lean\n1048\t0\tTauCeti/CategoryTheory/MorphismProperty/LiftedFactorization.lean'
git -C "$WT" diff --check "$BASE..$HEAD"
cmp <(git -C "$WT" show "$HEAD:TauCeti/CategoryTheory/MorphismProperty/Cloven.lean") "$CLOVEN"
cmp <(git -C "$WT" show "$HEAD:TauCeti/CategoryTheory/MorphismProperty/LiftedFactorization.lean") "$LIFTED"
cmp "$ROOT/.ultramath/smy6sg5d8/m1/.scratch/final/Cloven.lean" "$CLOVEN"
cmp "$ROOT/.ultramath/smy6sg5d8/m1/.scratch/final/LiftedFactorization.lean" "$LIFTED"
! rg -n '^[[:space:]]*(meta|axiom)\b|\b(sorry|native_decide|set_option)\b|^[[:space:]]*example\b|^(<<<<<<<|=======|>>>>>>>)' "$CLOVEN" "$LIFTED"
printf 'PASS exact clean head, hashes, +1131/-0 scope, and source guards\n'
python3 "$TOOLS/long_lines.py" "$CLOVEN" "$LIFTED" "$CONSUMER" > "$D/long-lines.log" 2>&1
python3 "$ROOT/.scratch/sub-accessible-pi/declaration_spans.py" "$CLOVEN" > "$D/cloven-spans.log"
python3 "$ROOT/.scratch/sub-accessible-pi/declaration_spans.py" "$LIFTED" > "$D/lifted-spans.log"
python3 "$ROOT/.scratch/sub-accessible-pi/declaration_spans.py" "$CONSUMER" > "$D/consumer-spans.log"
printf 'PASS actual long-line and declaration-span checks\n'
require_disk named-build
python3 "$WRAP" --repo "$WT" lake build --wfail TauCeti.CategoryTheory.MorphismProperty.Cloven TauCeti.CategoryTheory.MorphismProperty.LiftedFactorization > "$D/build.log" 2>&1
rg 'Build completed successfully' "$D/build.log"
require_disk cloven-replay
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$CLOVEN" > "$D/cloven-replay.log" 2>&1
require_disk lifted-replay
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$LIFTED" > "$D/lifted-replay.log" 2>&1
printf 'PASS both exact-source warning-fatal replays\n'
require_disk ordinary-consumer
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$CONSUMER" > "$D/type-zero.log" 2>&1
require_disk simp-audit
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$SIMP" > "$D/simp-audit.log" 2>&1
require_disk public-axioms
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$AXIOMS" > "$D/axioms.log" 2>&1
python3 - "$D/axioms.log" <<'PY'
from pathlib import Path
import re,sys
s=Path(sys.argv[1]).read_text()
reports=re.findall(r"depends on axioms:\s*\[(.*?)\]",s,re.S)
assert len(reports)==74,len(reports)
allowed={'propext','Classical.choice','Quot.sound'}
for report in reports:
    got={x.strip() for x in re.sub(r'\s+',' ',report).split(',')}
    assert got<=allowed,got-allowed
print('PASS arbitrary-F/Type0 consumers, simp audit, and 74 standard-only axiom reports')
PY
printf '%s\n' TauCeti.CategoryTheory.MorphismProperty.Cloven TauCeti.CategoryTheory.MorphismProperty.LiftedFactorization > "$D/modules.txt"
require_disk native-local-axioms
python3 "$WRAP" --repo "$WT" lake env python3 "$TOOLS/local_axioms.py" --modules "$D/modules.txt" --artifacts "$WT/.lake/build/lib/lean" > "$D/native-axioms.log" 2>&1
rg -q '0 violation\(s\)' "$D/native-axioms.log"
rg 'local-axioms:' "$D/native-axioms.log"
require_disk focused-module-system
python3 "$WRAP" --repo "$WT" lake env bash scripts/local-checks.sh module-system --scoped --modules "$D/modules.txt" > "$D/module-system.log" 2>&1
rg -q 'module-system: all 2 TauCeti module\(s\) opt into the module system' "$D/module-system.log"
printf 'PASS native LocalAxioms and focused module-system check\n'
require_disk exact-base-lint
python3 "$WRAP" --repo "$WT" lake lint -- --base "$BASE" > "$D/lint.log" 2>&1
rg -q "scope: scoped: against $BASE" "$D/lint.log"
rg -q 'diff size: \+1131 / -0 across 2 files' "$D/lint.log"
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
  sha256sum "$CLOVEN" "$LIFTED" "$CONSUMER"
  rg 'maximum span:' "$D/cloven-spans.log" "$D/lifted-spans.log" "$D/consumer-spans.log"
  df -B1 "$WT"
} | tee "$D/final-state.log"
printf 'ALL COORDINATOR EXACT-HEAD LOCAL CHECKS PASS\n'
