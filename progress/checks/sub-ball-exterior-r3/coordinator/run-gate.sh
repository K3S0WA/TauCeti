#!/usr/bin/env bash
set -euo pipefail
ROOT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo
WT="$ROOT/../sub-ball-exterior-r3"
D="$ROOT/progress/checks/sub-ball-exterior-r3/coordinator"
WRAP="$ROOT/.skill/tauceti-contribute/scripts/tauceti.py"
TOOLS="$ROOT/../.cache/uv/git-v2/checkouts/b7be95417f7fc7fa/c00ad20/tauceti_tools/assets/scripts"
BASE=dd26dc68365111eccbb57cb23c9f3a6e95bd9d29
HEAD=b215155384b0bac8d1bb5a0cd0a0779138739fe6
OPEN="$WT/TauCeti/Analysis/Normed/Module/Ball/Opens.lean"
RADIAL="$WT/TauCeti/Analysis/Normed/Module/Ball/Homeomorph.lean"
BALL="$WT/TauCeti/Geometry/Manifold/Boundary/BallExterior.lean"
BOUNDED="$WT/TauCeti/Geometry/Manifold/Boundary/BoundedBallExterior.lean"
LOCAL="$WT/TauCeti/Geometry/Manifold/LocalDiffeomorph/Ball.lean"
CONSUMER="$ROOT/progress/checks/sub-ball-exterior-r3/Consumer.lean"
PRIVATE="$ROOT/progress/checks/sub-ball-exterior-r3/PrivateConsumer.lean"
export TMPDIR="$ROOT/.scratch"
require_disk() {
  local label="$1" available
  available="$(df -Pk "$WT" | awk 'NR==2 {print $4}')"
  { printf '%s %s\n' "$(date -u +'%Y-%m-%dT%H:%M:%SZ')" "$label"; df -B1 "$WT"; } | tee -a "$D/disk.log"
  test "$available" -ge $((15 * 1024 * 1024))
}
: > "$D/disk.log"
test "$(git -C "$WT" branch --show-current)" = pr/sub-ball-exterior-r3
test "$(git -C "$WT" rev-parse HEAD)" = "$HEAD"
test "$(git -C "$WT" rev-parse HEAD^)" = "$BASE"
test -z "$(git -C "$WT" status --porcelain=v1)"
test "$(git -C "$WT" diff --name-only "$BASE..$HEAD")" = $'TauCeti/Analysis/Normed/Module/Ball/Homeomorph.lean\nTauCeti/Analysis/Normed/Module/Ball/Opens.lean\nTauCeti/Geometry/Manifold/Boundary/BallExterior.lean\nTauCeti/Geometry/Manifold/Boundary/BoundedBallExterior.lean\nTauCeti/Geometry/Manifold/LocalDiffeomorph/Ball.lean'
git -C "$WT" diff --check "$BASE..$HEAD"
! rg -n '^[[:space:]]*(meta|axiom)\b|\b(sorry|native_decide|set_option)\b|^[[:space:]]*example\b|^(<<<<<<<|=======|>>>>>>>)' "$OPEN" "$RADIAL" "$BALL" "$BOUNDED" "$LOCAL"
! rg -n 'BoundarylessManifold|\bomit\b|imageRadialAnnulus|boundedRadialAnnulus|norm_boundedRadialBicollar_source|radial_time_iff_one_le_radius|import all Mathlib.Geometry.Manifold.LocalDiffeomorph' "$BOUNDED" "$LOCAL"
printf 'PASS exact clean head, scope, and source guards\n'
python3 "$TOOLS/long_lines.py" "$OPEN" "$RADIAL" "$BALL" "$BOUNDED" "$LOCAL" "$CONSUMER" "$PRIVATE" > "$D/long-lines.log" 2>&1
for spec in OPEN RADIAL BOUNDED LOCAL CONSUMER; do
  file="${!spec}"
  python3 "$ROOT/.scratch/sub-accessible-pi/declaration_spans.py" "$file" > "$D/${spec,,}-spans.log"
done
# The inherited ballExteriorBoundaryDiffeomorph declaration has span 51; only docstrings changed.
python3 "$ROOT/.scratch/sub-accessible-pi/declaration_spans.py" "$BALL" > "$D/ball-spans.log" || true
rg -q 'maximum span: 51' "$D/ball-spans.log"
printf 'PASS long lines and declaration spans (inherited ballExteriorBoundaryDiffeomorph 51)\n'
require_disk named-build
python3 "$WRAP" --repo "$WT" lake build --wfail TauCeti.Analysis.Normed.Module.Ball.Opens TauCeti.Analysis.Normed.Module.Ball.Homeomorph TauCeti.Geometry.Manifold.Boundary.BallExterior TauCeti.Geometry.Manifold.Boundary.BoundedBallExterior TauCeti.Geometry.Manifold.LocalDiffeomorph.Ball > "$D/build.log" 2>&1
rg 'Build completed successfully' "$D/build.log"
for spec in OPEN RADIAL BALL BOUNDED LOCAL; do
  file="${!spec}"
  require_disk "${spec,,}-replay"
  python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$file" > "$D/${spec,,}-replay.log" 2>&1
done
printf 'PASS all five exact-source warning-fatal replays\n'
require_disk ordinary-consumer
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$CONSUMER" > "$D/consumer.log" 2>&1
python3 - "$D/consumer.log" <<'PY'
from pathlib import Path
import re,sys
s=Path(sys.argv[1]).read_text()
reports=re.findall(r"depends on axioms:\s*\[(.*?)\]",s,re.S)
assert len(reports)==27,len(reports)
allowed={'propext','Classical.choice','Quot.sound'}
for report in reports:
    got={x.strip() for x in re.sub(r'\s+',' ',report).split(',')}
    assert got<=allowed,got-allowed
print('PASS ordinary-import consumer and 27 standard-only axiom reports')
PY
python3 "$WRAP" --repo "$WT" lake env lean "$PRIVATE" > "$D/private-consumer.log" 2>&1 || true
python3 - "$D/private-consumer.log" <<'PY'
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
names=['boundedBallExteriorSuccChartedSpace','boundary_boundedBallExteriorSuccChartedSpace',
'interior_boundedBallExteriorSuccChartedSpace','isManifold_boundedBallExteriorSuccChartedSpace',
'contMDiff_subtypeVal_boundedBallExteriorSuccChartedSpace','boundedBallExteriorChartedSpace_succ',
'imageRadialAnnulus','boundedRadialAnnulus','boundedRadialAnnulus_eq',
'norm_boundedRadialBicollar_source','radial_time_iff_one_le_radius']
for name in names:
    assert 'Unknown identifier' in s and name in s,name
assert s.count('Unknown identifier')==len(names),s.count('Unknown identifier')
print(f'PASS all {len(names)} private/deleted names are inaccessible')
PY
printf '%s\n' TauCeti.Analysis.Normed.Module.Ball.Opens TauCeti.Analysis.Normed.Module.Ball.Homeomorph TauCeti.Geometry.Manifold.Boundary.BallExterior TauCeti.Geometry.Manifold.Boundary.BoundedBallExterior TauCeti.Geometry.Manifold.LocalDiffeomorph.Ball > "$D/modules.txt"
require_disk native-local-axioms
python3 "$WRAP" --repo "$WT" lake env python3 "$TOOLS/local_axioms.py" --modules "$D/modules.txt" --artifacts "$WT/.lake/build/lib/lean" > "$D/native-axioms.log" 2>&1
rg -q '0 violation\(s\)' "$D/native-axioms.log"
rg 'local-axioms:' "$D/native-axioms.log"
require_disk focused-module-system
python3 "$WRAP" --repo "$WT" lake env bash scripts/local-checks.sh module-system --scoped --modules "$D/modules.txt" > "$D/module-system.log" 2>&1
rg -q 'module-system: all 5 TauCeti module\(s\) opt into the module system' "$D/module-system.log"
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
  sha256sum "$OPEN" "$RADIAL" "$BALL" "$BOUNDED" "$LOCAL" "$CONSUMER"
  rg 'maximum span:' "$D"/*-spans.log
  df -B1 "$WT"
} | tee "$D/final-state.log"
printf 'ALL COORDINATOR EXACT-HEAD LOCAL CHECKS PASS\n'
