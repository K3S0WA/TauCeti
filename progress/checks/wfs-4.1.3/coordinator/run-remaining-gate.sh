#!/usr/bin/env bash
set -euo pipefail
ROOT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo
WT="$ROOT/../verify-cat-presentability"
D="$ROOT/progress/checks/wfs-4.1.3/coordinator"
WRAP="$ROOT/.skill/tauceti-contribute/scripts/tauceti.py"
TOOLS="$ROOT/../.cache/uv/git-v2/checkouts/b7be95417f7fc7fa/c00ad20/tauceti_tools/assets/scripts"
BASE=317e48a258d0465b14d18051e8204352441fd701
HEAD=fb3be1611f5f317993bedb98549f4f4ad424944b
FILE="$WT/TauCeti/CategoryTheory/MorphismProperty/RightLiftedAccessible.lean"
MODULE=TauCeti.CategoryTheory.MorphismProperty.RightLiftedAccessible
CONSUMER="$ROOT/.ultramath/smy6gkf4d/m1/Consumer.lean"
export TMPDIR="$ROOT/.scratch"
require_disk() {
  local label="$1" available
  available="$(df -Pk "$WT" | awk 'NR==2 {print $4}')"
  { printf '%s %s\n' "$(date -u +'%Y-%m-%dT%H:%M:%SZ')" "$label"; df -B1 "$WT"; } | tee -a "$D/disk.log"
  test "$available" -ge $((15 * 1024 * 1024))
}
test "$(git -C "$WT" branch --show-current)" = integrated/mc-cat-model
test "$(git -C "$WT" rev-parse HEAD)" = "$HEAD"
test "$(git -C "$WT" rev-parse HEAD^)" = "$BASE"
test -z "$(git -C "$WT" status --porcelain=v1)"
test "$(git -C "$WT" diff --name-only "$BASE..$HEAD")" = TauCeti/CategoryTheory/MorphismProperty/RightLiftedAccessible.lean
test "$(git -C "$WT" diff --numstat "$BASE..$HEAD")" = $'445\t0\tTauCeti/CategoryTheory/MorphismProperty/RightLiftedAccessible.lean'
git -C "$WT" diff --check "$BASE..$HEAD"
cmp <(git -C "$WT" show "$HEAD:TauCeti/CategoryTheory/MorphismProperty/RightLiftedAccessible.lean") "$FILE"
cmp "$ROOT/.ultramath/smy6gkf4d/m1/RightLiftedAccessible.lean" "$FILE"
test "$(sha256sum "$FILE" | cut -d' ' -f1)" = 8d71911b1f9b016b3b2d1b14784c68877bf2d634cfd2e1f473ce9b8925f19961
test "$(sha256sum "$CONSUMER" | cut -d' ' -f1)" = d5299b8635e96006565d3d4d30815b090df8d68ef9cdbd0c42b5752b8a387b39
! rg -n '^[[:space:]]*(meta|axiom)\b|\b(sorry|native_decide|set_option)\b|^[[:space:]]*example\b|^(<<<<<<<|=======|>>>>>>>)' "$FILE" "$CONSUMER"
printf 'PASS exact clean head, source identity, scope, and source guards\n'
python3 "$TOOLS/long_lines.py" "$FILE" "$CONSUMER" > "$D/long-lines.log" 2>&1
python3 "$ROOT/.scratch/sub-accessible-pi/declaration_spans.py" "$FILE" > "$D/declaration-spans.log" 2>&1
python3 "$ROOT/.scratch/sub-accessible-pi/declaration_spans.py" "$CONSUMER" > "$D/consumer-declaration-spans.log" 2>&1
rg -q 'declarations: 29; maximum span: 45' "$D/declaration-spans.log"
rg -q 'declarations: 4; maximum span: 21' "$D/consumer-declaration-spans.log"
printf 'PASS long lines and declaration spans (module 29/max 45; consumer 4/max 21)\n'
require_disk source-replay
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$FILE" > "$D/source-replay.log" 2>&1
printf 'PASS exact-source warning-fatal replay\n'
require_disk ordinary-consumer
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$CONSUMER" > "$D/consumer.log" 2>&1
python3 - "$D/consumer.log" <<'PY'
from pathlib import Path
import re
import sys
allowed = {"propext", "Classical.choice", "Quot.sound"}
reports = re.findall(r"depends on axioms:\s*\[(.*?)\]", Path(sys.argv[1]).read_text(), re.S)
assert len(reports) == 12, len(reports)
for report in reports:
    axioms = {part.strip() for part in re.sub(r"\s+", " ", report).split(",")}
    assert axioms <= allowed, axioms - allowed
print("PASS ordinary consumer and 12 standard-only axiom reports")
PY
printf '%s\n' "$MODULE" > "$D/modules.txt"
require_disk native-local-axioms
python3 "$WRAP" --repo "$WT" lake env python3 "$TOOLS/local_axioms.py" \
  --modules "$D/modules.txt" --artifacts "$WT/.lake/build/lib/lean" > "$D/native-axioms.log" 2>&1
rg -q 'checked 1 changed module\(s\), 72 declaration\(s\); 0 violation\(s\)' "$D/native-axioms.log"
printf 'PASS native LocalAxioms (72 declarations, zero violations)\n'
require_disk focused-module-system
python3 "$WRAP" --repo "$WT" lake env bash scripts/local-checks.sh module-system \
  --scoped --modules "$D/modules.txt" > "$D/module-system.log" 2>&1
rg -q 'module-system: all 1 TauCeti module\(s\) opt into the module system' "$D/module-system.log"
printf 'PASS focused module-system check\n'
require_disk exact-base-lint
python3 "$WRAP" --repo "$WT" lake lint -- --base "$BASE" > "$D/scoped-lint.log" 2>&1
rg -q "scope: scoped: against $BASE" "$D/scoped-lint.log"
rg -q 'diff size: \+445 / -0 across 1 files' "$D/scoped-lint.log"
rg -q 'local-lint: checked 1 changed module\(s\), 72 declarations' "$D/scoped-lint.log"
rg -q '0 new,' "$D/scoped-lint.log"
printf 'PASS exact-base scoped lint (72 declarations, zero new findings; baseline-ratcheting informational)\n'
test "$(git -C "$WT" rev-parse HEAD)" = "$HEAD"
test -z "$(git -C "$WT" status --porcelain=v1)"
cmp <(git -C "$WT" show "$HEAD:TauCeti/CategoryTheory/MorphismProperty/RightLiftedAccessible.lean") "$FILE"
test "$(df -Pk "$WT" | awk 'NR==2 {print $4}')" -ge $((10 * 1024 * 1024))
{
  date -u +'%Y-%m-%dT%H:%M:%SZ'
  git -C "$WT" status --short --branch
  git -C "$WT" rev-parse HEAD
  sha256sum "$FILE" "$CONSUMER"
  rg 'Build completed successfully' "$ROOT/progress/checks/wfs-4.1.3/coordinator-build.log"
  rg 'local-axioms:' "$D/native-axioms.log"
  rg 'module-system:' "$D/module-system.log"
  rg 'local-lint:|diff size:|lint-dot-notation: [0-9]+ total|baseline entries' "$D/scoped-lint.log"
  rg 'maximum span:' "$D/declaration-spans.log" "$D/consumer-declaration-spans.log"
  df -B1 "$WT"
} | tee "$D/final-state.log"
printf 'ALL COORDINATOR EXACT-HEAD LOCAL CHECKS PASS\n'
