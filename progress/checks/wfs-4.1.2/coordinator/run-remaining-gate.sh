#!/usr/bin/env bash
set -euo pipefail
ROOT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo
WT="$ROOT/../verify-cat-presentability"
D="$ROOT/progress/checks/wfs-4.1.2/coordinator"
WRAP="$ROOT/.skill/tauceti-contribute/scripts/tauceti.py"
TOOLS="$ROOT/../.cache/uv/git-v2/checkouts/b7be95417f7fc7fa/c00ad20/tauceti_tools/assets/scripts"
BASE=247190b03c31ef33412ab71252c9de30ed0b8ce6
HEAD=db4b56294660d5b66d82922a2cf3b014b7eb78f3
FILE="$WT/TauCeti/CategoryTheory/MorphismProperty/LeftLiftedAccessible.lean"
MODULE=TauCeti.CategoryTheory.MorphismProperty.LeftLiftedAccessible
CONSUMER="$ROOT/.ultramath/smy6caxig/m1/LeftLiftedAccessibleConsumer.lean"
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
test "$(git -C "$WT" diff --name-only "$BASE..$HEAD")" = TauCeti/CategoryTheory/MorphismProperty/LeftLiftedAccessible.lean
test "$(git -C "$WT" diff --numstat "$BASE..$HEAD")" = $'391\t0\tTauCeti/CategoryTheory/MorphismProperty/LeftLiftedAccessible.lean'
git -C "$WT" diff --check "$BASE..$HEAD"
cmp <(git -C "$WT" show "$HEAD:TauCeti/CategoryTheory/MorphismProperty/LeftLiftedAccessible.lean") "$FILE"
cmp "$ROOT/.ultramath/smy6caxig/m1/Prototype.lean" "$FILE"
test "$(sha256sum "$FILE" | cut -d' ' -f1)" = a40052375f3d558c6b7c00aed643ae6b48fadaff0a9899af6876829f89e36b0b
test "$(sha256sum "$CONSUMER" | cut -d' ' -f1)" = 7cb07fe043ac02964bcab00360b340040e23ab067ae016d6a19fc8440a9757f3
! rg -n '^[[:space:]]*(meta|axiom)\b|\b(sorry|native_decide|set_option)\b|^[[:space:]]*example\b|^(<<<<<<<|=======|>>>>>>>)' "$FILE" "$CONSUMER"
printf 'PASS exact clean head, source identity, scope, and source guards\n'
python3 "$TOOLS/long_lines.py" "$FILE" "$CONSUMER" > "$D/long-lines.log" 2>&1
python3 "$ROOT/.scratch/sub-accessible-pi/declaration_spans.py" "$FILE" > "$D/declaration-spans.log" 2>&1
rg -q 'declarations: 26; maximum span: 46' "$D/declaration-spans.log"
printf 'PASS long lines and declaration spans (26 declarations, maximum 46)\n'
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
assert len(reports) == 6, len(reports)
for report in reports:
    axioms = {part.strip() for part in re.sub(r"\s+", " ", report).split(",")}
    assert axioms <= allowed, axioms - allowed
print("PASS ordinary consumer and 6 standard-only axiom reports")
PY
printf '%s\n' "$MODULE" > "$D/modules.txt"
require_disk native-local-axioms
python3 "$WRAP" --repo "$WT" lake env python3 "$TOOLS/local_axioms.py" \
  --modules "$D/modules.txt" --artifacts "$WT/.lake/build/lib/lean" > "$D/native-axioms.log" 2>&1
rg -q 'checked 1 changed module\(s\), 70 declaration\(s\); 0 violation\(s\)' "$D/native-axioms.log"
printf 'PASS native LocalAxioms (70 declarations, zero violations)\n'
require_disk exact-base-lint
python3 "$WRAP" --repo "$WT" lake lint -- --base "$BASE" > "$D/scoped-lint.log" 2>&1
rg -q "scope: scoped: against $BASE" "$D/scoped-lint.log"
rg -q 'diff size: \+391 / -0 across 1 files' "$D/scoped-lint.log"
rg -q 'local-lint: checked 1 changed module\(s\), 70 declarations' "$D/scoped-lint.log"
rg -q '0 new,' "$D/scoped-lint.log"
printf 'PASS exact-base scoped lint (70 declarations, zero new findings; baseline-ratcheting informational)\n'
test "$(git -C "$WT" rev-parse HEAD)" = "$HEAD"
test -z "$(git -C "$WT" status --porcelain=v1)"
cmp <(git -C "$WT" show "$HEAD:TauCeti/CategoryTheory/MorphismProperty/LeftLiftedAccessible.lean") "$FILE"
test "$(df -Pk "$WT" | awk 'NR==2 {print $4}')" -ge $((10 * 1024 * 1024))
{
  date -u +'%Y-%m-%dT%H:%M:%SZ'
  git -C "$WT" status --short --branch
  git -C "$WT" rev-parse HEAD
  sha256sum "$FILE" "$CONSUMER"
  rg 'Build completed successfully' "$ROOT/progress/checks/wfs-4.1.2/coordinator-build.log"
  rg 'local-axioms:' "$D/native-axioms.log"
  rg 'local-lint:|diff size:' "$D/scoped-lint.log"
  rg 'maximum span:' "$D/declaration-spans.log"
  df -B1 "$WT"
} | tee "$D/final-state.log"
printf 'ALL COORDINATOR EXACT-HEAD LOCAL CHECKS PASS\n'
