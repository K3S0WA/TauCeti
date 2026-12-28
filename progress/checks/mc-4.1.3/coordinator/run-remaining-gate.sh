#!/usr/bin/env bash
set -euo pipefail
ROOT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo
WT="$ROOT/../verify-cat-presentability"
D="$ROOT/progress/checks/mc-4.1.3/coordinator"
WRAP="$ROOT/.skill/tauceti-contribute/scripts/tauceti.py"
TOOLS="$ROOT/../.cache/uv/git-v2/checkouts/b7be95417f7fc7fa/c00ad20/tauceti_tools/assets/scripts"
BASE=faf3eece0d7690dffb8f6237a79093751bc21b49
HEAD=069475bc8dbc2e8d2a01e14e9a74ad98a3d10fcc
FILE="$WT/TauCeti/AlgebraicTopology/ModelCategory/AccessibleClasses.lean"
MODULE=TauCeti.AlgebraicTopology.ModelCategory.AccessibleClasses
CONSUMER="$ROOT/.ultramath/smy6lsq2n/m1/AccessibleClassesConsumer.lean"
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
test "$(git -C "$WT" diff --name-only "$BASE..$HEAD")" = TauCeti/AlgebraicTopology/ModelCategory/AccessibleClasses.lean
test "$(git -C "$WT" diff --numstat "$BASE..$HEAD")" = $'387\t0\tTauCeti/AlgebraicTopology/ModelCategory/AccessibleClasses.lean'
git -C "$WT" diff --check "$BASE..$HEAD"
cmp <(git -C "$WT" show "$HEAD:TauCeti/AlgebraicTopology/ModelCategory/AccessibleClasses.lean") "$FILE"
test "$(sha256sum "$FILE" | cut -d' ' -f1)" = 14c048b0d908da15f28929c209f46a2fcd5536a5cccfd233609478fe6859652f
! rg -n '^[[:space:]]*(meta|axiom)\b|\b(sorry|native_decide|set_option)\b|^[[:space:]]*example\b|^(<<<<<<<|=======|>>>>>>>)' "$FILE" "$CONSUMER"
printf 'PASS exact clean head, source identity, scope, and source guards\n'
python3 "$TOOLS/long_lines.py" "$FILE" "$CONSUMER" > "$D/long-lines.log" 2>&1
python3 "$ROOT/.scratch/sub-accessible-pi/declaration_spans.py" "$FILE" > "$D/declaration-spans.log" 2>&1
python3 "$ROOT/.scratch/sub-accessible-pi/declaration_spans.py" "$CONSUMER" > "$D/consumer-declaration-spans.log" 2>&1
rg -q 'declarations: 28; maximum span: 34' "$D/declaration-spans.log"
rg -q 'declarations: 13; maximum span: 18' "$D/consumer-declaration-spans.log"
printf 'PASS long lines and declaration spans (library 28/max 34; consumer 13/max 18)\n'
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
assert len(reports) == 9, len(reports)
for report in reports:
    axioms = {part.strip() for part in re.sub(r"\s+", " ", report).split(",")}
    assert axioms <= allowed, axioms - allowed
print("PASS ordinary Type consumer and 9 standard-only axiom reports")
PY
printf '%s\n' "$MODULE" > "$D/modules.txt"
require_disk native-local-axioms
python3 "$WRAP" --repo "$WT" lake env python3 "$TOOLS/local_axioms.py" \
  --modules "$D/modules.txt" --artifacts "$WT/.lake/build/lib/lean" > "$D/native-axioms.log" 2>&1
rg -q 'checked 1 changed module\(s\), 47 declaration\(s\); 0 violation\(s\)' "$D/native-axioms.log"
printf 'PASS native LocalAxioms (47 declarations, zero violations)\n'
require_disk exact-base-lint
python3 "$WRAP" --repo "$WT" lake lint -- --base "$BASE" > "$D/scoped-lint.log" 2>&1
rg -q "scope: scoped: against $BASE" "$D/scoped-lint.log"
rg -q 'diff size: \+387 / -0 across 1 files' "$D/scoped-lint.log"
rg -q 'local-lint: checked 1 changed module\(s\), 47 declarations' "$D/scoped-lint.log"
rg -q '0 new, 0 ratchetable' "$D/scoped-lint.log"
printf 'PASS exact-base scoped lint (47 declarations, zero findings)\n'
test "$(git -C "$WT" rev-parse HEAD)" = "$HEAD"
test -z "$(git -C "$WT" status --porcelain=v1)"
cmp <(git -C "$WT" show "$HEAD:TauCeti/AlgebraicTopology/ModelCategory/AccessibleClasses.lean") "$FILE"
test "$(df -Pk "$WT" | awk 'NR==2 {print $4}')" -ge $((10 * 1024 * 1024))
{
  date -u +'%Y-%m-%dT%H:%M:%SZ'
  git -C "$WT" status --short --branch
  git -C "$WT" rev-parse HEAD
  sha256sum "$FILE" "$CONSUMER"
  rg 'Build completed successfully' "$D/build.log"
  rg 'local-axioms:' "$D/native-axioms.log"
  rg 'local-lint:|diff size:|lint-dot-notation: [0-9]+ total|baseline entries' "$D/scoped-lint.log"
  rg 'maximum span:' "$D/declaration-spans.log" "$D/consumer-declaration-spans.log"
  df -B1 "$WT"
} | tee "$D/final-state.log"
printf 'ALL COORDINATOR EXACT-HEAD LOCAL CHECKS PASS\n'
