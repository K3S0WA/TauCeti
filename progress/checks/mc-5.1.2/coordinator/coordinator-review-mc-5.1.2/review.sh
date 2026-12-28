#!/usr/bin/env bash
set -euo pipefail
ROOT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo
WT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/verify-accessible-lifting
S="$ROOT/.scratch/coordinator-review-mc-5.1.2"
LOGS="$S/logs"
WRAP="$ROOT/.skill/tauceti-contribute/scripts/tauceti.py"
BASE=fe09e95b0e6614f277850b7e4b8793f1facc74e0
HEAD=074ca4f3348c5b9b68238b868109830d94e4485d
FILE=TauCeti/AlgebraicTopology/ModelCategory/AccessibleInduced.lean
MODULE=TauCeti.AlgebraicTopology.ModelCategory.AccessibleInduced
CHECKER="$ROOT/../.cache/tauceti/local-axioms/415af1829f155d3599f8b15b6f1f981c66c7cdba769d906fb9d23a35fc04707e"
LONG_LINES="$ROOT/../.cache/uv/git-v2/checkouts/b7be95417f7fc7fa/c00ad20/tauceti_tools/assets/scripts/long_lines.py"
export TMPDIR="$ROOT/.scratch"
mkdir -p "$LOGS"
: > "$LOGS/final-df-checks.log"

df_gate() {
  local label="$1"
  local available
  available=$(df -Pk "$WT" | tail -1 | tr -s ' ' | cut -d' ' -f4)
  {
    date -u +'%Y-%m-%dT%H:%M:%SZ'
    echo "$label: $available KiB available"
    df -h "$WT"
  } | tee -a "$LOGS/final-df-checks.log"
  test "$available" -ge $((15 * 1024 * 1024))
  test "$available" -ge $((10 * 1024 * 1024))
}

cd "$WT"
df_gate 'exact-head audit start'
test "$(git rev-parse HEAD)" = "$HEAD"
test "$(git rev-parse HEAD^)" = "$BASE"
test "$(git branch --show-current)" = mc/accessible-induced
test -z "$(git status --porcelain=v1)"
git diff --name-only "$BASE..$HEAD" | sort > "$S/actual-files.txt"
cmp "$S/expected-files.txt" "$S/actual-files.txt"
git diff --check "$BASE..$HEAD"
cmp <(git show "$HEAD:$FILE") "$WT/$FILE"
test "$(wc -l < "$WT/$FILE")" -lt 1250
python3 - "$WT/$FILE" <<'PY'
from pathlib import Path
import sys
p = Path(sys.argv[1])
lines = p.read_text().splitlines()
assert len(lines) < 3000
assert all(len(line) <= 100 for line in lines)
print(f"strict character count: {len(lines)} lines, maximum {max(map(len, lines))}")
PY
! rg -n '^[[:space:]]*(meta|unsafe|axiom|macro|syntax|elab)\b|\b(sorry|native_decide|set_option)\b|^[[:space:]]*example\b|^instance\s*:' "$WT/$FILE"
printf 'PASS exact head, one-file scope, source guards and strict character count\n'

python3 "$LONG_LINES" "$WT/$FILE" "$S/GeneralConsumer.lean" \
  "$S/TypeZeroConsumer.lean" > "$LOGS/final-long-lines.log" 2>&1
python3 "$S/declaration_spans.py" "$WT/$FILE" "$S/GeneralConsumer.lean" \
  "$S/TypeZeroConsumer.lean" > "$LOGS/final-declaration-spans.log" 2>&1
printf 'PASS actual long_lines.py and declaration spans\n'

df_gate 'warning-fatal named build'
python3 "$WRAP" --repo "$WT" lake build --wfail "$MODULE" \
  TauCeti.AlgebraicTopology.ModelCategory.AccessibleConsumer \
  > "$LOGS/final-build.log" 2>&1
printf 'PASS warning-fatal named build and concrete consumer dependency\n'

df_gate 'warning-fatal source replay'
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true "$WT/$FILE" \
  > "$LOGS/final-source-replay.log" 2>&1
printf 'PASS warning-fatal source replay\n'

df_gate 'general ordinary-import consumer'
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true \
  "$S/GeneralConsumer.lean" > "$LOGS/final-general-consumer.log" 2>&1
printf 'PASS general consumer\n'

df_gate 'Type 0 ordinary-import consumer'
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true \
  "$S/TypeZeroConsumer.lean" > "$LOGS/final-type-zero-consumer.log" 2>&1
printf 'PASS Type 0 consumer\n'

df_gate 'standard-only signature axiom reports'
python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true \
  "$S/SignatureAxioms.lean" > "$LOGS/final-signature-axioms.log" 2>&1
python3 "$S/check_axioms.py" "$LOGS/final-signature-axioms.log" \
  "$LOGS/final-general-consumer.log" "$LOGS/final-type-zero-consumer.log" \
  > "$LOGS/final-axiom-summary.log" 2>&1
python3 - "$LOGS/final-signature-axioms.log" <<'PY'
from pathlib import Path
import re
import sys
text = Path(sys.argv[1]).read_text()
assert len(re.findall(r"'[^']+' depends on axioms:", text)) == 6
print("six principal axiom reports")
PY
printf 'PASS standard-only axiom reports\n'

df_gate 'native LocalAxioms'
"$CHECKER" "$S/modules.txt" TauCeti "$WT/.lake/build/lib/lean" \
  > "$LOGS/final-native-axioms.log" 2>&1
rg -q 'checked 1 changed module\(s\)' "$LOGS/final-native-axioms.log"
rg -q '0 violation\(s\)' "$LOGS/final-native-axioms.log"
printf 'PASS native LocalAxioms\n'

df_gate 'focused module-system checker'
python3 "$WRAP" --repo "$WT" lake env lean --run "$S/ModuleSystemFocused.lean" \
  > "$LOGS/final-module-system.log" 2>&1
rg -q 'all 1 TauCeti module\(s\)' "$LOGS/final-module-system.log"
printf 'PASS focused module-system check\n'

df_gate 'exact-base scoped lint'
python3 "$WRAP" --repo "$WT" lake lint -- --base "$BASE" \
  > "$LOGS/final-scoped-lint.log" 2>&1
rg -q "scope: scoped: against $BASE" "$LOGS/final-scoped-lint.log"
rg -q 'local-lint: checked 1 changed module\(s\)' "$LOGS/final-scoped-lint.log"
printf 'PASS exact-base scoped lint\n'

test "$(git rev-parse HEAD)" = "$HEAD"
test -z "$(git status --porcelain=v1)"
cmp <(git show "$HEAD:$FILE") "$WT/$FILE"
{
  date -u +'%Y-%m-%dT%H:%M:%SZ'
  git status --short --branch
  git rev-parse HEAD
  git diff --numstat "$BASE..$HEAD"
  sha256sum "$WT/$FILE" "$S/GeneralConsumer.lean" "$S/TypeZeroConsumer.lean"
  df -h "$WT"
} > "$LOGS/final-state.log"
printf 'ACCESSIBLE INDUCED EXACT-HEAD AUDIT PASS\n'
