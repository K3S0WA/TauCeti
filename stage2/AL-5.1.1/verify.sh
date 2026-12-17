#!/usr/bin/env bash
set -euo pipefail
set -x

ROOT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo
M2="$ROOT/.ultramath/smxs1a9no/m2"
LEARNER=(python3 .skill/tauceti-contribute/scripts/tauceti.py lake env)
SOURCE="$M2/TauCeti/CategoryTheory/Inserter/Algebra.lean"
OLEAN="$M2/build/lib/lean/TauCeti/CategoryTheory/Inserter/Algebra.olean"

cd "$ROOT"
mkdir -p "$M2/logs"
git rev-parse HEAD | tee "$M2/logs/check-checkout.txt"
python3 -c "import json; print(next(p['rev'] for p in json.load(open('lake-manifest.json'))['packages'] if p['name'] == 'mathlib'))" \
  | tee "$M2/logs/check-mathlib-pin.txt"
mkdir -p "$(dirname "$OLEAN")" "$M2/logs"
BASE=$("${LEARNER[@]}" printenv LEAN_PATH)
printf '%s\n' "$BASE" > "$M2/logs/lean-path.txt"
"${LEARNER[@]}" lean --version 2>&1 | tee "$M2/logs/toolchain-version-only.txt"
"${LEARNER[@]}" lean "$SOURCE" 2>&1 | tee "$M2/logs/compile-final.log"
rm -f "$OLEAN"
"${LEARNER[@]}" lean -o "$OLEAN" "$SOURCE" 2>&1 | tee "$M2/logs/compile-module.log"
test -f "$OLEAN"
"${LEARNER[@]}" env LEAN_PATH="$M2/build/lib/lean:$BASE" lean "$M2/Downstream.lean" \
  2>&1 | tee "$M2/logs/downstream-final.log"
"${LEARNER[@]}" env LEAN_PATH="$M2/build/lib/lean:$BASE" lean "$M2/Signatures.lean" \
  2>&1 | tee "$M2/logs/signatures.log"

cd "$M2"
sha256sum TauCeti/CategoryTheory/Inserter/Algebra.lean Downstream.lean Signatures.lean \
  | tee logs/final-sha256.txt
wc -l TauCeti/CategoryTheory/Inserter/Algebra.lean Downstream.lean Signatures.lean \
  | tee logs/final-line-counts.txt
if awk 'length($0) > 100 { print FNR ":" length($0); bad = 1 } END { exit bad }' \
    TauCeti/CategoryTheory/Inserter/Algebra.lean; then
  echo 'Line-length check: PASS (all candidate lines <= 100 columns)'
else
  exit 1
fi
if rg -n '\b(sorry|admit|axiom|native_decide|unsafe|set_option|erw|eqToHom|HEq)\b|import all|#eval|run_(cmd|elab|tac|meta)' \
    TauCeti/CategoryTheory/Inserter/Algebra.lean Downstream.lean Signatures.lean; then
  exit 1
else
  echo 'Forbidden-construct scan: PASS'
fi
printf '%s\n' 'ALL CHECKS PASSED'
