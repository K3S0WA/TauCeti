#!/usr/bin/env bash
set -euo pipefail
PACK=$(cd -- "$(dirname -- "$0")" && pwd)
ROOT=$(cd -- "$PACK/../../.." && pwd)
# Also correct if invoking through repository-root progress/accepted/wfs-5.1.3.verify-replay.sh
if [[ ! -f "$ROOT/lakefile.toml" ]]; then ROOT=$(cd -- "$PACK/../.." && pwd); fi
WRAPPER="$ROOT/.skill/tauceti-contribute/scripts/tauceti.py"
REVIEW="$ROOT/.scratch/replay-wfs-5.1.3-backup"
OUT="$REVIEW/outputs/lib/lean"
DATA="$REVIEW/src"
LOG="$REVIEW/logs"
test -f "$ROOT/lakefile.toml"
test ! -e "$REVIEW" || { echo "Refusing to overwrite existing replay directory: $REVIEW" >&2; exit 1; }
mkdir -p "$OUT" "$DATA" "$LOG"
cp -r "$PACK/TauCeti" "$PACK/audit" "$DATA/"
cp -rs "$ROOT/.lake/build/lib/lean/"* "$OUT/"
BASE=$(python3 "$WRAPPER" --repo "$ROOT" lake env printenv LEAN_PATH)
build_one() {
  local name="$1" src="$2"
  local out="$OUT/${name//./\/}.olean"
  mkdir -p "$(dirname "$out")"
  test ! -L "$out"
  python3 "$WRAPPER" --repo "$ROOT" lake env env LEAN_PATH="$OUT:$BASE" \
    lean -DwarningAsError=true -o "$out" "$src" > "$LOG/$name.log" 2>&1
  echo "PASS $name"
}
build_one TauCeti.CategoryTheory.MorphismProperty.Cloven \
  "$ROOT/TauCeti/CategoryTheory/MorphismProperty/Cloven.lean"
M="$PACK/TauCeti/CategoryTheory/MorphismProperty"
for name in \
  AlgebraicCoalgebraDouble AlgebraicCoalgebraDoubleComposition \
  AlgebraicCoalgebraDoubleReconstruction AlgebraicCoalgebraDoubleCells \
  AlgebraicCoalgebraDoublePasting AlgebraicCoalgebraDoubleAssembly \
  AlgebraicCoalgebraDoubleCategory; do
  build_one "TauCeti.CategoryTheory.MorphismProperty.$name" "$M/$name.lean"
done
build_one TauCeti.CategoryTheory.DoubleCategory.UnderlyingSquares \
  "$PACK/TauCeti/CategoryTheory/DoubleCategory/UnderlyingSquares.lean"
build_one TauCeti.CategoryTheory.MorphismProperty.AlgebraicCoalgebraDoubleForgetful \
  "$M/AlgebraicCoalgebraDoubleForgetful.lean"
for name in AlgebraicAlgebraDouble AlgebraicAlgebraComposition AlgebraicAlgebraLaws \
  AlgebraicAlgebraDoubleCells AlgebraicAlgebraDoubleCategory AlgebraicAlgebraDoubleForgetful \
  AlgebraicDoubleGlobalChecks; do
  build_one "TauCeti.CategoryTheory.MorphismProperty.$name" "$M/$name.lean"
done
build_one SourceFidelityProjections "$PACK/audit/SourceFidelityProjections.lean"
build_one GlobalWitnessAxioms "$PACK/audit/GlobalWitnessAxioms.lean"
python3 - "$REVIEW" <<'PY'
from pathlib import Path
import re,sys
r=Path(sys.argv[1]); allowed={'propext','Classical.choice','Quot.sound'}
for name,n in [('SourceFidelityProjections',8),('GlobalWitnessAxioms',17)]:
    t=(r/'logs'/f'{name}.log').read_text()
    reports=re.findall(r"depends on axioms: \[(.*?)\]",t,re.S)
    assert len(reports)==n,(name,len(reports),n)
    for body in reports:
        assert {x.strip() for x in body.split(',')}==allowed,(name,body)
    print(f'PASS {n} axiom reports in {name}')
PY
(cd "$PACK" && sha256sum -c manifest.sha256)
echo 'ALL 19 FOCUSED REPLAY CHECKS PASS — local evidence only, not a PR receipt.'
