#!/usr/bin/env bash
set -euo pipefail
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
ROOT=$(cd "$HERE/../../.." && pwd)
WRAPPER="$ROOT/.skill/tauceti-contribute/scripts/tauceti.py"
BASE=$(python3 "$WRAPPER" --repo "$ROOT" lake env printenv LEAN_PATH)
python3 "$WRAPPER" --repo "$ROOT" lake env lean --version
build_one() {
  local candidate=$1 source=$2 module=$3
  local out="$HERE/.scratch/out-$candidate"
  local log="$HERE/evidence/$candidate-${module##*.}.log"
  mkdir -p "$out/$(dirname "${module//./\/}")"
  python3 "$WRAPPER" --repo "$ROOT" lake env env LEAN_PATH="$out:$BASE" \
    lean -DwarningAsError=true -o "$out/${module//./\/}.olean" \
    "$HERE/.scratch/candidate-$candidate/$source" > "$log" 2>&1
  test -s "$out/${module//./\/}.olean"
  if grep -qx module "$HERE/.scratch/candidate-$candidate/$source"; then
    test -s "$out/${module//./\/}.olean.server"
  fi
  echo "PASS $candidate $module"
}
build_one carrier TauCeti/CategoryTheory/Monad/AlgebraCarrierIso.lean \
  TauCeti.CategoryTheory.Monad.AlgebraCarrierIso
build_one carrier TauCeti/CategoryTheory/Monad/AlgebraCarrierIsoChecks.lean \
  TauCeti.CategoryTheory.Monad.AlgebraCarrierIsoChecks
build_one raw TauCeti/CategoryTheory/MorphismProperty/Factorization.lean \
  TauCeti.CategoryTheory.MorphismProperty.Factorization
build_one raw TauCeti/CategoryTheory/Endofunctor/Pointed.lean \
  TauCeti.CategoryTheory.Endofunctor.Pointed
build_one raw TauCeti/CategoryTheory/MorphismProperty/Realization.lean \
  TauCeti.CategoryTheory.MorphismProperty.Realization
build_one raw TauCeti/CategoryTheory/MorphismProperty/Algebraic.lean \
  TauCeti.CategoryTheory.MorphismProperty.Algebraic
build_one raw TauCeti/CategoryTheory/MorphismProperty/AlgebraicUnderlying.lean \
  TauCeti.CategoryTheory.MorphismProperty.AlgebraicUnderlying
build_one raw TauCeti/CategoryTheory/MorphismProperty/AlgebraicCoalgebraProp4.lean \
  TauCeti.CategoryTheory.MorphismProperty.AlgebraicCoalgebraProp4
build_one raw TauCeti/CategoryTheory/MorphismProperty/AlgebraicCoalgebraProp4Distributivity.lean \
  TauCeti.CategoryTheory.MorphismProperty.AlgebraicCoalgebraProp4Distributivity
build_one raw TauCeti/CategoryTheory/MorphismProperty/AlgebraicCoalgebraProp4DistributivityChecks.lean \
  TauCeti.CategoryTheory.MorphismProperty.AlgebraicCoalgebraProp4DistributivityChecks
python3 - "$HERE" <<'PY'
from pathlib import Path
import re,sys
here=Path(sys.argv[1])
allowed={'propext','Classical.choice','Quot.sound'}
for candidate,count in [('carrier',7),('raw',8)]:
 text=(here/'evidence'/f'{candidate}-{({ "carrier": "AlgebraCarrierIsoChecks", "raw": "AlgebraicCoalgebraProp4DistributivityChecks" }[candidate])}.log').read_text()
 reports=re.findall(r'depends on axioms: \[(.*?)\]',text,re.S)
 assert len(reports)==count,(candidate,len(reports),text)
 for report in reports:
  assert {x.strip() for x in report.split(',')}==allowed,(candidate,report)
 assert 'does not depend on any axioms' not in text
 print(f'PASS {candidate}: {count} ordinary-consumer axiom reports, exactly {sorted(allowed)}')
for log in (here/'evidence').glob('*.log'):
 text=log.read_text()
 if log.name not in ['carrier-AlgebraCarrierIsoChecks.log','raw-AlgebraicCoalgebraProp4DistributivityChecks.log']:
  assert not text.strip(),(log,text)
 assert not re.search(r'\berror:|\bwarning:',text),(log,text)
PY
