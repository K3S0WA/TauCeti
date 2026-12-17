#!/usr/bin/env bash
set -euo pipefail

# Run from the Tau Ceti project root. Outputs stay in member m1's candidate directory.
python3 .skill/tauceti-contribute/scripts/tauceti.py lake env bash -c '
  set -euo pipefail
  export LEAN_PATH="$PWD/.ultramath/smxs1a9no/m1:$LEAN_PATH"
  lean --version
  lean -o .ultramath/smxs1a9no/m1/TauCeti/CategoryTheory/Presentable/Equifier.olean \
    TauCeti/CategoryTheory/Presentable/Equifier.lean
  lean -o .ultramath/smxs1a9no/m1/TauCeti/CategoryTheory/Endofunctor/Pointed.olean \
    .ultramath/smxs1a9no/m1/TauCeti/CategoryTheory/Endofunctor/Pointed.lean
  lean -o .ultramath/smxs1a9no/m1/TauCeti/CategoryTheory/Presentable/AlgebraEquifiers.olean \
    .ultramath/smxs1a9no/m1/TauCeti/CategoryTheory/Presentable/AlgebraEquifiers.lean
  lean .ultramath/smxs1a9no/m1/checks/Downstream.lean
  lean .ultramath/smxs1a9no/m1/checks/Signatures.lean
'

awk 'length($0) > 100 { print FILENAME ":" FNR ":" length($0); bad = 1 } END { exit bad }' \
  .ultramath/smxs1a9no/m1/TauCeti/CategoryTheory/Endofunctor/Pointed.lean \
  .ultramath/smxs1a9no/m1/TauCeti/CategoryTheory/Presentable/AlgebraEquifiers.lean
