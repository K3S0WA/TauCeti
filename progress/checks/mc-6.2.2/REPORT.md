# MC §6.2.2 final report

## Result and target diff

Final clean committed HEAD: **`42bc9abaeb9a58d7a92ad2c1a71b0890caed0832`** on
`mc/diagram-derived-colimits`.

Against accepted §6.2.1 base `1d7cd117db2f7731a20c5413e55cf60f9ee78f0a`, the diff is exactly
**+661 / −14 in six TauCeti files**:

- `CategoryTheory/Localization/HomotopyDerivedLimits.lean` (new): derived-limit comparison and the
  Hom-equivalence / isomorphism criterion.
- `AlgebraicTopology/ModelCategory/DerivedLimits.lean` (new): right derived limit, its unit,
  `Ho(const) ⊣ Rlim`, counit compatibility, standard fibrant comparison isomorphism, and
  specified/standard/some/every fibrant-resolution criteria.
- `AlgebraicTopology/ModelCategory/DerivedColimits.lean`: standard cofibrant comparison
  isomorphism and explicit forward formula.
- `AlgebraicTopology/ModelCategory/DerivedAdjunction.lean`: shared levelwise diagram-localization
  transport for both directions.
- `AlgebraicTopology/ModelCategory/AccessibleDiagram.lean`: both Quillen adjunctions, ordinary
  colimit/limit exhibited-(co)cone theorems, and exact levelwise replacement classes, all using
  the canonical accessible structures in public signatures.
- `CategoryTheory/Localization/HomotopyColimits.lean`: characteristic equations and Hom-bijection
  introduction/elimination helpers required by the dual criterion.

There are 39 changed/new declarations, maximum declaration span 35. The replacement constructions
are the existing `CofibrantObject.HoCat.resolutionObj` and `FibrantObject.HoCat.resolutionObj`;
there are no thin replacement wrappers and no added replacement-naturality hypotheses.

## Counterexample and external consumers

`DerivedDiagramConsumer.lean` passes with `-DwarningAsError=true`.

The compiled theorem `ordinary_empty_cocone_not_homotopyColimit` uses the discrete accessible model
structure on `Type 0`: all maps are cofibrations/fibrations and weak equivalences are precisely
isomorphisms. Both weak factorization systems and accessibility are constructed explicitly. On the
empty index, the empty diagram is projectively cofibrant and all generic localization/Quillen/
resolution hypotheses are installed. The ordinary cocone has point `ULift PUnit`. The generic
identity-resolution criterion would make its induced map an isomorphism, yielding
`PEmpty ≅ ULift PUnit`; evaluating the inverse at `ULift.up PUnit.unit` gives `PEmpty`, a
contradiction. Thus all other Check hypotheses hold while the ordinary cocone is not a homotopy
colimit.

The same consumer exercises every new public result on `Type w`, with a finite one-object index,
the empty index where meaningful, both derived adjunctions and compatibilities, both comparison
isomorphisms and hom formulas, both exhibited-cone results, levelwise replacement statements,
and all resolution criteria. No consumer/check file was added to the library.

## Focused build and direct importers

The final import graph was recomputed after the last import edit. Direct importers are:

- `HomotopyColimits`: `HomotopySquare`, `HomotopyColimitInvarianceConsumer`,
  `HomotopyColimitsConsumer`, `HomotopyColimitsOpposite`, `HomotopyDerivedColimits`,
  `HomotopyDerivedLimits`.
- `HomotopyDerivedLimits`: `DerivedLimits`.
- `DerivedAdjunction`: `DerivedAdjunctionConsumer`, `DerivedColimits`, `DerivedLimits`,
  `QuillenEquivalence`.
- `DerivedColimits`: `AccessibleDiagram`, `DerivedColimitsConsumer`,
  `HomotopyCocartesianPushout`.
- `DerivedLimits`: `AccessibleDiagram`.
- `AccessibleDiagram`: no direct importer.

The following focused build covered all changed modules and all actual direct importers with
`--wfail`; it completed successfully (`build-focused.log`):

```bash
python3 "$WRAP" --repo "$W" lake build --wfail \
  TauCeti.CategoryTheory.Localization.HomotopyColimits \
  TauCeti.CategoryTheory.Localization.HomotopyDerivedLimits \
  TauCeti.AlgebraicTopology.ModelCategory.DerivedAdjunction \
  TauCeti.AlgebraicTopology.ModelCategory.DerivedColimits \
  TauCeti.AlgebraicTopology.ModelCategory.DerivedLimits \
  TauCeti.AlgebraicTopology.ModelCategory.AccessibleDiagram \
  TauCeti.AlgebraicTopology.ModelCategory.DerivedAdjunctionConsumer \
  TauCeti.AlgebraicTopology.ModelCategory.DerivedColimitsConsumer \
  TauCeti.AlgebraicTopology.ModelCategory.HomotopyCocartesianPushout \
  TauCeti.AlgebraicTopology.ModelCategory.HomotopySquare \
  TauCeti.AlgebraicTopology.ModelCategory.QuillenEquivalence \
  TauCeti.CategoryTheory.Localization.HomotopyColimitInvarianceConsumer \
  TauCeti.CategoryTheory.Localization.HomotopyColimitsConsumer \
  TauCeti.CategoryTheory.Localization.HomotopyColimitsOpposite \
  TauCeti.CategoryTheory.Localization.HomotopyDerivedColimits
```

Every changed source also passed `lake env lean -DwarningAsError=true` (`replay-main.log` and the
subsequent repair replays). `consumer-final.log` and `public-api-final.log` pass on the final HEAD.

## Exact-base lint, axioms, and module system

Exact-base scoped lint (`lint-final.log`):

```bash
python3 "$WRAP" --repo "$W" lake lint -- --base "$BASE"
```

Result: six modules, **204 declarations**, 34 documentation checks, 13 environment linters, no
findings; zero new/ratchetable dot-notation issues. The scoped diff is +661/−14. The earlier actual
lint round (`lint-round1.log`) found two missing docstrings; `lint-round3.log` and the final log
verify the repairs.

Native changed-module LocalAxioms (`native-axioms-final.log`):

```bash
python3 "$WRAP" --repo "$W" lake env python3 "$TOOLS/local_axioms.py" \
  --modules "$S/modules.txt" --artifacts "$W/.lake/build/lib/lean"
```

Result: six modules, **206 compiled declarations, zero violations**.

Focused artifact-level module-system check (`module-system-final.log`):

```bash
python3 "$WRAP" --repo "$W" lake env lean --run "$S/ModuleSystemFocused.lean"
```

Result: all six modules opt into the module system.

`PublicAPI.lean` reports axioms for 33 new public declarations. `axiom-allowlist-final.log` verifies
that every report uses only `propext`, `Classical.choice`, and `Quot.sound`, with no extra axiom.

## Lines, spans, and final status

- `long_lines.py` passes for all six sources and both external Lean artifacts
  (`long-lines-final.log`).
- Independent character counting reports zero lines over 100 and maxima 100 (library), 99
  (consumer), and 91 (`PublicAPI.lean`) in `character-lines-final.log`.
- All 39 changed/new declaration spans are at most 50; the maximum is 35
  (`declaration-spans.log`).
- `git diff --check "$BASE"..HEAD` passes (`diff-check-final.log`).
- `status-final.log` reports only the branch name: the exact HEAD is clean and TauCeti-only.

## Review history and deliverables

- `review-initial.log`: base wiring only.
- `review-round1.log`: candidate `2bd77c246a6fae354e3eb1b463ca9995d07c47f6`.
- `review-round2.log`: candidate `07248359e28a0bf337cdcd07d206f063e97680fb`.
- `review-round3.log`: candidate `52a698495fd81093f863fa15447686d5225828ed`.
- `review-round4.log`: final candidate above; nonempty six-file inventory confirmed.

`QUALITY.md` contains fresh declaration-specific Q1–Q5 for all 39 declarations.
`SELF-REVIEW.md` records every official criterion and every review round.
`REVIEW-DISPOSITIONS.md` records all script leads and their dispositions. `INTERFACE.md` and
`reuse-initial.log` were written before the first Lean edit; `reuse-round2.log` and
`reuse-open-prs.log` contain the final declaration/proof-step and open-PR searches.

No full-library build or verifier, §6.2.3 work, push, PR, issue/comment, publication, inserter
merge, or TauCetiRoadmap#285 activity was performed. All verification was focused as required.
