# MC §6.2.3 final report

## Result and target diff

Final clean committed HEAD: **`cfdf2e72630b81767138552d4b9a661333267a6d`** on
`mc/diagram-derived-kan`.

Against accepted §6.2.2 base `42bc9abaeb9a58d7a92ad2c1a71b0890caed0832`, the diff is exactly
**+1674 / −2 in three TauCeti files**:

- `CategoryTheory/Localization/HomotopyKanExtensions.lean` (new): diagram restriction as a
  localizer morphism, both homotopy-Kan predicates and characteristic APIs, source/candidate
  invariance, comparison isomorphisms and uniqueness, localization transport, and both generic
  derived-adjunction comparison criteria.
- `AlgebraicTopology/ModelCategory/DerivedKan.lean` (new): both derived adjunctions and
  compatibilities, generic Quillen replacement criteria, standard/some/every consequences,
  resolution isomorphisms and formulas, and cofibrant-unit/fibrant-counit exhibited extensions.
- `AlgebraicTopology/ModelCategory/AccessibleDiagram.lean`: projective/injective specializations
  for arbitrary small `D`, `D'` and index functor `f`, using the canonical accessible structures.

There are **112 changed/new declarations**: 106 nonprivate declarations (including nine local
instances) and six private helpers. Maximum changed-declaration span is **34**. Both predicates use
`Nonempty` universal-arrow witnesses and hence live in `Prop`. No replacement-naturality premise or
new replacement wrapper was added.

The implemented comparison formulas are:

- left: `α.app F ≫ LB.map ((adj.homEquiv F G).symm η)`;
- right: `LA.map (adj.homEquiv G F η) ≫ β.app F`.

The derived-functor properties are on `WA` for left and `WB` for right. The accessible right
criterion concludes weak equivalence of `adj.homEquiv G F η ≫ f.ran.map τ`; the left criterion uses
`f.lan.map τ ≫ (adj.homEquiv F G).symm η`.

## Ordinary external consumers

`KanConsumer.lean` passes with `-DwarningAsError=true` on the final HEAD (`consumer-final.log`). It
constructs the discrete accessible model structure on `Type 0`: all maps are cofibrations and
fibrations, and weak equivalences are precisely isomorphisms. It then instantiates:

- a finite nonidentity functor from `Discrete PUnit` to `Discrete (ULift Bool)`;
- an empty-source functor where the left and right properties/replacements are meaningful;
- both predicates and alternative pairs of diagram localizations;
- both total-derived comparison criteria and compatibility inputs;
- specified identity, every, some, and direct some/every replacement criteria;
- standard resolution isomorphisms and forward equations;
- characteristic Hom maps, introduction/elimination, comparison compatibility, and source/candidate
  invariance.

The final right-property proofs use the identity injectively fibrant replacement and the ordinary
counit transpose, not a derived-adjunction shortcut. No consumer/check file was added to TauCeti.
`PublicSignatures.lean` elaborates `#check @` for all 106 nonprivate declarations
(`public-signatures-final.log`).

## Focused build and direct importers

At least 15 GiB free was checked before builds (41 GiB was reported). The final direct-importer
computation (`direct-importers-final.log`) gives:

- `HomotopyKanExtensions` → `DerivedKan`;
- `DerivedKan` → `AccessibleDiagram`;
- no direct importer of `AccessibleDiagram`.

The following focused command covered all changed modules and every actual direct importer with
`--wfail`; it completed successfully (`build-focused-final.log`):

```bash
python3 "$WRAP" --repo "$W" lake build --wfail \
  TauCeti.CategoryTheory.Localization.HomotopyKanExtensions \
  TauCeti.AlgebraicTopology.ModelCategory.DerivedKan \
  TauCeti.AlgebraicTopology.ModelCategory.AccessibleDiagram
```

Every changed source was also replayed with `lake env lean -DwarningAsError=true`:
`replay-HomotopyKanExtensions-final.log`, `replay-DerivedKan-final.log`, and
`replay-AccessibleDiagram-final.log`. All are empty after their recorded command, indicating no
warnings/errors. The consumer and public-signature replays pass by the same option.

## Exact-base lint, axioms, and module system

Exact-base scoped lint (`lint-final.log`):

```bash
python3 "$WRAP" --repo "$W" lake lint -- --base "$BASE"
```

Result: three modules, **197 declarations**, 27 documentation checks, 13 environment linters, no
findings; zero new/ratchetable dot-notation issues. The scoped diff is +1674/−2.

Native changed-module LocalAxioms (`native-axioms-final.log`):

```bash
python3 "$WRAP" --repo "$W" lake env python3 "$TOOLS/local_axioms.py" \
  --modules "$S/modules.txt" --artifacts "$W/.lake/build/lib/lean"
```

Result: three modules, **199 compiled declarations, zero violations**.

Focused artifact-level module-system check (`module-system-final.log`):

```bash
python3 "$WRAP" --repo "$W" lake env lean --run "$S/ModuleSystemFocused.lean"
```

Result: all three modules opt into the module system.

`PublicAPI.lean` reports axioms for all **106 nonprivate changed declarations**
(`public-api-final.log`). `axiom-allowlist-final.log` verifies 106 reports and zero violations:
only `propext`, `Classical.choice`, and `Quot.sound` occur.

## Reuse and quality pass

- `reuse-initial.log` was written before Lean edits and includes full-text, private/dual,
  accepted-main, local-ref, and public/open-PR searches.
- `reuse-final.log` contains **112 declaration key-statement sections and 83 local proof-step
  searches**, against full pinned Mathlib, accepted-base TauCeti, and all other current TauCeti.
- `reuse-open-prs.log` records zero competing hits over 23 related local PR/topic refs and zero
  results from two fresh focused public PR searches.
- `QUALITY.md` contains fresh declaration-specific Q1–Q5 for every one of the 112 declarations.
  Q3 is `declined` where no checked counterexample was supplied, including instance premises.
- `reuse-coverage-final.log` verifies exact matching inventories: 112 reuse sections, 83 steps, 112
  quality rows, 106 public signature checks, and 106 public axiom commands.

## Lines, spans, and final status

- `long_lines.py` exits successfully for all three sources, `KanConsumer.lean`, and `PublicAPI.lean`
  (`long-lines-final.log`).
- Independent character counting reports zero lines over 100; maxima are 100 (generic library and
  accessible file), 97 (`DerivedKan`), 99 (consumer), and 93 (`PublicAPI`) in
  `character-lines-final.log`.
- All 112 changed/new declaration spans are at most 50; maximum 34
  (`declaration-spans-final.log`). The 55-line `injective_acyclicity` is unchanged base code and is
  not counted as changed.
- `git diff --check "$BASE"..HEAD` passes (`diff-check-final.log`).
- `status-final.log` reports only the branch name; the exact HEAD is clean and its target diff is
  TauCeti-only.

## Review history and deliverables

- `review-initial.log`: base wiring only.
- `review-round1.log`: candidate `dfc27d5956a51a9c6bf8982460679c8d0f2f0b67`; nine local-instance
  docstrings and two long local `have` blocks were repaired.
- `review-round2.log`: final candidate above; expected nonempty three-file inventory and no
  unresolved library defect after the complete criterion pass.

`SELF-REVIEW.md` records each official criterion, every actual round, and what changed/remains.
`REVIEW-DISPOSITIONS.md` records all script leads and the consumer elaboration repair.
`INTERFACE.md` and `reuse-initial.log` predate Lean edits; final candidate amendments are appended.

No full-library build or verifier, §6.2.4 work, push, PR, issue/comment, publication, inserter
merge, or TauCetiRoadmap#285 activity was performed. All verification was focused as required.
