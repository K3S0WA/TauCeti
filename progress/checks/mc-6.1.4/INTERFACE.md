# MC §6.1.4 direct-importer repair interface

## Boundary and invariant

Work is confined to branch `mc/diagram-proper` in the named `verify-diagram-proper` worktree,
with reports in this directory. The fixed base is
`20203270b5bd81abf6627a5193914a2763ce8ed4`; the starting candidate is
`b9fcd214ce514ef87ef89004585e18c9583e8369`.

No public declaration is intended. The eight accepted MC §6.1.4 target signatures, including the
projective-to-injective direction of the identity adjunction and all four properness statements,
are frozen. `AccessibleDiagram.lean` and `Projective/Diagram.lean` must remain unchanged by this
continuation. All edits are mechanical current-API repairs in existing proofs or local instances;
no statement is to change unless compilation demonstrates that its old text is unelaborable while
its elaborated meaning can be preserved by namespace resolution.

The twenty-module list in
`.scratch/coordinator-review-mc-6.1.4-b9fcd214/modules-build.txt` and every source in it were
read. The coordinator's complete failed build was read. Seventeen modules need no edit on the
present evidence. The three modules below are the complete set of failures in that build; any
further sibling exposed by the closure build will be added here before it is repaired.

## `QuillenFibrant.lean`

- Add `open CategoryTheory.Functor`, matching the current home of the Quillen functor classes.
- Resolve the statement's `IsRightQuillen G` and the proof's `IsRightQuillen` uses to
  `CategoryTheory.Functor.IsRightQuillen`, whose fields are `fibrations_le` and
  `trivialFibrations_le`.
- Replace the obsolete constructor-style call `IsRightQuillen.of G ...` by the current structure
  constructor/structure literal for `CategoryTheory.Functor.IsRightQuillen`, supplying the same two
  preservation proofs in their existing order. The theorem statement and its mathematical content
  stay fixed.

## `DerivedColimits.lean`

- Add `open CategoryTheory.Functor` for `IsLeftQuillen`, `IsRightQuillen`, and the current
  cofibrant-object preservation API.
- In local instance `isLeftQuillenColim`, replace the removed adjunction field projection
  `(colimConstAdj ...).isLeftQuillen` with the current
  `Adjunction.IsQuillen.isLeftQuillen (colimConstAdj ...)`. This uses the existing
  `(colimConstAdj ...).IsQuillen` instance and does not add a hypothesis.
- Keep `(colimConstAdj ...).isRightQuillen` only after checking it resolves to the current
  `CategoryTheory.Adjunction.isRightQuillen` theorem; it is not the removed left projection.
- Resolve `IsLeftQuillen.map_weakEquivalence_of_isCofibrant` through the current Brown API.
  History shows that `IsLeftQuillen.isCofibrant_obj` and
  `IsLeftQuillen.isCofibrant_whiskeringRight_obj` were deleted wrappers, not current declarations.
  Inline their existing proof pattern at the two call sites: install the initial-object preservation
  instance, rewrite cofibrancy with `isCofibrant_iff` / `isCofibrant_iff_of_isInitial`, and use the
  current `IsLeftQuillen.map_cofibration` instance. For whiskering, install
  `preservesColimitsOfShape_pempty_of_preservesInitial`; the current
  `whiskeringRightPreservesColimits` then supplies preservation for postcomposition. Do not recreate
  wrapper declarations.
- The many `derivedColimit` argument mismatches and unsolved goals in the failed log are downstream
  of the failed local instances. Repair their causes first rather than altering the eight derived
  colimit declarations' signatures or directions.

## `Projective/WellOrder/Model.lean`

- Add `open CategoryTheory.Functor` for the current left/right Quillen classes and Brown API.
- In `colimConstAdj_wellOrder_isQuillen`, replace `IsRightQuillen.of` by the current
  `CategoryTheory.Functor.IsRightQuillen` structure constructor/literal, preserving the existing
  levelwise fibration and trivial-fibration proofs.
- In `weakEquivalence_colimMap_of_isCofibrant`, replace the removed
  `(colimConstAdj ...).isLeftQuillen` projection by
  `Adjunction.IsQuillen.isLeftQuillen (colimConstAdj ...)`.
- Preserve `colimConstAdj_wellOrder_isQuillen` and
  `weakEquivalence_colimMap_of_isCofibrant` exactly as mathematical statements.

## Reuse, duality, and public API

The implementation reuses the existing classes and fields in `Quillen.lean`, Brown's existing
`map_weakEquivalence_of_isCofibrant`, Mathlib's `isCofibrant_iff_of_isInitial`, and the current
initial-object and `whiskeringRightPreservesColimits` API. No helper theorem, compatibility alias, namespace shim, new import, or new public/private
declaration is planned. Left/right repairs are both included: the right-Quillen constructors in
`QuillenFibrant` and `Projective/WellOrder/Model`, and the left-Quillen adjunction projections in
`DerivedColimits` and `Projective/WellOrder/Model`.

Full Tau Ceti and pinned Mathlib searches for every stale identifier, its replacement, and all
sibling uses in the direct-importer closure are recorded in `reuse-initial.log`. The complete
closure will then be built together with `--wfail`; warning-fatal source replays, external
consumers, all fifteen public axiom reports, native LocalAxioms, focused module-system checks,
exact-base scoped lint, line/span checks, and actual-head reviews are required before delivery.

## Importer expansion after the first combined build

The first run of the original twenty targets exposed `DerivedColimitsConsumer`; the coordinator's
own driver log shows that its syntax-inventory assertion had failed before that build. Recomputing
imports from the actual source gives the following required additions. The same removed
`IsRightQuillen.of` constructor and missing `CategoryTheory.Functor` namespace occur in four files:

- `DerivedColimitsConsumer.lean`: add the namespace open and replace `IsRightQuillen.of` in
  `PUnitDiagram.constIsRightQuillen` by the current `fibrations_le` / `trivialFibrations_le`
  structure fields. Its existing transported-model statement and all consumer statements are fixed.
- `HomotopyCocartesianPushout.lean`: add the namespace open and make the same structure-field repair
  in private `colimConstAdjSpanIsQuillen`.
- `HomotopyCocartesianPasting.lean`: add the namespace open and make the same repair in private
  `spanColimConstAdjIsQuillen`.
- `HomotopySquareConsumer.lean`: add the namespace open and make the same repair in
  `id_isHomotopyCocartesian`.

No declaration is added or removed and no theorem statement changes in these files. The expanded
focused build contains the original twenty modules plus exactly these direct-importer additions:
`DerivedColimitsConsumer`, `HomotopyCocartesianPushout`, `HomotopyCocartesianPushoutConsumer`,
`HomotopyCocartesianPasting`, `HomotopyCocartesianPastingConsumer`, `LeftProperPushout`,
`HomotopySquareConsumer`, `CategoryTheory.Localization.HomotopyColimitsOpposite`,
`QuillenFibrantConsumer`, and `Projective.WellOrder.Cofibrant` (thirty modules total). The last six
of those ten and `HomotopyCocartesianPushoutConsumer` need no source edit on the current evidence.
`CofibrantSpanGluing`, `QuillenBifunctor`, and other stale files outside the changed-module/direct-
importer closure are deliberately not pulled into this bounded continuation.


## Two consumer repairs exposed by the thirty-module build

`QuillenFibrantConsumer.lean` replaces the deleted `Adjunction.isQuillen_id` constant with the
immediately preceding `identity_quillen_of_restricted`, whose type is exactly the required identity
Quillen adjunction. `HomotopyCocartesianPastingConsumer.lean` keeps `id_rectangle_roundTrip` unchanged
but replaces its incomplete simplification with an exact `simp only` followed by nested `Arrow.ext`,
`Arrow.mk_inj`, and `Arrow.hom_ext` steps. These discharge the non-definitional identity-composite
equalities between arrow endpoints and their `eqToHom` components; a plain `rfl` was checked and is
not sufficient. Neither consumer has a direct importer, so the focused build remains thirty modules.


## Private span-repair helper required by the declaration-length check

Inlining the deleted whiskering wrapper made `isHomotopyColimitCocone_mapCocone` 62 lines; its
starting span was 49. Before this further edit, the canonical local repair is settled as follows:
`private lemma isCofibrant_whiskeringRight` stays in the `LeftQuillenPreservation` section of
`DerivedColimits.lean`, immediately before its only consumer. It is generalized over the existing
index category and source/target diagram model structures, takes `Φ`, initial-object preservation,
left-Quillen postcomposition, and the cofibrant diagram, and omits both `HasColimitsOfShape J`
hypotheses. It adds no base-category left-Quillen assumption and omits `[ModelCategory E]` as
well, because only the two diagram model structures are used.

This is a private implementation step for the existing proof, not new public API; no characteristic
public lemmas or global instance are appropriate. No dual is added: this bounded repair concerns the
existing left-derived colimit proof and has no corresponding right-derived target. The main theorem
again calls the helper in one line and has its original 49-line span. The helper itself is below 50
lines and is included in Q1–Q5 and native/scoped checks.


## Final inline alternative after the private-helper review lead

The actual-head review identified the private helper as potentially general API. It is therefore
not retained. The current initial-object instances are installed inline with an explicit index
category; the two standard-resolution proposition bindings are replaced by `inferInstance`, and the
weak-equivalence proof is installed directly as a local instance without a second binding. The
public `hCof'` hypothesis and its target-levelwise local instance are retained unchanged, as the
signature and docstring require. The terminal colimit comparison uses a short rewrite/`ext`/`simp`
line. No declaration is added, the main theorem has span 49, and no public or private API needs a
new home, dual, or characteristic lemmas.
