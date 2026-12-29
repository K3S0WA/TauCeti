# Quality pass

Quality pass:
- Q1 Mathlib duplicates: checked — all 33 added/changed declarations, including private and
  documentation-touched declarations, were searched by name and key statement/proof expression in
  the full pinned Mathlib text. The continuation adds no declaration; its twelve proof repairs use
  the located current Quillen, initial-object, and arrow APIs. See `reuse-initial.log`,
  `reuse-final.log`, and the accepted baseline's `../mc-6.1.4/reuse-round1.log`.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — the same searches were run over all
  Tau Ceti source, including private declarations and duals. The final thirty-module stale-call scan
  is empty. Ceramic returned no competing repair; Linkup returned only unrelated tower derived-limit
  and derived-Hom PRs and general project pages. Exact terms and hits are in `reuse-final.log`.
- Q3 Hypotheses: declined — every declaration and instance argument was reviewed below. Type-forming
  and computed hypotheses are marked `checked`; retained substantive hypotheses without a checked
  counterexample are explicitly marked `declined`, rather than being justified merely by proof use.
- Q4 Section variables: checked — no declaration gains an unused section variable. The two private
  properness helpers explicitly omit accessibility; the public evaluation dual needs no model
  structure. Namespace opens and the continuation's inline instance repairs add no declaration
  binder, and the attempted private whiskering helper was removed before the final candidate.
- Q5 Proofs of at most 50 lines: checked — all 33 added/changed declarations were recounted in
  `declaration-spans-changed.log`, with maximum span 49. The accepted baseline's two principal
  modules retain maxima 27 and 45; no changed proof exceeds 50 lines.

## Declaration-specific record

The Q1/Q2 column names the actual searched content and the reuse conclusion. The Q5 column is the
span from the final `declaration-spans-changed.log`. The 21 accepted-baseline declarations are
listed first, followed by the continuation's 12 proof-only repairs. Open-only changes in `DerivedAdjunction.lean` and the
module documentation in `RightDerived.lean` introduce no separate declaration to add to this table.

### `Projective.llp_evaluationLeftAdjoint`

- Q1/Q2: `llp_evaluationLeftAdjoint`, `T.llp`, `evaluationLeftAdjoint`, `colimMap`; no replacement found.
- Q3: checked — `D`, `[SmallCategory D]`, `M`, `[Category M]`, `[HasColimitsOfSize M]`, `T`, `d`, `p`, `hp`, and `e` are all used to form or evaluate the conclusion; no model/accessibility hypothesis.
- Q4: checked — no section-variable leakage.
- Q5: span 11 lines.

### `functorCategory_cofibrations_evaluationLeftAdjoint` (private)

- Q1/Q2: Same expression plus `trivialFibrations_llp`; the old raw coproduct block was replaced by the public dual.
- Q3: checked — `[ModelCategory M]` is needed for the cofibration/LLP equality; the remaining arguments form the evaluation map and its levelwise property.
- Q4: checked — no accessibility argument added.
- Q5: span 6 lines.

### `cofibrations_accessibleProjectiveModelCategory_le`

- Q1/Q2: Name, cofibration inclusion, `rlp_evaluationRightAdjoint`, and the adjunction lifting goal; no prior result found.
- Q3: checked — the base model and accessibility instances are exactly those required to form the named projective structure; nothing cofibrantly generated or small-object related is assumed.
- Q4: checked.
- Q5: span 14 lines.

### `fibrations_accessibleInjectiveModelCategory_le`

- Q1/Q2: Name, fibration inclusion, `llp_evaluationLeftAdjoint`, and the dual lifting goal; no prior result found.
- Q3: checked — only the instances needed to form the named injective structure; no additional hypothesis.
- Q4: checked.
- Q5: span 15 lines.

### `isLeftQuillen_id_accessibleProjectiveModelCategory_accessibleInjectiveModelCategory`

- Q1/Q2: Full name, identity source/target, and `isLeftQuillen_iff_cofibrations_le_and_fibrations_le`; only the general criterion exists.
- Q3: checked — no external hypothesis beyond those of the two named structures. Both WFS instances are inferred at explicitly pinned source/target parent classes.
- Q4: checked.
- Q5: span 27 lines.

### `isQuillenEquivalence_id_accessibleProjectiveModelCategory_accessibleInjectiveModelCategory`

- Q1/Q2: Full name, identity criterion, and both weak-equivalence equations; no competing declaration found.
- Q3: checked — weak-equivalence equality is proved internally, and the explicit left-Quillen term required by the result is the preceding public theorem.
- Q4: checked.
- Q5: span 12 lines.

### `isLeftProper_of_levelwise` (private)

- Q1/Q2: Name, `IsStableUnderCobaseChangeAgainst.functorCategory`, `IsPushout.app`, and `isLeftProper_iff`; no existing transfer found.
- Q3: declined — `hW`, `hC`, and `[IsLeftProper M]` are retained as the substantive levelwise/properness inputs; no checked counterexample is supplied. The model arguments are needed to state the result.
- Q4: checked — `[IsAccessibleModel M]` is explicitly omitted.
- Q5: span 19 lines.

### `isRightProper_of_levelwise` (private)

- Q1/Q2: Name, `IsStableUnderBaseChangeAgainst.functorCategory`, `IsPullback.app`, and `isRightProper_iff`; no existing transfer found.
- Q3: declined — `hW`, `hF`, and `[IsRightProper M]` are retained; no checked counterexample is supplied. The model arguments are needed to state the result.
- Q4: checked — `[IsAccessibleModel M]` is explicitly omitted.
- Q5: span 19 lines.

### `isLeftProper_accessibleProjectiveModelCategory`

- Q1/Q2: Full name and projective left-properness statement; no prior result found.
- Q3: declined — `[IsLeftProper M]` is retained as the target hypothesis; no checked counterexample is supplied. All other instances form the named structure.
- Q4: checked.
- Q5: span 8 lines.

### `isLeftProper_accessibleInjectiveModelCategory`

- Q1/Q2: Full name and injective left-properness statement; no prior result found.
- Q3: declined — `[IsLeftProper M]` is retained; no checked counterexample is supplied. All other instances form the named structure.
- Q4: checked.
- Q5: span 8 lines.

### `isRightProper_accessibleProjectiveModelCategory`

- Q1/Q2: Full name and projective right-properness statement; no prior result found.
- Q3: declined — `[IsRightProper M]` is retained; no checked counterexample is supplied. All other instances form the named structure.
- Q4: checked.
- Q5: span 8 lines.

### `isRightProper_accessibleInjectiveModelCategory`

- Q1/Q2: Full name and injective right-properness statement; no prior result found.
- Q3: declined — `[IsRightProper M]` is retained; no checked counterexample is supplied. All other instances form the named structure.
- Q4: checked.
- Q5: span 8 lines.

### `Adjunction.isQuillenEquivalence_id_of_weakEquivalences_eq`

- Q1/Q2: Corrected `hQ` parent-class order and both uses; no other signature or consumer remains.
- Q3: declined — `M₁`, `M₂`, and `hQ` are needed to state the explicit two-structure conclusion. `hW` is the mathematical input and has no checked counterexample here; `hQ` is also the result’s required instance argument.
- Q4: checked — no new section variable.
- Q5: span 24 lines.

### `QuillenEquivalenceClosureConsumer.explicit_two_model_structure_identity`

- Q1/Q2: `@IsLeftQuillen.id` and the corrected canonical-model projections; this is the only other criterion consumer.
- Q3: checked — the canonical concrete model and identity left-Quillen proof are constructed locally; no new hypothesis.
- Q4: checked.
- Q5: span 15 lines.

### `IsLeftQuillen.map_weakEquivalence_of_isCofibrant`

- Q1/Q2: Current `map_weakEquivalence_of_cofibration` and the old removed call; the declaration name is preserved.
- Q3: declined — `[IsLeftQuillen F]`, both cofibrancy instances, and `[WeakEquivalence f]` are the substantive Brown hypotheses and have no newly checked counterexample. The category/model instances form those predicates.
- Q4: checked — no signature change.
- Q5: span 20 lines.

### `derives_comp_of_isLeftQuillen` (private)

- Q1/Q2: Current weak-equivalence preservation call and old `map_trivialCofibration`; no remaining stale call.
- Q3: declined — left-Quillen and localization hypotheses are the substantive inputs; no checked counterexample is supplied. The model instances form their classes.
- Q4: checked — no signature change.
- Q5: span 19 lines.

### `hasLeftDerivedFunctor_of_isLeftQuillen` (documentation)

- Q1/Q2: Updated only the referenced current declaration name; signature and proof were rechecked.
- Q3: declined — no new counterexample was constructed for the existing left-Quillen/localization hypotheses; no hypothesis or signature changed.
- Q4: checked.
- Q5: span 20 lines.

### `isLeftDerivedFunctor_comp_of_isLeftQuillen` (documentation)

- Q1/Q2: Updated only the referenced current declaration name; signature and proof were rechecked.
- Q3: declined — existing left-Quillen, localization, and derived-functor instances remain without a newly checked counterexample; none changed.
- Q4: checked.
- Q5: span 24 lines.

### `fibrantObject_derives_comp_of_isRightQuillen` (private)

- Q1/Q2: Current `map_weakEquivalence_of_fibration` and old `map_trivialFibration`; no remaining stale call.
- Q3: declined — right-Quillen and localization hypotheses are retained without a checked counterexample. The model instances form their classes.
- Q4: checked — no signature change.
- Q5: span 15 lines.

### `Adjunction.cofibrantLocalizerMorphism`

- Q1/Q2: Current weak-equivalence preservation call and the restricted localizer expression; no duplicate construction introduced.
- Q3: checked — all class and functor arguments are used by the existing definition; only its proof call changed.
- Q4: checked — no signature change.
- Q5: span 19 lines.

### `CategoryTheory.Under.isLeftQuillen_pushout`

- Q1/Q2: searched the current `Adjunction.IsQuillen.isLeftQuillen` projection and the old invalid
  field projection; the existing instance name and statement are preserved.
- Q3: checked — the model-category and morphism arguments are exactly those of the existing
  under-category adjunction; no hypothesis or signature changed.
- Q4: checked — no new section variable.
- Q5: span 9 lines.


## Continuation declarations

Every edit below is proof-only: no name, binder, instance argument, conclusion, source/target
direction, or public/private status changes. Q1/Q2 searches cover the declaration name and the old
and new call expressions in the full Tau Ceti and pinned Mathlib text. Q4 is `checked` for each:
there is no new section variable or leaked namespace instance. Q3 explicitly covers the existing
arguments; `declined` means that no new counterexample was constructed for a retained substantive
hypothesis, not that the hypothesis was ignored.

### `HomotopicalAlgebra.Quillen.isLeftQuillenColim` (local instance)

- Q1/Q2: `isLeftQuillenColim`, `(colimConstAdj ...).isLeftQuillen`, and
  `Adjunction.IsQuillen.isLeftQuillen`; the current projection is the direct replacement.
- Q3: declined — `[SmallCategory J]`, `[Category C]`, `[ModelCategory C]`,
  `[HasColimitsOfShape J C]`, `[ModelCategory (J ⥤ C)]`, and the adjunction's `IsQuillen` instance
  are unchanged; no new counterexample was supplied for the substantive Quillen/model hypotheses.
  The remaining instances form the colimit-constant adjunction and its morphism classes.
- Q4: checked — no new section variable.
- Q5: span 4 lines.

### `HomotopicalAlgebra.Quillen.isCofibrant_colimit`

- Q1/Q2: `isCofibrant_colimit`, the deleted `IsLeftQuillen.isCofibrant_obj`, and
  `isCofibrant_iff_of_isInitial`; no current wrapper is duplicated.
- Q3: declined — the diagram/model/colimit and `IsQuillen` instances and `hF : IsCofibrant F` are
  retained without a new counterexample. Initial-object preservation is obtained from the existing
  left adjunction, not added as a hypothesis.
- Q4: checked.
- Q5: span 13 lines.

### `HomotopicalAlgebra.Quillen.isHomotopyColimitCocone_mapCocone`

- Q1/Q2: the theorem name, `IsLeftQuillen.isCofibrant_whiskeringRight_obj`,
  `whiskeringRight_preservesColimitsOfShape`, `preservesColimitIso_inv_comp_desc`, and the
  resolution criterion; no new helper or duplicate declaration remains.
- Q3: declined — `hW`, `hW'`, both colimit-constant `IsQuillen` instances, `[IsLeftQuillen Φ]`,
  initial and `J`-colimit preservation, left-Quillen postcomposition, `hCof`, `hCof'`, `hc`, `hF`,
  `h`, and all four localization instances are unchanged and have no newly constructed
  counterexamples. The category/model and diagram-model instances form these hypotheses. No binder
  was removed or weakened; in particular `hCof'` and its target-levelwise use are retained.
- Q4: checked — no private helper or new section variable remains.
- Q5: span 49 lines.

### `CategoryTheory.Adjunction.isRightQuillen_of_cofibrations_le_and_fibrations_le_of_isFibrant`

- Q1/Q2: the declaration name, `IsRightQuillen.of`, and the current `fibrations_le` /
  `trivialFibrations_le` fields; the structure constructor is canonical.
- Q3: declined — the two model-category instances, `adj`, `hF`, and the fibrant-restricted `hG`
  are unchanged; no new counterexample was supplied for `hF` or `hG`.
- Q4: checked.
- Q5: span 21 lines.

### `HomotopicalAlgebra.Projective.WellOrder.colimConstAdj_wellOrder_isQuillen`

- Q1/Q2: the declaration name, `IsRightQuillen.of`, `fibrations_wellOrder_def`, and
  `trivialFibrations_wellOrder_eq`; no replacement declaration is introduced.
- Q3: declined — `[LinearOrder J]`, `[WellFoundedLT J]`, `[Nonempty J]`, `[ModelCategory C]`, and
  `[HasColimitsOfSize C]` are unchanged; no new counterexample was supplied for the order,
  nonemptiness, or colimit hypotheses.
- Q4: checked.
- Q5: span 17 lines.

### `HomotopicalAlgebra.Projective.WellOrder.weakEquivalence_colimMap_of_isCofibrant`

- Q1/Q2: the theorem name, the removed adjunction projection, the current `IsQuillen` field, and
  `IsLeftQuillen.map_weakEquivalence_of_isCofibrant`; Brown's existing result is reused.
- Q3: declined — the same well-order/model/colimit instances plus `hS`, `hT`, and `hφ` are
  retained without new counterexamples. The map `φ` and its source/target are unchanged.
- Q4: checked.
- Q5: span 12 lines.

### `HomotopicalAlgebra.DerivedColimitsConsumer.PUnitDiagram.constIsRightQuillen` (local instance)

- Q1/Q2: `constIsRightQuillen`, `IsRightQuillen.of`, and the two current structure fields; no new
  declaration or compatibility constructor is added.
- Q3: checked — this is a closed local instance for the already defined concrete transported model
  structure; it has no external mathematical hypothesis or changed binder.
- Q4: checked.
- Q5: span 12 lines.

### `HomotopicalAlgebra.Projective.CommutativeSquare.colimConstAdjSpanIsQuillen` (private)

- Q1/Q2: the private declaration name, `IsRightQuillen.of`, `Projective.fibrations_span_def`, and
  `Projective.trivialFibrations_span_eq`; the current structure literal is used directly.
- Q3: declined — `[ModelCategory C]` and `[HasColimitsOfShape WalkingSpan C]` are retained without
  new counterexamples; they are the existing inputs to the span colimit-constant adjunction.
- Q4: checked.
- Q5: span 16 lines.

### `HomotopicalAlgebra.Projective.CommutativeSquare.spanColimConstAdjIsQuillen` (private)

- Q1/Q2: the private declaration name and the same current span/structure API. The similarly named
  private proof in `HomotopyCocartesianPushout` is not public and cannot be reused across these
  modules without creating new API; the only repeated new text is the one-line constructor.
- Q3: declined — `[ModelCategory C]` and `[HasColimitsOfShape WalkingSpan C]` are retained without
  new counterexamples.
- Q4: checked.
- Q5: span 17 lines.

### `HomotopicalAlgebra.Projective.CommutativeSquare.id_isHomotopyCocartesian`

- Q1/Q2: the theorem name, `IsRightQuillen.of`, the current structure fields, and the existing
  `isHomotopyColimitCocone_of_isColimit`; no mathematical statement changes.
- Q3: declined — `[ModelCategory C]`, both localization instances, and `[IsCofibrant X]` are
  retained without new counterexamples. `L`, `LJ`, and `X` remain the original inputs.
- Q4: checked.
- Q5: span 23 lines.

### `HomotopicalAlgebra.Projective.CommutativeSquare.HorizontalRectangle.id_rectangle_roundTrip`

- Q1/Q2: the theorem name, `CategoryTheory.Arrow.ext`, `Arrow.mk_inj`, `Arrow.hom_ext`, and
  `eqToHom_left/right`; the proof uses existing extensionality API and an exact `simp only` set.
- Q3: checked — only `[Category C]` and the object `X` occur; there is no substantive mathematical
  hypothesis to drop and no signature change.
- Q4: checked.
- Q5: span 23 lines.

### `HomotopicalAlgebra.QuillenFibrantConsumer.identity_restricted_of_quillen`

- Q1/Q2: the theorem name, deleted `Adjunction.isQuillen_id`, and
  `identity_quillen_of_restricted`; the immediately preceding theorem has exactly the required
  type and is reused.
- Q3: checked — this is a closed concrete consumer with no external mathematical hypothesis; its
  canonical model structure and identity adjunction are unchanged.
- Q4: checked.
- Q5: span 10 lines.

## Final candidate review and mechanical cross-checks

The three actual-head continuation logs are `review-round1-candidate-87fc8a4e4ec9e9659e5b0876ed902feb8e5ded3c.log`,
`review-round2-candidate-29ac120eea63fbce674f42035c2eac3cc9e1feba.log`, and
`review-round3-candidate-192d32d83f4f4f8f277da7689f77b3594f26e603.log`. Every `## Files` section
lists all 19 changed files. The second review's private-helper lead was removed rather than merely
dispositioned; the final complete pass has no unresolved defect. The remaining import, public-use,
private-properness, and one-line-constructor leads are dispositioned in `REVIEW-DISPOSITIONS.md`.

- Public signatures and axioms: 15 reports, all only `propext`, `Classical.choice`, `Quot.sound`.
- Native LocalAxioms: 19 changed modules, 475 compiled declarations, zero violations.
- Scoped lint: 19 modules, 472 declarations, 83 documentation checks, 13 environment linters;
  zero new and zero ratchetable dot-notation findings.
- Character lines: all 19 changed sources and both external audit files pass with zero violations.
- Changed declaration spans: 33, maximum 49. No declaration was added by the continuation.
