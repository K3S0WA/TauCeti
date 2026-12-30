# MC §6.2.5 declaration-specific quality pass

Candidate: `4c65f6b562f5237b39c30cb596b1f92db31c9ce6`, against
`a9bd1025b3d11cf379d0083f94408e05590bc306`.

The searches are in `reuse-initial.log` and `reuse-candidate.log`. Every new public declaration is
covered below; there are no new private declarations. Q3 uses `declined` where no checked
counterexample is supplied, rather than claiming that every retained hypothesis is indispensable.
All instance arguments are included in that review.

## `HomotopicalAlgebra.Quillen.isHomotopyColimitCocone_iff_weakEquivalence_app_of_isTerminal`

* Q1 **checked** — searched `isHomotopyColimitCocone_iff_weakEquivalence_app_of_isTerminal`,
  terminal-colimit characterizations, `isIso_ι_of_isTerminal`, and weak-equivalence cancellation.
  No existing homotopy-colimit terminal criterion was found.
* Q2 **checked** — searched current TauCeti for the same predicate and terminal component, and
  `DerivedColimits` for near-clones. Open-PR searching was **declined** under the no-PR-activity
  boundary; current TauCeti and pinned Mathlib were searched fully.
* Q3 **declined** — retained `hW`, the Quillen colimit-constant adjunction, both model structures,
  colimit existence, both localizations, and `ht`. The replacement criterion uses the first two;
  colimit existence is needed for `colimit.desc`; localizations and model structures determine the
  exact `IsHomotopyColimitCocone` predicate; `ht` makes the terminal colimit leg invertible. No
  counterexample is claimed for dropping any of them. Independent index universes remain allowed.
* Q4 **checked** — no `example` declaration is used. `terminal_type`, `terminal_forward`, and
  `terminal_backward` exercise the equivalence and both implications on `Type 0`.
* Q5 **checked** — declaration span 33 lines; no over-100-character line.

## `HomotopicalAlgebra.Quillen.isCofibrant_whiskerLeft`

* Q1 **checked** — searched `isCofibrant_whiskerLeft`, restriction cofibrancy, and left-Quillen
  preservation of cofibrant diagrams. No existing declaration with this statement was found.
* Q2 **checked** — searched current TauCeti for cofibrant restrictions and near-clones. Open-PR
  searching was declined under the boundary; the main restriction theorem uses this helper.
* Q3 **declined** — retained the left-Quillen instance and `[IsCofibrant F']`. Left Quillen maps
  the initial-to-cofibrant arrow, while `F'` is the standard projectively cofibrant replacement.
  The theorem deliberately omits `u.IsRightAdjoint` and all non-empty colimit assumptions: they are
  not used. `SmallCategory`, category, model-category, and localization instances are reviewed as
  parameters of the surrounding API, with no counterexample claimed.
* Q4 **checked** — the main right-adjoint restriction theorem is a direct user, so this is not an
  unused special case.
* Q5 **checked** — declaration span 15 lines; no over-100-character line. The docstring states
  only the proved forward implication, not an equivalence with being left Quillen.

## `HomotopicalAlgebra.Quillen.isHomotopyColimitCocone_whisker_of_isRightAdjoint`

* Q1 **checked** — searched right-adjoint/final reindexing, `Final.colimitIso`, and the exact
  homotopy-colimit whiskering statement. Existing ordinary-colimit comparison APIs are reused;
  no existing homotopy-colimit theorem was found.
* Q2 **checked** — searched current TauCeti for the same statement and for private variants.
  Open-PR searching was declined under the boundary.
* Q3 **declined** — retained `hW`, `hW'`, both colimit-constant Quillen adjunctions, both diagram
  model structures, both colimits and localizations, `u.IsRightAdjoint`, the left-Quillen instance,
  and the input homotopy-colimit proof. Finality uses the right adjoint; the left-Quillen instance
  preserves the projectively cofibrant replacement; the other inputs are those of the replacement
  criterion and the exact localized predicate. The universes of `J` and `J'` are independent.
  No counterexample is claimed for weakening these assumptions.
* Q4 **checked** — `restriction_type` uses the nonidentity terminal selection
  `Discrete.{0} PUnit ⥤ Fin 2`, with an explicit adjunction, rather than only the identity functor.
* Q5 **checked** — declaration span 50 lines after factoring restricted cofibrancy; no long line.

## `CategoryTheory.Localization.homotopyConstRestrictionIso`

* Q1 **checked** — searched `homotopyConstRestrictionIso`, `localizedFunctor`/`homotopyConst`
  combinations, and constant-restriction isomorphisms. No existing declaration was found.
* Q2 **checked** — searched current TauCeti for that name and statement, including private variants.
  Open-PR searching was declined under the boundary.
* Q3 **declined** — retained the small categories, category `M`, morphism property `W`, functor
  `f`, and the three localizations. These determine the source and target of the natural iso. The
  compatibility proof does not add model-category or accessibility assumptions; the colimit-shape
  instances used by the homotopy-Kan section are not needed by the two following theorems and are
  explicitly omitted there. No counterexample is claimed.
* Q4 **checked** — the compatibility lemma and final composition theorem consume the iso.
* Q5 **checked** — declaration span 31 lines; no over-100-character line.

## `CategoryTheory.Localization.homotopyLeftKanMap_homotopyColimitMap_comp`

* Q1 **checked** — searched the exact compatibility name, `homotopyLeftKanMap` with
  `homotopyColimitMap`, and cocone-whiskering equations. No existing equation was found.
* Q2 **checked** — searched current TauCeti for composite-cocone and localized-leg equations,
  including private declarations. Open-PR searching was declined under the boundary.
* Q3 **declined** — retained `F`, `G`, `η`, `c`, `Y`, and `g`, plus their categories and
  localizations. These are precisely the data of the two Hom maps and the localized-constant iso.
  The two colimit-shape instances are explicitly omitted. No model-category, terminal-object, or
  right-adjoint hypothesis is added. No counterexample is claimed.
* Q4 **checked** — the final composition theorem uses the equation for every `Y`.
* Q5 **checked** — declaration span 37 lines; no over-100-character line.

## `CategoryTheory.Localization.isHomotopyColimitCocone_comp_isHomotopyLeftKanExtension_iff`

* Q1 **checked** — searched generic Kan/colimit composition, `lanCompColimIso`, and the exact
  homotopy-colimit/composite-cocone equivalence. No existing generic theorem was found.
* Q2 **checked** — searched current TauCeti for that equivalence and for private near-clones.
  Open-PR searching was declined under the boundary.
* Q3 **declined** — retained `h`, the actual homotopy-left-Kan proof, `η`, `c`, and all
  localization parameters. The proof uses `h` for the Kan Hom bijection, so it is not detachable.
  `F`, `G`, `Y`, and `c` determine the two cocones. The theorem has no model-category,
  accessibility, terminal-object, or right-adjoint hypothesis, and both colimit-shape instances
  are omitted. No counterexample is claimed.
* Q4 **checked** — the projection corollary and the final Hom-bijection argument consume both
  directions; there is no ordinary-colimit substitute for the localized universal property.
* Q5 **checked** — declaration span 48 lines; no over-100-character line.

## `HomotopicalAlgebra.isHomotopyColimitCocone_whisker_of_isRightAdjoint_accessibleProjectiveModelCategory`

* Q1 **checked** — searched the accessible-projective right-adjoint statement and the
  `adj.whiskerLeft` construction. No duplicate accessible corollary was found.
* Q2 **checked** — searched current TauCeti for the same accessible statement and for local
  instance variants. Open-PR searching was declined under the boundary.
* Q3 **declined** — retained `hM`, `hM'`, `u.IsRightAdjoint`, and `h`. Accessibility supplies
  local presentability and the projective structures; the right adjoint supplies finality; `h` is
  the exhibited homotopy colimit. The local `adj.whiskerLeft` Quillen proof uses levelwise
  fibrations and trivial fibrations and supplies the left-Quillen instance required by the generic
  theorem. `L`, `LD`, and `LD'` are the actual localization parameters. No counterexample is
  claimed, and independent universes are retained.
* Q4 **checked** — `restriction_type` and `restriction_localized` instantiate this theorem.
* Q5 **checked** — declaration span 39 lines; no over-100-character line.

## `HomotopicalAlgebra.isHomotopyColimitCocone_comp_isHomotopyLeftKanExtension_prodFst_iff`

* Q1 **checked** — searched projection/composite-cocone compatibility, projection comma products,
  and `CostructuredArrow.prodEquivalence`. The generic composition is new; this is its
  pointwise-criterion corollary, not a nested family of unrelated colimits.
* Q2 **checked** — searched current TauCeti for the exact projection statement and private
  near-clones. Open-PR searching was declined under the boundary.
* Q3 **declined** — retained `hM`, `hMmax`, `hη`, `η`, `c`, and arbitrary `L`, `LD`, `LP`.
  The accepted pointwise criterion requires these accessibility instances; `hη` supplies the Kan
  universal property; the other parameters state the exact localized equivalence. The other
  factor's separate `hM'` is unnecessary because `hMmax` suffices. No terminal object in `J'`,
  right-adjoint property of the projection, or stronger ordinary-Kan conclusion is assumed. No
  counterexample is claimed.
* Q4 **checked** — `projection_type` and `projection_localized` exercise both directions and the
  literal `(Cocone.precompose η).obj (c.whisker pr)` composite, with leg and point equations.
* Q5 **checked** — declaration span 41 lines; no over-100-character line.

## Local proof terms and instance arguments

The local Quillen instance proof for `adj.whiskerLeft` was reviewed with the accessible restriction
declaration: its source/target projective structures and both levelwise fibration classes are used.
The local `point`, `e`, `heq`, `hB`, and `hηQ` terms in the two Kan composition proofs were checked
for unused hypotheses and correct directions. They are local proof terms, not new public or private
API declarations. Every goal/`have` in a proof longer than five lines is included in the recorded
reuse searches: `hτ0`, `hτu`, `hF'u`, `comparison`, `hn`, `e`, `heq`, `hB`, and `hηQ`.
