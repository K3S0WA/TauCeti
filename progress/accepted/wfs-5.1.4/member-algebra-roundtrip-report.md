# Proposition 4: induced algebra composition round trip

## Result

The new modules prove the remaining backward Proposition 4 comparison in full, for an arbitrary
accepted input `D : Prop4.Composition M`. There are no new hypotheses and no input AWFS.

The principal public equations are:

- `inducedCompAlgebra_eq_input`: equality of full exact-arrow algebra structures;
- `inducedVerticalComposition_eq_input`: equality of full indexed vertical algebras;
- `toReconstructedVertical_comp`: the same comparison with the input composite transported forward;
- `ofAlgebra_input_comp`: equality of the actual canonical lifting operation with the reconstructed
  AWFS two-stage operation;
- `inducedCompositionOps_identity`, `inducedCompositionOps_comp`, and
  `inducedCompositionOps_eq_input`: the nullary/binary operation package is the original package.

This is not a consequence of `toAlgebraicWFS_toMonad`; the proof compares structure squares,
lifting operations, and indexed algebra data.

## Mathematical argument

`AlgebraicAlgebraReconstruction.lean` supplies generic Bourke--Garner (2.11). For any AWFS it
constructs the canonical square from `R f` to the composite of the free algebras on `L f` and `f`.
Its boundary is computed by `right_counit`, `left_counit`, and `Δ_point`. The algebra-map proof uses
actual coherent canonical lifts: `freeOn_isCoherent_point` rewrites multiplication followed by
comultiplication, and cofree naturality identifies the resulting lift with the two-stage composite
lift. `freeAlgebraHom_freeComposite_square` then identifies the ordinary free extension by
adjunction uniqueness into the same target.

`AlgebraicProp4RoundTrip.lean` implements the final Prop4 paragraph rather than merely comparing
monads. It constructs `secondExtensionMap` and then `firstExtensionMap`, vertically pastes them
using the input `Composition.vCompOn`, and independently pastes their forward counterparts using
`AlgebraCell.vComp`. The generic (2.11) map supplies the missing free-composite rectangle. Original
and forward comparison squares have identical components, and their unit adjunct is the identity
square. Finally `AlgebraOn.eq_of_common_free_map` applies free-algebra uniqueness separately into
the two targets, identifying their structure squares without comparing algebra objects in unlike
types.

All difficult equalities use exact-arrow `AlgebraHomOn` statements. The only use of `heq_of_eq` is
the final invocation of the accepted indexed `VerticalAlgebra.ext` API, after the exact-arrow
algebra equality has already been proved; there is no cast, `eqToHom`, or `erw` in the mathematical
core.

## Ordinary consumer and nonvacuity

`Prop4RoundTripConsumer.lean` uses only ordinary imports and exercises the generic (2.11) square and
uniqueness equation, both adapters, both comparison maps, the input and forward pastings, the full
indexed-algebra round trip, the selected-lift formula, identity composition, and the equality of
`CompositionOps` packages. It defines actual algebras `boolUnit : Bool ⟶ PUnit` and `unitId` for
the identity-left input and applies the round trip to their concrete composite.

`Prop4RoundTripAudit.lean` reports the axioms of the main construction and all principal comparison
theorems. Every report is exactly `propext`, `Classical.choice`, and `Quot.sound`.

## Remaining boundary

Original object-identity strict-monadic double-category transport is not part of this result.
`MonadicIdentityConnectedData.lean` still requires raw identity/horizontal/target cells and an
explicit one-sided strict inverse of the EM comparison. A genuine original concrete double category
additionally needs the strict transport and double-category comparison producing this presentation;
the file supplies neither, and a bare Mathlib monadic equivalence is not a substitute. No weakened
object-identity statement, strict-monadic input theorem, Prop5 transport, or full Theorem 6
recognition is claimed here.

## Verification

All final sources are warning-fatally replayed with pinned Lean 4.37.0 through

`python3 .skill/tauceti-contribute/scripts/tauceti.py --repo ROOT lake env ...`

using the own-directory mirror of the accepted canonical overlays. The replay covers both TauCeti
modules, the ordinary consumer, and the axiom audit. `final-source-manifest-before.sha256` and
`final-source-manifest-after.sha256` cover the exact replayed new sources and accepted algebra
inputs; the before/after hashes are required to agree.
