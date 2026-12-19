/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicStrictRecognitionAssociativity

/-!
# Full normalized composition and AWFS reconstruction from strict recognition

The normalized identity and original `compositeAlgebra` supply nullary and binary full-algebra
operations. Original structured cells prove both units, associativity, `vId`, and binary source-cell
compatibility. These are assembled as a genuine Prop4 `Composition`. Only then does the accepted
backward Proposition 4 produce an AWFS. The recovered second-factor monad is the input right monad,
and is isomorphic to the monad of the original strict presentation through both accepted monad isos.
-/

@[expose] public section

universe s v u w

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.StrictRecognition

open CategoryTheory
open TauCeti StrictDoubleCategory DoubleCategoryStruct
open CategoryTheory.Monad

variable {C : Type u} (H : Category.{v} C) (V : Category.{w} C)
  {D : StrictDoubleCategory.{s} C H V}
  (U : StrictDoubleFunctor D (@commutativeSquares C H))

local instance : Category.{max v s} (VerticalArrow D) := verticalArrowCategory (D := D)

namespace Presentation

variable {F : CArrow H ⥤ VerticalArrow D}
  (P : Presentation (D := D) H V U F)
  {L R : @MorphismProperty C H.toCategoryStruct}
  {G : @FunctorialFactorizationData C H L R}
  (N : @Prop4.RightMonad C H L R G) (e : P.adj.toMonad ≅ N.toMonad)

/-- The nullary and binary normalized full-algebra operations. -/
noncomputable def normalizedCompositionOps : Prop4.CompositionOps N where
  identity := P.normalizedIdentity H V U N e
  comp := P.normalizedComposite H V U N e

/-- The normalized full Prop4 composition, with every law and source-cell field. -/
noncomputable def normalizedComposition : Prop4.Composition N where
  toCompositionOps := P.normalizedCompositionOps H V U N e
  id_comp f :=
    (Prop4.VerticalAlgebra.eq_of_identityCell _ _
      (P.normalizedLeftUnitCell H V U N e f)).trans
      (P.normalizedRoundTripVertical_eq H V U N e f)
  comp_id f :=
    (Prop4.VerticalAlgebra.eq_of_identityCell _ _
      (P.normalizedRightUnitCell H V U N e f)).trans
      (P.normalizedRoundTripVertical_eq H V U N e f)
  assoc f g h := Prop4.VerticalAlgebra.eq_of_identityCell _ _
    (P.normalizedAssocCell H V U N e f g h)
  vId := P.normalizedIdentityCell H V U N e
  vCompOn wf wg α β := P.normalizedCompositeCell H V U N e wf wg α β

/-- The normalized composition reconstructs a genuine AWFS by the accepted backward Prop4. -/
noncomputable def normalizedAWFS : AlgebraicWFS L R :=
  (P.normalizedComposition H V U N e).toAlgebraicWFS

/-- The AWFS recovers the raw right-monad input, including unit and associativity. -/
theorem normalizedAWFS_toMonad : (P.normalizedAWFS H V U N e).toMonad = N.toMonad :=
  Prop4.Composition.toAlgebraicWFS_toMonad (P.normalizedComposition H V U N e)

/-- The normalized composition's underlying operations are the accepted exact-carrier operations. -/
theorem normalizedComposition_toOps : (P.normalizedComposition H V U N e).toCompositionOps =
    P.normalizedCompositionOps H V U N e := rfl

/-- The actual monad iso from the original strict presentation to its top-class raw right monad. -/
noncomputable def originalMonadIsoTopRightMonad :
    P.adj.toMonad ≅ P.identityConnectedData.topRightMonad.toMonad :=
  P.identityConnectedData.isoNormalizedMonad.trans
    P.identityConnectedData.topRightMonadIsoNormalizedMonad.symm

/-- Full normalized composition specialized to the accepted top-class raw Prop4 input. -/
noncomputable def topComposition : Prop4.Composition P.identityConnectedData.topRightMonad :=
  P.normalizedComposition H V U P.identityConnectedData.topRightMonad
    (P.originalMonadIsoTopRightMonad H V U)

/-- The AWFS obtained from the full normalized strict-recognition composition. -/
noncomputable def topAWFS : AlgebraicWFS (⊤ : @MorphismProperty C H.toCategoryStruct) ⊤ :=
  (P.topComposition H V U).toAlgebraicWFS

/-- Identity in the specialized normalized composition computes to the original identity
transport. -/
@[simp] theorem topComposition_identity (X : C) :
    (P.topComposition H V U).toCompositionOps.identity X =
      P.normalizedIdentity H V U P.identityConnectedData.topRightMonad
        (P.originalMonadIsoTopRightMonad H V U) X := rfl

/-- Binary composition computes through the accepted original `compositeAlgebra`. -/
@[simp] theorem topComposition_comp {X Y Z : C} {f : Edge H X Y} {g : Edge H Y Z}
    (a : @Prop4.AlgebraOn C H (⊤ : @MorphismProperty C H.toCategoryStruct) ⊤
      P.identityConnectedData.topFactorizationData P.identityConnectedData.topRightMonad
      (@Arrow.mk C H _ _ f))
    (b : @Prop4.AlgebraOn C H (⊤ : @MorphismProperty C H.toCategoryStruct) ⊤
      P.identityConnectedData.topFactorizationData P.identityConnectedData.topRightMonad
      (@Arrow.mk C H _ _ g)) :
    (P.topComposition H V U).toCompositionOps.comp a b =
      P.normalizedComposite H V U P.identityConnectedData.topRightMonad
        (P.originalMonadIsoTopRightMonad H V U) a b := rfl

/-- The top-class AWFS recovers the exact raw right monad of the normalized factorization. -/
theorem topAWFS_toMonad :
    (P.topAWFS H V U).toMonad = P.identityConnectedData.topRightMonad.toMonad :=
  Prop4.Composition.toAlgebraicWFS_toMonad (P.topComposition H V U)

/-- The AWFS factorization is exactly the normalized factorization supplied for the raw right
monad. -/
@[simp] theorem topAWFS_fact :
    (P.topAWFS H V U).fact = P.identityConnectedData.topFactorizationData := rfl

/-- The reconstructed monad agrees with the codomain normalization through the accepted monad
iso. -/
noncomputable def topAWFSMonadIsoNormalizedMonad :
    (P.topAWFS H V U).toMonad ≅ P.identityConnectedData.normalizedMonad :=
  P.identityConnectedData.topRightMonadIsoNormalizedMonad

/-- The reconstructed monad is isomorphic to the original adjunction monad in the reverse
direction. -/
noncomputable def topAWFSMonadIsoOriginalMonad :
    (P.topAWFS H V U).toMonad ≅ P.adj.toMonad :=
  (P.originalMonadIsoTopRightMonad H V U).symm

end Presentation
end CategoryTheory.MorphismProperty.AlgebraicWFS.StrictRecognition
