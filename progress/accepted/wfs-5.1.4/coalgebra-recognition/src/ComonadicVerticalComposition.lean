/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import ComonadicAssociativity

/-!
# Genuine vertical composition on source-normalized coalgebras

This file assembles the operations and laws proved from the original strict double category.
No reconstructed AWFS or round-trip composition is used: the nullary and binary operations,
unit/associativity laws, vertical pasting, source cells, and identity-map cells are all constructed
before passing to the generic backward reconstruction in a separate consumer file.
-/

@[expose] public section

universe s v u w

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition

open CategoryTheory
open CategoryTheory.Comonad
open CategoryTheory.MorphismProperty.FunctorialFactorizationData
open TauCeti StrictDoubleCategory DoubleCategoryStruct

variable {C : Type u} (H : Category.{v} C) (V : Category.{w} C)
  {D : StrictDoubleCategory.{s} C H V}
  (U : StrictDoubleFunctor D (@commutativeSquares C H))

local instance : Category.{max v s} (VerticalArrow D) := verticalArrowCategory (D := D)

namespace ComonadicPresentation

variable {F : CArrow H ⥤ VerticalArrow D}
  (P : ComonadicPresentation (D := D) H V U F)
  {L R : @MorphismProperty C H.toCategoryStruct}
  {G : @FunctorialFactorizationData C H L R}
  (K : @FactorizationComonad C H L R G) (e : P.adj.toComonad ≅ K.toComonad)

/-- The full vertical composition induced by the original vertical identities and composition. -/
noncomputable def normalizedVerticalComposition : FactorizationComonad.VerticalComposition K where
  id X := P.normalizedIdentity H V U K e X
  comp a b := P.normalizedComposite H V U K e a b
  id_comp a :=
    (P.normalizedLeftUnit H V U K e a).trans
      (P.normalizedRoundTripVertical_eq H V U K e a)
  comp_id a :=
    (P.normalizedRightUnit H V U K e a).trans
      (P.normalizedRoundTripVertical_eq H V U K e a)
  assoc a b c := P.normalizedAssoc H V U K e a b c
  vComp α β := P.normalizedCompositeCell H V U K e _ _ α β
  source a := P.normalizedSourceCellOn H V U K e a
  identityMap p := P.normalizedIdentityCell H V U K e p

/-- The nullary operation is the original transported vertical identity. -/
@[simp] theorem normalizedVerticalComposition_id (X : C) :
    (P.normalizedVerticalComposition H V U K e).id X =
      P.normalizedIdentity H V U K e X := rfl

/-- The binary operation is the exact comparison of the original vertical composite. -/
@[simp] theorem normalizedVerticalComposition_comp {X Y Z : C}
    {f : Edge H X Y} {g : Edge H Y Z}
    (a : @FactorizationComonad.CoalgebraOn C H L R G K X Y f)
    (b : @FactorizationComonad.CoalgebraOn C H L R G K Y Z g) :
    (P.normalizedVerticalComposition H V U K e).comp a b =
      P.normalizedComposite H V U K e a b := rfl

/-- The unconditional original-to-top-source comonad isomorphism. -/
noncomputable abbrev topSourceIso : P.adj.toComonad ≅
    (P.topSourceComonad H V U).toComonad :=
  P.originalComonadIsoTopSourceComonad H V U

/-- Full vertical coalgebra composition on the concrete raw top-source first-factor comonad. -/
noncomputable def topSourceVerticalComposition :
    FactorizationComonad.VerticalComposition (P.topSourceComonad H V U) :=
  P.normalizedVerticalComposition H V U (P.topSourceComonad H V U)
    (P.topSourceIso H V U)

end ComonadicPresentation
end CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition
