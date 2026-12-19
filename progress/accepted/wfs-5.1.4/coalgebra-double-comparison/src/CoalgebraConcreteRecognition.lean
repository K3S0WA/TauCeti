/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import CoalgebraRawRecognitionInterface
public import ComonadicAWFS

/-!
# Full original coalgebra recognition

The concrete original vertical composition and both raw comparisons close the strict-double
bridge. `topStrictDoubleIso` is unconditional; the earlier `OfConcreteComposition` constructor is
only the reusable adapter. No AWFS, extra composition, or comparison is an input to the final
recognition theorem.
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

local instance coalgebraConcreteVerticalArrowCategory :
    Category.{max v s} (VerticalArrow D) := verticalArrowCategory (D := D)

namespace ComonadicPresentation

variable {F : CArrow H ⥤ VerticalArrow D}
  (P : ComonadicPresentation (D := D) H V U F)

/-- The full concrete vertical composition used for recognition. -/
noncomputable abbrev recognizedVerticalComposition :
    FactorizationComonad.VerticalComposition (P.topSourceComonad H V U) :=
  P.topSourceVerticalComposition H V U

/-- The AWFS reconstructed from the concrete original vertical composition. -/
noncomputable abbrev recognizedAWFS := P.topSourceAWFS H V U

/-- Strict recognition with only the two original raw comparison equations left to prove. -/
noncomputable def topStrictDoubleIsoOfConcreteComposition
    (hid : ∀ X, P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
      (VerticalArrow.id X) = (P.recognizedVerticalComposition H V U).idArrow (U.obj X))
    (hcomp : ∀ {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z),
      P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
        (edgeArrow H V (edgeComp V f g)) =
      (P.recognizedVerticalComposition H V U).compArrow
        (P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
          (edgeArrow H V f))
        (P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
          (edgeArrow H V g))) :
    StrictDoubleIso D (CoalgebraArrow.doubleCategory (P.recognizedAWFS H V U)) :=
  P.topStrictDoubleIsoOfRawComparisons H V U (P.recognizedVerticalComposition H V U) hid hcomp

/-- The concrete-composition comparison recovers the original forgetful functor. -/
theorem topStrictDoubleIsoOfConcreteComposition_hom_comp_forgetful
    (hid : ∀ X, P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
      (VerticalArrow.id X) = (P.recognizedVerticalComposition H V U).idArrow (U.obj X))
    (hcomp : ∀ {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z),
      P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
        (edgeArrow H V (edgeComp V f g)) =
      (P.recognizedVerticalComposition H V U).compArrow
        (P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
          (edgeArrow H V f))
        (P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
          (edgeArrow H V g))) :
    (P.topStrictDoubleIsoOfConcreteComposition H V U hid hcomp).hom.comp
      (CoalgebraArrow.forgetful (P.recognizedAWFS H V U)) = U :=
  P.topStrictDoubleIsoOfRawComparisons_hom_comp_forgetful H V U
    (P.recognizedVerticalComposition H V U) hid hcomp

/-- The concrete-composition comparison satisfies the original object equation. -/
theorem topStrictDoubleIsoOfConcreteComposition_hom_obj
    (hid : ∀ X, P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
      (VerticalArrow.id X) = (P.recognizedVerticalComposition H V U).idArrow (U.obj X))
    (hcomp : ∀ {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z),
      P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
        (edgeArrow H V (edgeComp V f g)) =
      (P.recognizedVerticalComposition H V U).compArrow
        (P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
          (edgeArrow H V f))
        (P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
          (edgeArrow H V g))) (a : C) :
    (P.topStrictDoubleIsoOfConcreteComposition H V U hid hcomp).hom.obj a = a :=
  P.topStrictDoubleIsoOfRawComparisons_hom_obj H V U
    (P.recognizedVerticalComposition H V U) hid hcomp a

/-- The concrete-composition inverse is definitionally the identity on objects. -/
theorem topStrictDoubleIsoOfConcreteComposition_inv_obj
    (hid : ∀ X, P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
      (VerticalArrow.id X) = (P.recognizedVerticalComposition H V U).idArrow (U.obj X))
    (hcomp : ∀ {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z),
      P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
        (edgeArrow H V (edgeComp V f g)) =
      (P.recognizedVerticalComposition H V U).compArrow
        (P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
          (edgeArrow H V f))
        (P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
          (edgeArrow H V g))) (a : C) :
    (P.topStrictDoubleIsoOfConcreteComposition H V U hid hcomp).inv.obj a = a := rfl

/-- The original vertical identity is strictly the concrete normalized identity operation. -/
theorem comparisonVertical_top_id_raw (X : C) :
    P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
      (VerticalArrow.id X) = (P.recognizedVerticalComposition H V U).idArrow (U.obj X) :=
  P.topSourceComparisonVertical_id H V U X

/-- The original vertical composite is strictly the concrete normalized binary operation. -/
theorem comparisonVertical_top_comp_raw {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z) :
    P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
      (edgeArrow H V (edgeComp V f g)) =
      (P.recognizedVerticalComposition H V U).compArrow
        (P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
          (edgeArrow H V f))
        (P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
          (edgeArrow H V g)) :=
  P.topSourceComparisonVertical_comp H V U f g

/-- Unconditional strict-double recognition for the original strictly comonadic presentation. -/
noncomputable def topStrictDoubleIso :
    StrictDoubleIso D (CoalgebraArrow.doubleCategory (P.recognizedAWFS H V U)) :=
  P.topStrictDoubleIsoOfConcreteComposition H V U
    (P.comparisonVertical_top_id_raw H V U)
    (fun f g => P.comparisonVertical_top_comp_raw H V U f g)

/-- The recognized comparison lies over the original concrete commutative-square functor. -/
theorem topStrictDoubleIso_hom_comp_forgetful :
    (P.topStrictDoubleIso H V U).hom.comp
      (CoalgebraArrow.forgetful (P.recognizedAWFS H V U)) = U :=
  P.topStrictDoubleIsoOfConcreteComposition_hom_comp_forgetful H V U
    (P.comparisonVertical_top_id_raw H V U)
    (fun f g => P.comparisonVertical_top_comp_raw H V U f g)

/-- The recognized comparison satisfies the recorded identity-on-objects equation. -/
theorem topStrictDoubleIso_hom_obj (a : C) :
    (P.topStrictDoubleIso H V U).hom.obj a = a :=
  P.topStrictDoubleIsoOfConcreteComposition_hom_obj H V U
    (P.comparisonVertical_top_id_raw H V U)
    (fun f g => P.comparisonVertical_top_comp_raw H V U f g) a

/-- The recognized strict inverse is definitionally the identity on objects. -/
theorem topStrictDoubleIso_inv_obj (a : C) :
    (P.topStrictDoubleIso H V U).inv.obj a = a := rfl

end ComonadicPresentation
end CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition
