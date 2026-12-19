/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import CoalgebraStrictIsoComparison
public import ComonadicRecovery

/-!
# Raw-input interface for original coalgebra recognition

The genuine original-to-top comonad isomorphism is now supplied by `ComonadicRecovery`. Thus the
only remaining inputs are the actual full vertical composition and its two raw comparisons with
original vertical identities and composition. This interface is conditional and does not claim
to be full recognition until those arguments are constructed.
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

local instance coalgebraRawInterfaceVerticalArrowCategory :
    Category.{max v s} (VerticalArrow D) := verticalArrowCategory (D := D)

namespace ComonadicPresentation

variable {F : CArrow H ⥤ VerticalArrow D}
  (P : ComonadicPresentation (D := D) H V U F)

/-- A raw identity comparison upgraded through the recovered original-to-top comonad iso. -/
theorem topForwardVertical_id_of_raw
    (Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U)) (X : C)
    (h : P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
      (VerticalArrow.id X) = Q.idArrow (U.obj X)) :
    P.forwardVertical H V U (P.originalComonadIsoTopSourceComonad H V U) Q
      (VerticalArrow.id X) = CoalgebraArrow.identityCoalgebra Q.toAlgebraicWFS (U.obj X) :=
  P.forwardVertical_id_of_comparison H V U (P.originalComonadIsoTopSourceComonad H V U) Q X h

/-- A raw binary comparison upgraded through the recovered original-to-top comonad iso. -/
theorem topForwardVertical_comp_of_raw
    (Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U))
    {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z)
    (h : P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
      (edgeArrow H V (edgeComp V f g)) =
      Q.compArrow (P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
        (edgeArrow H V f))
      (P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
        (edgeArrow H V g))) :
    P.forwardVertical H V U (P.originalComonadIsoTopSourceComonad H V U) Q
      (edgeArrow H V (edgeComp V f g)) =
      CoalgebraArrow.comp Q.toAlgebraicWFS
        (P.forwardVertical H V U (P.originalComonadIsoTopSourceComonad H V U) Q
          (edgeArrow H V f))
        (P.forwardVertical H V U (P.originalComonadIsoTopSourceComonad H V U) Q
          (edgeArrow H V g)) :=
  P.forwardVertical_comp_of_comparison H V U (P.originalComonadIsoTopSourceComonad H V U)
    Q f g h

/-- Strict double recognition with only genuine vertical composition and raw comparisons left. -/
noncomputable def topStrictDoubleIsoOfRawComparisons
    (Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U))
    (hid : ∀ X, P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
      (VerticalArrow.id X) = Q.idArrow (U.obj X))
    (hcomp : ∀ {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z),
      P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
        (edgeArrow H V (edgeComp V f g)) =
      Q.compArrow (P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
        (edgeArrow H V f))
      (P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
        (edgeArrow H V g))) :
    StrictDoubleIso D (CoalgebraArrow.doubleCategory Q.toAlgebraicWFS) :=
  P.strictDoubleIsoOfVerticalLaws H V U (P.originalComonadIsoTopSourceComonad H V U) Q
    (fun X => P.topForwardVertical_id_of_raw H V U Q X (hid X))
    (fun f g => P.topForwardVertical_comp_of_raw H V U Q f g (hcomp f g))

/-- The raw-input comparison recovers the original concrete forgetful functor. -/
theorem topStrictDoubleIsoOfRawComparisons_hom_comp_forgetful
    (Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U))
    (hid : ∀ X, P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
      (VerticalArrow.id X) = Q.idArrow (U.obj X))
    (hcomp : ∀ {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z),
      P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
        (edgeArrow H V (edgeComp V f g)) =
      Q.compArrow (P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
        (edgeArrow H V f))
      (P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
        (edgeArrow H V g))) :
    (P.topStrictDoubleIsoOfRawComparisons H V U Q hid hcomp).hom.comp
      (CoalgebraArrow.forgetful Q.toAlgebraicWFS) = U :=
  P.strictDoubleIsoOfVerticalLaws_hom_comp_forgetful H V U
    (P.originalComonadIsoTopSourceComonad H V U) Q
    (fun X => P.topForwardVertical_id_of_raw H V U Q X (hid X))
    (fun f g => P.topForwardVertical_comp_of_raw H V U Q f g (hcomp f g))

/-- The raw-input forward comparison satisfies the original object equation. -/
theorem topStrictDoubleIsoOfRawComparisons_hom_obj
    (Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U))
    (hid : ∀ X, P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
      (VerticalArrow.id X) = Q.idArrow (U.obj X))
    (hcomp : ∀ {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z),
      P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
        (edgeArrow H V (edgeComp V f g)) =
      Q.compArrow (P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
        (edgeArrow H V f))
      (P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
        (edgeArrow H V g))) (a : C) :
    (P.topStrictDoubleIsoOfRawComparisons H V U Q hid hcomp).hom.obj a = a :=
  P.strictDoubleIsoOfVerticalLaws_hom_obj H V U
    (P.originalComonadIsoTopSourceComonad H V U) Q
    (fun X => P.topForwardVertical_id_of_raw H V U Q X (hid X))
    (fun f g => P.topForwardVertical_comp_of_raw H V U Q f g (hcomp f g)) a

/-- The raw-input inverse is definitionally the identity on objects. -/
theorem topStrictDoubleIsoOfRawComparisons_inv_obj
    (Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U))
    (hid : ∀ X, P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
      (VerticalArrow.id X) = Q.idArrow (U.obj X))
    (hcomp : ∀ {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z),
      P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
        (edgeArrow H V (edgeComp V f g)) =
      Q.compArrow (P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
        (edgeArrow H V f))
      (P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
        (edgeArrow H V g))) (a : C) :
    (P.topStrictDoubleIsoOfRawComparisons H V U Q hid hcomp).inv.obj a = a := rfl

end ComonadicPresentation
end CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition
