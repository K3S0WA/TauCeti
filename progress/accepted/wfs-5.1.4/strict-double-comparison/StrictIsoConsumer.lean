import StrictIsoComparison

namespace StrictIsoConsumer

open CategoryTheory
open CategoryTheory.Monad
open TauCeti StrictDoubleCategory DoubleCategoryStruct
open CategoryTheory.MorphismProperty
open CategoryTheory.MorphismProperty.AlgebraicWFS
open CategoryTheory.MorphismProperty.AlgebraicWFS.StrictRecognition
open CategoryTheory.MorphismProperty.AlgebraicWFS.StrictRecognition.Presentation
open CategoryTheory.MorphismProperty.AlgebraicWFS.StrictRecognition.VerticalArrow

universe s v u w

variable {C : Type u} (H : Category.{v} C) (V : Category.{w} C)
  {D : StrictDoubleCategory.{s} C H V}
  (U : StrictDoubleFunctor D (@commutativeSquares C H))

local instance : Category.{max v s} (VerticalArrow D) := verticalArrowCategory (D := D)

noncomputable section

variable {F : CArrow H ⥤ VerticalArrow D}
  (P : Presentation (D := D) H V U F)

example (Q : Prop4.Composition P.identityConnectedData.topRightMonad)
    (hid : ∀ X, P.forwardVertical H V U Q (VerticalArrow.id X) =
      CoalgebraLiftOperation.identityVerticalAlgebra
        (A := Q.toAlgebraicWFS) (U.obj X))
    (hcomp : ∀ {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z),
      P.forwardVertical H V U Q (edgeArrow H V (edgeComp V f g)) =
        (P.forwardVertical H V U Q (edgeArrow H V f)).comp
          (P.forwardVertical H V U Q (edgeArrow H V g))) :
    StrictDoubleIso D (AlgebraicWFS.doubleCategory Q.toAlgebraicWFS) :=
  P.strictDoubleIsoOfVerticalLaws H V U Q hid hcomp

example (Q : Prop4.Composition P.identityConnectedData.topRightMonad)
    (hid : ∀ X, P.forwardVertical H V U Q (VerticalArrow.id X) =
      CoalgebraLiftOperation.identityVerticalAlgebra
        (A := Q.toAlgebraicWFS) (U.obj X))
    (hcomp : ∀ {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z),
      P.forwardVertical H V U Q (edgeArrow H V (edgeComp V f g)) =
        (P.forwardVertical H V U Q (edgeArrow H V f)).comp
          (P.forwardVertical H V U Q (edgeArrow H V g))) :
    (P.strictDoubleIsoOfVerticalLaws H V U Q hid hcomp).hom.comp
      (AlgebraicWFS.forgetful Q.toAlgebraicWFS) = U :=
  P.strictDoubleIsoOfVerticalLaws_hom_comp_forgetful H V U Q hid hcomp

example (Q : Prop4.Composition P.identityConnectedData.topRightMonad) (X : C)
    (h : P.comparisonVertical H V U (VerticalArrow.id X) = Q.id (U.obj X)) :
    P.forwardVertical H V U Q (VerticalArrow.id X) =
      CoalgebraLiftOperation.identityVerticalAlgebra
        (A := Q.toAlgebraicWFS) (U.obj X) :=
  P.forwardVertical_id_of_comparison H V U Q X h

example (Q : Prop4.Composition P.identityConnectedData.topRightMonad)
    {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z)
    (h : P.comparisonVertical H V U (edgeArrow H V (edgeComp V f g)) =
      Q.vcomp (P.comparisonVertical H V U (edgeArrow H V f))
        (P.comparisonVertical H V U (edgeArrow H V g))) :
    P.forwardVertical H V U Q (edgeArrow H V (edgeComp V f g)) =
      (P.forwardVertical H V U Q (edgeArrow H V f)).comp
        (P.forwardVertical H V U Q (edgeArrow H V g)) :=
  P.forwardVertical_comp_of_comparison H V U Q f g h

end

open CategoryTheory.MorphismProperty.AlgebraicWFS.StrictRecognition.Presentation

#print axioms transport_untransport
#print axioms untransport_transport
#print axioms rightMonadComparisonAlgebra_inverseVertical
#print axioms forwardVertical_inverseVertical
#print axioms inverseVerticalArrow_forward
#print axioms inverseVertical_id
#print axioms inverseVertical_comp
#print axioms cell_eq
#print axioms forwardCell_inverseCell
#print axioms strictDoubleIsoOfVerticalLaws
#print axioms strictDoubleIsoOfVerticalLaws_hom_comp_forgetful
#print axioms forwardVertical_id_of_comparison
#print axioms forwardVertical_comp_of_comparison
#print axioms strictDoubleIsoOfVerticalLaws_hom_obj

end StrictIsoConsumer
