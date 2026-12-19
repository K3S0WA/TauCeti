/- Ordinary downstream consumer of full original coalgebra strict-double recognition. -/
module

public import CoalgebraConcreteRecognition

universe s v u w

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition

open CategoryTheory
open CategoryTheory.Comonad
open CategoryTheory.MorphismProperty.FunctorialFactorizationData
open TauCeti StrictDoubleCategory DoubleCategoryStruct

variable {C : Type u} (H : Category.{v} C) (V : Category.{w} C)
  {D : StrictDoubleCategory.{s} C H V}
  (U : StrictDoubleFunctor D (@commutativeSquares C H))

local instance finalCoalgebraConsumerVerticalArrowCategory :
    Category.{max v s} (VerticalArrow D) := verticalArrowCategory (D := D)

namespace ComonadicPresentation

variable {F : CArrow H ⥤ VerticalArrow D}
  (P : ComonadicPresentation (D := D) H V U F)

/-- The raw original identity comparison has no auxiliary premise. -/
example (X : C) :
    P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
      (VerticalArrow.id X) = (P.recognizedVerticalComposition H V U).idArrow (U.obj X) :=
  P.comparisonVertical_top_id_raw H V U X

/-- The raw original binary comparison has no auxiliary premise. -/
example {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z) :
    P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
      (edgeArrow H V (edgeComp V f g)) =
      (P.recognizedVerticalComposition H V U).compArrow
        (P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
          (edgeArrow H V f))
        (P.comparisonVertical H V U (P.originalComonadIsoTopSourceComonad H V U)
          (edgeArrow H V g)) :=
  P.comparisonVertical_top_comp_raw H V U f g

/-- Full recognition uses exactly the AWFS reconstructed from the original vertical composition. -/
noncomputable example : StrictDoubleIso D
    (CoalgebraArrow.doubleCategory (P.topSourceAWFS H V U)) :=
  P.topStrictDoubleIso H V U

example : (P.topStrictDoubleIso H V U).hom.comp (P.topStrictDoubleIso H V U).inv =
    StrictDoubleFunctor.id D :=
  (P.topStrictDoubleIso H V U).hom_inv_id

example : (P.topStrictDoubleIso H V U).inv.comp (P.topStrictDoubleIso H V U).hom =
    StrictDoubleFunctor.id (CoalgebraArrow.doubleCategory (P.topSourceAWFS H V U)) :=
  (P.topStrictDoubleIso H V U).inv_hom_id

example : (P.topStrictDoubleIso H V U).hom.comp
    (CoalgebraArrow.forgetful (P.topSourceAWFS H V U)) = U :=
  P.topStrictDoubleIso_hom_comp_forgetful H V U

example (a : C) : (P.topStrictDoubleIso H V U).hom.obj a = a :=
  P.topStrictDoubleIso_hom_obj H V U a

example (a : C) : (P.topStrictDoubleIso H V U).inv.obj a = a :=
  P.topStrictDoubleIso_inv_obj H V U a

/-- The reconstructed AWFS recovers the raw first-factor comonad exactly. -/
example : (P.topSourceAWFS H V U).toComonad = (P.topSourceComonad H V U).toComonad :=
  P.topSourceAWFS_toComonad H V U

/-- The reconstructed second-factor monad is the vertical-composition monad exactly. -/
example : (P.topSourceAWFS H V U).toMonad =
    (P.topSourceVerticalComposition H V U).toMonad :=
  P.topSourceAWFS_toMonad H V U

/-- The original comonad is recovered up to a genuine comonad isomorphism. -/
noncomputable example : P.adj.toComonad ≅ (P.topSourceAWFS H V U).toComonad :=
  P.originalComonadIsoTopSourceAWFS H V U

/-- The whole reconstructed vertical-composition input round-trips strictly. -/
example : FactorizationComonad.VerticalComposition.RoundTrip.inducedVerticalComposition
    (P.topSourceVerticalComposition H V U) = P.topSourceVerticalComposition H V U :=
  P.topSourceAWFS_inducedVerticalComposition_eq_input H V U

#print axioms comparisonVertical_top_id_raw
#print axioms comparisonVertical_top_comp_raw
#print axioms topStrictDoubleIso
#print axioms topStrictDoubleIso_hom_comp_forgetful
#print axioms topStrictDoubleIso_hom_obj
#print axioms topStrictDoubleIso_inv_obj
#print axioms topSourceVerticalComposition
#print axioms topSourceAWFS
#print axioms topSourceAWFS_toComonad
#print axioms topSourceAWFS_toMonad
#print axioms originalComonadIsoTopSourceAWFS
#print axioms topSourceAWFS_inducedVerticalComposition_eq_input
#print axioms strictDoubleIsoOfVerticalLaws
#print axioms forwardOfVerticalLaws
#print axioms inverseOfVerticalLaws
#print axioms forwardCell_inverseCell
#print axioms cell_eq

end ComonadicPresentation
end CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition
