import TauCeti.CategoryTheory.MorphismProperty.AlgebraicProp4RoundTrip
import TauCeti.CategoryTheory.MorphismProperty.AlgebraicProp4Nonvacuity

open CategoryTheory CategoryTheory.MorphismProperty
open CategoryTheory.MorphismProperty.FunctorialFactorizationData

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.Prop4.RoundTrip.Consumer

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}

section GenericAWFS

open CategoryTheory.MorphismProperty.AlgebraicWFS
open CategoryTheory.MorphismProperty.AlgebraicWFS.Reconstruction

variable (A : AlgebraicWFS L R)

example (f : Arrow C) :
    (freeCompositeDeltaSquare A f).left = (A.δ.app f).right := rfl

example (f : Arrow C) :
    A.fact.point.app f ≫ freeCompositeDeltaSquare A f = freeCompositeExtensionSquare A f :=
  point_comp_freeCompositeDeltaSquare A f

example (f : Arrow C) :
    (freeAlgebraHom A (freeCompositeVerticalAlgebra A f).algebra
      (freeCompositeExtensionSquare A f)).square = freeCompositeDeltaSquare A f :=
  freeAlgebraHom_freeComposite_square A f

example (f : Arrow C) : secondFreeVerticalAlgebra A f = freeVerticalAlgebra A f :=
  secondFreeVerticalAlgebra_eq A f

end GenericAWFS

section CompositionRoundTrip

variable {F : FunctorialFactorizationData L R} {M : RightMonad F} (D : Composition M)

example {f : Arrow C} (a : AlgebraOn M f) :
    ofReconstructedAlgebra D (toReconstructedAlgebra D a) = a :=
  ofReconstructedAlgebra_to D a

example {X Y Z : C} (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    ofReconstructedVertical D (inducedVerticalComposition D f g) = D.vcomp f g :=
  inducedVerticalComposition_eq_input D f g

example {X Y Z : C} (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    toReconstructedVertical D (D.vcomp f g) = inducedVerticalComposition D f g :=
  toReconstructedVertical_comp D f g

example {X Y Z : C} (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    originalComparisonSquare D f g = forwardComparisonSquare D f g :=
  comparisonSquare_eq D f g

example {X Y Z : C} (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    F.point.app (Arrow.mk (f.hom ≫ g.hom)) ≫ originalComparisonSquare D f g = 𝟙 _ :=
  point_comp_originalComparisonSquare D f g

example {X Y Z : C} (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    (forwardPastingCell D f g).square.left = (firstPastingSquare f g).left := rfl

example {X Y Z : C} (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    AlgebraicWFS.CoalgebraLiftOperation.ofAlgebra
      (toReconstructedVertical D (D.vcomp f g)).algebra =
      AlgebraicWFS.CoalgebraLiftOperation.compOperation
        (toReconstructedVertical D f) (toReconstructedVertical D g) :=
  ofAlgebra_input_comp D f g

/-- The operation equality computes to the actual two-stage selected diagonal filler. -/
example {X Y Z : C} (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z)
    {q : Arrow C} (k : AlgebraicWFS.CoalgebraOn D.toAlgebraicWFS q)
    (square : q ⟶ Arrow.mk (f.hom ≫ g.hom)) :
    (AlgebraicWFS.CoalgebraLiftOperation.ofAlgebra
      (toReconstructedVertical D (D.vcomp f g)).algebra).lift k square =
      (AlgebraicWFS.CoalgebraLiftOperation.ofAlgebra
        (toReconstructedVertical D f).algebra).lift k
          (AlgebraicWFS.CoalgebraLiftOperation.compFirstSquare
            (toReconstructedVertical D f) (toReconstructedVertical D g) k square) := by
  rw [ofAlgebra_input_comp]
  rfl

example (X : C) : (inducedCompositionOps D).identity X = D.toCompositionOps.identity X :=
  inducedCompositionOps_identity D X

example {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (a : AlgebraOn M (Arrow.mk f)) (b : AlgebraOn M (Arrow.mk g)) :
    (inducedCompositionOps D).comp a b = D.toCompositionOps.comp a b :=
  inducedCompositionOps_comp D a b

example : inducedCompositionOps D = D.toCompositionOps := inducedCompositionOps_eq_input D

end CompositionRoundTrip

namespace Concrete

open CategoryTheory.MorphismProperty.AlgebraicWFS.Prop4.Nonvacuity

/-- A concrete algebra on `Bool ⟶ PUnit` for the identity-left factorization. -/
noncomputable def boolUnit : VerticalAlgebra (rightMonad (C := Type 0)) Bool PUnit where
  hom := ↾fun _ : Bool ↦ PUnit.unit
  algebra := algebraOn (Arrow.mk (↾fun _ : Bool ↦ PUnit.unit))

/-- A concrete composable identity algebra on `PUnit`. -/
noncomputable def unitId : VerticalAlgebra (rightMonad (C := Type 0)) PUnit PUnit where
  hom := 𝟙 PUnit
  algebra := algebraOn (Arrow.mk (𝟙 PUnit))

noncomputable example :
    ofReconstructedVertical composition (inducedVerticalComposition composition boolUnit unitId) =
    composition.vcomp boolUnit unitId :=
  inducedVerticalComposition_eq_input composition boolUnit unitId

example : inducedCompositionOps (composition (C := Type 0)) =
    (composition (C := Type 0)).toCompositionOps :=
  inducedCompositionOps_eq_input composition

example : composition.toAlgebraicWFS.toMonad = (rightMonad (C := Type 0)).toMonad :=
  composition.toAlgebraicWFS_toMonad

end Concrete

end CategoryTheory.MorphismProperty.AlgebraicWFS.Prop4.RoundTrip.Consumer
