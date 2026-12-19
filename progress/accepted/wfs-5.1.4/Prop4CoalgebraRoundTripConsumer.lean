/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Prop4Consumer
import TauCeti.CategoryTheory.MorphismProperty.AlgebraicCoalgebraProp4RoundTrip

namespace CategoryTheory.MorphismProperty.FunctorialFactorizationData.FactorizationComonad
namespace VerticalComposition.RoundTrip.Consumer

open CategoryTheory
open FunctorialFactorizationData
open CategoryTheory.MorphismProperty.AlgebraicWFS
open FactorizationComonad.VerticalComposition.RoundTrip

universe v u

variable {C : Type u} [Category.{v} C] {ℒ ℛ : MorphismProperty C}
  {F : FunctorialFactorizationData ℒ ℛ} {K : FactorizationComonad F}

/-- Generic downstream use of the exact-arrow binary composition round trip. -/
example (V : VerticalComposition K) {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (a : CoalgebraOn K f) (b : CoalgebraOn K g) :
    ofReconstructedComp V a b = V.comp a b :=
  inducedComp_eq_input V a b

/-- Generic downstream use of the full composition, including all law and cell fields. -/
example (V : VerticalComposition K) : inducedVerticalComposition V = V :=
  inducedVerticalComposition_eq_input V

/-- Generic downstream use of the canonical lifting-operation round trip. -/
example (V : VerticalComposition K) {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (a : CoalgebraOn K f) (b : CoalgebraOn K g) :
    LiftOperation.ofCoalgebraArrow V.toAlgebraicWFS
      (toReconstructedCoalgebra V (V.comp a b)) =
      CoalgebraArrow.compOperation V.toAlgebraicWFS
        (toReconstructedCoalgebra V a) (toReconstructedCoalgebra V b) :=
  ofCoalgebraArrow_input_comp V a b

/-- Concrete nonvacuity on the identity-left AWFS on `Type 0`. -/
abbrev typeZeroInput : VerticalComposition (ForwardAdapter.ofAWFS
    (isomorphismsTopAlgebraicWFS (C := Type 0))) :=
  ForwardAdapter.typeZeroVertical

example : inducedVerticalComposition typeZeroInput = typeZeroInput :=
  inducedVerticalComposition_eq_input typeZeroInput

example : inducedVerticalArrowComp typeZeroInput (typeZeroInput.idArrow PUnit)
    (typeZeroInput.idArrow PUnit) =
    typeZeroInput.compArrow (typeZeroInput.idArrow PUnit) (typeZeroInput.idArrow PUnit) :=
  inducedVerticalArrowComp_eq_input typeZeroInput (typeZeroInput.idArrow PUnit)
    (typeZeroInput.idArrow PUnit)

end VerticalComposition.RoundTrip.Consumer
end CategoryTheory.MorphismProperty.FunctorialFactorizationData.FactorizationComonad
