/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import ComonadicVerticalComposition
public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicCoalgebraProp4RoundTrip

/-!
# AWFS reconstructed from the original vertical coalgebra composition

This is the downstream consumer of the genuine `topSourceVerticalComposition`.  It applies the
accepted generic reconstruction only after all vertical-composition fields have been built.  The
results here are reconstruction and exact recovery equations, not by themselves a strict-double
recognition theorem for the original presentation.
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

/-- The AWFS reconstructed from the actual original vertical coalgebra composition. -/
noncomputable def topSourceAWFS :
    AlgebraicWFS (⊤ : @MorphismProperty C H.toCategoryStruct) ⊤ :=
  (P.topSourceVerticalComposition H V U).toAlgebraicWFS

/-- Reconstruction retains exactly the normalized factorization data. -/
@[simp] theorem topSourceAWFS_fact :
    (P.topSourceAWFS H V U).fact = P.topSourceFactorizationData H V U :=
  FactorizationComonad.VerticalComposition.toAlgebraicWFS_fact
    (P.topSourceVerticalComposition H V U)

/-- The reconstructed AWFS recovers exactly the raw first-factor comonad. -/
theorem topSourceAWFS_toComonad :
    (P.topSourceAWFS H V U).toComonad = (P.topSourceComonad H V U).toComonad :=
  FactorizationComonad.VerticalComposition.toAlgebraicWFS_toComonad
    (P.topSourceVerticalComposition H V U)

/-- The reconstructed second-factor monad is exactly the monad built from vertical composition. -/
theorem topSourceAWFS_toMonad :
    (P.topSourceAWFS H V U).toMonad = (P.topSourceVerticalComposition H V U).toMonad :=
  FactorizationComonad.VerticalComposition.toAlgebraicWFS_toMonad
    (P.topSourceVerticalComposition H V U)

/-- The original adjunction comonad is recovered up to a genuine comonad isomorphism. -/
noncomputable def originalComonadIsoTopSourceAWFS :
    P.adj.toComonad ≅ (P.topSourceAWFS H V U).toComonad := by
  rw [P.topSourceAWFS_toComonad H V U]
  exact P.originalComonadIsoTopSourceComonad H V U

/-- The induced reconstructed identity is exactly the original vertical identity operation. -/
theorem topSourceAWFS_inducedIdentity_eq_input (X : C) :
    FactorizationComonad.VerticalComposition.RoundTrip.ofReconstructedIdentity
      (P.topSourceVerticalComposition H V U) X =
      (P.topSourceVerticalComposition H V U).id X :=
  FactorizationComonad.VerticalComposition.RoundTrip.inducedIdentity_eq_input
    (P.topSourceVerticalComposition H V U) X

/-- The induced reconstructed composite is exactly the original vertical composite operation. -/
theorem topSourceAWFS_inducedComp_eq_input {X Y Z : C} {f : Edge H X Y} {g : Edge H Y Z}
    (a : FactorizationComonad.CoalgebraOn (P.topSourceComonad H V U) f)
    (b : FactorizationComonad.CoalgebraOn (P.topSourceComonad H V U) g) :
    FactorizationComonad.VerticalComposition.RoundTrip.ofReconstructedComp
      (P.topSourceVerticalComposition H V U) a b =
      (P.topSourceVerticalComposition H V U).comp a b :=
  FactorizationComonad.VerticalComposition.RoundTrip.inducedComp_eq_input
    (P.topSourceVerticalComposition H V U) a b

/-- The entire reconstructed vertical-composition structure recovers the original input. -/
theorem topSourceAWFS_inducedVerticalComposition_eq_input :
    FactorizationComonad.VerticalComposition.RoundTrip.inducedVerticalComposition
      (P.topSourceVerticalComposition H V U) = P.topSourceVerticalComposition H V U :=
  FactorizationComonad.VerticalComposition.RoundTrip.inducedVerticalComposition_eq_input
    (P.topSourceVerticalComposition H V U)

end ComonadicPresentation
end CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition
