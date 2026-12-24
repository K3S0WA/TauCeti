/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.CofibrantPushout

/-!
# Consumers of cofibrant pushouts

The consumers use arbitrary weak equivalences and cofibrations, an arbitrary actual square and its
cofibration/weak-equivalence factorization, and an arbitrary model category whose objects are all
cofibrant. An initial identity square is included as a concrete non-vacuity witness.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization

universe v u vD uD vDJ uDJ

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C]

/-- A chosen pushout of an arbitrary weak equivalence between cofibrant objects along an
arbitrary cofibration is a weak equivalence. -/
theorem weakEquivalence_explicit_pushout [ModelCategory C] {X X' A : C}
    (x : X ⟶ X') (l : X ⟶ A) [IsCofibrant X] [IsCofibrant X']
    [WeakEquivalence x] [Cofibration l] : WeakEquivalence (pushout.inl l x) :=
  weakEquivalence_of_isPushout_of_isCofibrant (IsPushout.of_hasPushout l x).flip

namespace Projective.CommutativeSquare

open HorizontalRectangle

/-- The arbitrary top map of an actual pushout square is factored into two actual pushout squares,
which are homotopy cocartesian together with their horizontal composite. -/
theorem factorization_pasting_consumer
    {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]
    [ModelCategory C] [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {sq : Square C} (h : IsPushout sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄)
    [IsCofibrant sq.X₁] [IsCofibrant sq.X₂] [Cofibration sq.f₁₃] :
    IsPushout (factorizationRectangle h).f₁₂ (factorizationRectangle h).f₁₄
      (factorizationRectangle h).f₂₅ (factorizationRectangle h).f₄₅ ∧
    IsPushout (factorizationRectangle h).f₂₃ (factorizationRectangle h).f₂₅
      (factorizationRectangle h).f₃₆ (factorizationRectangle h).f₅₆ ∧
    (factorizationRectangle h).f₁₂ ≫ (factorizationRectangle h).f₂₃ = sq.f₁₂ ∧
    (factorizationRectangle h).f₄₅ ≫ (factorizationRectangle h).f₅₆ = sq.f₃₄ ∧
    IsHomotopyCocartesian (weakEquivalences C) L LJ
      (leftSquare (factorizationRectangle h)) ∧
    IsHomotopyCocartesian (weakEquivalences C) L LJ
      (rightSquare (factorizationRectangle h)) ∧
    IsHomotopyCocartesian (weakEquivalences C) L LJ
      (compositeSquare (factorizationRectangle h)) := by
  exact ⟨factorizationRectangle_left h, factorizationRectangle_right h,
    factorizationRectangle_top h, factorizationRectangle_bottom h,
    isHomotopyCocartesian_factorizationRectangle L LJ h⟩

/-- The identity square as a bundled commutative square. -/
abbrev idSquare (X : C) : Square C where
  X₁ := X
  X₂ := X
  X₃ := X
  X₄ := X
  f₁₂ := 𝟙 X
  f₁₃ := 𝟙 X
  f₂₄ := 𝟙 X
  f₃₄ := 𝟙 X
  fac := by simp

/-- The identity square is an actual pushout square. -/
theorem idSquare_isPushout (X : C) :
    IsPushout (idSquare X).f₁₂ (idSquare X).f₁₃ (idSquare X).f₂₄ (idSquare X).f₃₄ :=
  IsPushout.of_id_fst

/-- The initial identity square is an explicit homotopy-cocartesian pushout witness. -/
theorem initial_idSquare_isHomotopyCocartesian
    {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]
    [ModelCategory C] [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)] :
    IsHomotopyCocartesian (weakEquivalences C) L LJ
      (Square.toArrowArrowFunctor'.obj (idSquare (⊥_ C))) := by
  let _ : IsCofibrant (⊥_ C) := by
    rw [isCofibrant_iff_of_isInitial (𝟙 (⊥_ C)) initialIsInitial]
    infer_instance
  exact isHomotopyCocartesian_of_isPushout_of_isCofibrant L LJ
    (idSquare_isPushout (⊥_ C))

end Projective.CommutativeSquare

/-- Ordinary-import consumer of the all-objects-cofibrant left-properness instance. -/
theorem isLeftProper_consumer [ModelCategory C] (h : ∀ X : C, IsCofibrant X) :
    IsLeftProper C := by
  let _ := h
  infer_instance

end HomotopicalAlgebra
