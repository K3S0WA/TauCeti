/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.CofibrantPushout

/-!
# Consumers of pushouts between cofibrant objects

The chosen pushout of an arbitrary weak equivalence between cofibrant objects is a weak
equivalence. The coproduct-leg specialization makes this explicit, without an identity or
isomorphism assumption on the given map. Other consumers exhibit the factorization
rectangle and its actual pasting, identity and initial witnesses, and left properness when all
objects are cofibrant.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization

universe v u vD uD vDJ uDJ

namespace HomotopicalAlgebra.CofibrantPushoutConsumer

open HomotopicalAlgebra
open HomotopicalAlgebra.Projective.CommutativeSquare

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]

/-- The chosen pushout of an arbitrary weak equivalence between cofibrant objects along a
cofibration is a weak equivalence. -/
theorem weakEquivalence_pushout_inl {X Y Z : C} (f : X ⟶ Y) (i : X ⟶ Z)
    [IsCofibrant X] [IsCofibrant Y] [Cofibration i] [WeakEquivalence f] :
    WeakEquivalence (pushout.inl i f) :=
  (IsPushout.of_hasPushout i f).flip.weakEquivalence_of_isCofibrant

/-- The chosen pushout along a coproduct leg preserves an arbitrary weak equivalence between
cofibrant objects. The map need not be an identity or an isomorphism. -/
theorem weakEquivalence_pushout_coprod_inl {X Y Z : C} (f : X ⟶ Y)
    [IsCofibrant X] [IsCofibrant Y] [IsCofibrant Z] [WeakEquivalence f] :
    WeakEquivalence (pushout.inl (coprod.inl : X ⟶ X ⨿ Z) f) :=
  weakEquivalence_pushout_inl f coprod.inl

/-- Identity non-vacuity for the chosen-pushout consumer. -/
theorem weakEquivalence_pushout_inl_id (X : C) [IsCofibrant X] :
    WeakEquivalence (pushout.inl (𝟙 X) (𝟙 X)) :=
  weakEquivalence_pushout_inl (𝟙 X) (𝟙 X)

/-- Initial-object non-vacuity for the chosen-pushout consumer. -/
theorem weakEquivalence_pushout_inl_initial_id :
    WeakEquivalence (pushout.inl (𝟙 (⊥_ C)) (𝟙 (⊥_ C))) := by
  let _ : IsCofibrant (⊥_ C) := by
    rw [isCofibrant_iff_of_isInitial (𝟙 (⊥_ C)) initialIsInitial]
    infer_instance
  exact weakEquivalence_pushout_inl_id (⊥_ C)

/-- The factorization rectangle exhibits an arbitrary top map as a cofibration followed by a
trivial fibration, gives two actual pushout squares, and pastes to the original square. -/
theorem factorizationRectangle_pasting {S : HomotopicalAlgebra.Projective.CommutativeSquare C}
    (h : IsPushout S.hom.left S.left.hom S.right.hom S.hom.right) :
    let R := factorizationRectangle S.left.hom S.hom.left S.hom.right S.right.hom h.flip
    Cofibration R.f₁₂ ∧ WeakEquivalence R.f₂₃ ∧
      R.f₁₂ ≫ R.f₂₃ = S.left.hom ∧
      R.f₄₅ ≫ R.f₅₆ = S.right.hom ∧
      IsPushout R.f₁₂ R.f₁₄ R.f₂₅ R.f₄₅ ∧
      IsPushout R.f₂₃ R.f₂₅ R.f₃₆ R.f₅₆ ∧
      HorizontalRectangle.compositeSquare R = S := by
  exact ⟨factorizationRectangle_cofibration_f₁₂ _ _ _ _ _,
    factorizationRectangle_weakEquivalence_f₂₃ _ _ _ _ _,
    factorizationRectangle_f₁₂_comp_f₂₃ _ _ _ _ _,
    factorizationRectangle_f₄₅_comp_f₅₆ _ _ _ _ _,
    factorizationRectangle_left_isPushout _ _ _ _ _,
    factorizationRectangle_right_isPushout _ _ _ _ _,
    factorizationRectangle_compositeSquare h⟩

/-- The actual pushout consumer for homotopy-cocartesian squares. -/
theorem isHomotopyCocartesian_actualPushout
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : HomotopicalAlgebra.Projective.CommutativeSquare C}
    (h : IsPushout S.hom.left S.left.hom S.right.hom S.hom.right)
    [IsCofibrant S.left.left] [IsCofibrant S.left.right] [Cofibration S.hom.left] :
    IsHomotopyCocartesian (weakEquivalences C) L LJ S :=
  isHomotopyCocartesian_of_isPushout_of_isCofibrant L LJ h

/-- Left properness is available under an ordinary import whenever every object is cofibrant. -/
theorem isLeftProper_allCofibrant (C : Type u) [Category.{v} C] [ModelCategory C]
    [∀ X : C, IsCofibrant X] : IsLeftProper C := inferInstance

end HomotopicalAlgebra.CofibrantPushoutConsumer
