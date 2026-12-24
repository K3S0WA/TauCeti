/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.CofibrantChangeOfBase
public import TauCeti.AlgebraicTopology.ModelCategory.HomotopyCocartesianPasting
public import TauCeti.AlgebraicTopology.ModelCategory.Proper

/-!
# Pushouts along cofibrations from cofibrant objects

An actual pushout square of a map between cofibrant objects along a cofibration is homotopy
cocartesian. The proof factors the top map as a cofibration followed by a weak equivalence,
uses ordinary pushout pasting to identify the second square, and applies homotopy-cocartesian
pasting. If every object is cofibrant, the model category is therefore left proper.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization

universe v u vD uD vDJ uDJ

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C]

/-- A factorization as a cofibration followed by a trivial fibration. -/
noncomputable abbrev cofibrationTrivialFibrationFactorization [ModelCategory C]
    {X Y : C} (x : X ⟶ Y) :=
  MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C) x

namespace Projective.CommutativeSquare

open HorizontalRectangle

variable [ModelCategory C]

/-- The horizontal rectangle obtained by factoring the top map of an actual pushout square and
pushing out the cofibration part. -/
noncomputable abbrev factorizationRectangle {sq : Square C}
    (h : IsPushout sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄) :
    HorizontalRectangle C := by
  let d := cofibrationTrivialFibrationFactorization sq.f₁₂
  let hl := IsPushout.of_hasPushout d.i sq.f₁₃
  exact
    { X₁ := sq.X₁
      X₂ := d.Z
      X₃ := sq.X₂
      X₄ := sq.X₃
      X₅ := pushout d.i sq.f₁₃
      X₆ := sq.X₄
      f₁₂ := d.i
      f₂₃ := d.p
      f₁₄ := sq.f₁₃
      f₂₅ := pushout.inl d.i sq.f₁₃
      f₃₆ := sq.f₂₄
      f₄₅ := pushout.inr d.i sq.f₁₃
      f₅₆ := hl.desc (d.p ≫ sq.f₂₄) sq.f₃₄ (by
        rw [← Category.assoc, d.fac, h.w])
      leftFac := hl.w
      rightFac := (hl.inl_desc _ _ _).symm }

lemma factorizationRectangle_top {sq : Square C}
    (h : IsPushout sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄) :
    (factorizationRectangle h).f₁₂ ≫ (factorizationRectangle h).f₂₃ = sq.f₁₂ := by
  with_unfolding_all exact (cofibrationTrivialFibrationFactorization sq.f₁₂).fac

lemma factorizationRectangle_bottom {sq : Square C}
    (h : IsPushout sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄) :
    (factorizationRectangle h).f₄₅ ≫ (factorizationRectangle h).f₅₆ = sq.f₃₄ := by
  with_unfolding_all exact (IsPushout.of_hasPushout
    (cofibrationTrivialFibrationFactorization sq.f₁₂).i sq.f₁₃).inr_desc _ _ _

lemma factorizationRectangle_left {sq : Square C}
    (h : IsPushout sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄) :
    IsPushout (factorizationRectangle h).f₁₂ (factorizationRectangle h).f₁₄
      (factorizationRectangle h).f₂₅ (factorizationRectangle h).f₄₅ := by
  with_unfolding_all exact IsPushout.of_hasPushout _ _

lemma factorizationRectangle_right {sq : Square C}
    (h : IsPushout sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄) :
    IsPushout (factorizationRectangle h).f₂₃ (factorizationRectangle h).f₂₅
      (factorizationRectangle h).f₃₆ (factorizationRectangle h).f₅₆ := by
  let R := factorizationRectangle h
  have ho : IsPushout (R.f₁₂ ≫ R.f₂₃) R.f₁₄ R.f₃₆ (R.f₄₅ ≫ R.f₅₆) := by
    rw [factorizationRectangle_top, factorizationRectangle_bottom]
    exact h
  exact ho.of_left R.rightFac (factorizationRectangle_left h)

/-- The identity-component comparison from the pasted factorization rectangle to the original
square. -/
noncomputable abbrev factorizationRectangleCompositeMap {sq : Square C}
    (h : IsPushout sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄) :
    compositeSquare (factorizationRectangle h) ⟶ Square.toArrowArrowFunctor'.obj sq :=
  Square.toArrowArrowFunctor'.map
    (show HorizontalRectangle.outerSquare (factorizationRectangle h) ⟶
      sq from
      { τ₁ := 𝟙 sq.X₁
        τ₂ := 𝟙 sq.X₂
        τ₃ := 𝟙 sq.X₃
        τ₄ := 𝟙 sq.X₄
        comm₁₂ := by
          simpa only [HorizontalRectangle.compositeSquare, Square.toArrowArrowFunctor',
            Square.fromArrowArrowFunctor', CategoryTheory.Arrow.homMk_left,
            CategoryTheory.Arrow.homMk_right, CategoryTheory.Arrow.mk_hom,
            CategoryTheory.Arrow.mk_left, CategoryTheory.Arrow.mk_right,
            Category.comp_id, Category.id_comp] using
            factorizationRectangle_top h
        comm₁₃ := by with_unfolding_all simp only [Category.comp_id, Category.id_comp]
        comm₂₄ := by with_unfolding_all simp only [Category.comp_id, Category.id_comp]
        comm₃₄ := by
          simpa only [HorizontalRectangle.compositeSquare, Square.toArrowArrowFunctor',
            Square.fromArrowArrowFunctor', CategoryTheory.Arrow.homMk_left,
            CategoryTheory.Arrow.homMk_right, CategoryTheory.Arrow.mk_hom,
            CategoryTheory.Arrow.mk_left, CategoryTheory.Arrow.mk_right,
            Category.comp_id, Category.id_comp] using
            factorizationRectangle_bottom h })

lemma weakEquivalence_factorizationRectangleCompositeMap {sq : Square C}
    (h : IsPushout sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄) :
    WeakEquivalence (factorizationRectangleCompositeMap h) := by
  rw [Projective.weakEquivalence_square_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  -- Expose the four identity components supplied by `Square.toArrowArrowFunctor'.map`.
  · change WeakEquivalence (𝟙 sq.X₁)
    infer_instance
  · change WeakEquivalence (𝟙 sq.X₂)
    infer_instance
  · change WeakEquivalence (𝟙 sq.X₃)
    infer_instance
  · change WeakEquivalence (𝟙 sq.X₄)
    infer_instance

lemma isCofibrantPushout_factorizationRectangle_left {sq : Square C}
    (h : IsPushout sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄)
    [IsCofibrant sq.X₁] [IsCofibrant sq.X₂] [Cofibration sq.f₁₃] :
    IsCofibrantPushout (leftSquare (factorizationRectangle h)) := by
  let R := factorizationRectangle h
  let hl := factorizationRectangle_left h
  have hi : Cofibration R.f₁₂ := (cofibration_iff _).2
    (cofibrationTrivialFibrationFactorization sq.f₁₂).hi
  have h₂₅ : Cofibration R.f₂₅ := by
    simpa only [R] using ((cofibration_iff _).2
      (MorphismProperty.of_isPushout hl ((cofibration_iff _).1 inferInstance)))
  have h₄₅ : Cofibration R.f₄₅ := by
    simpa only [R] using ((cofibration_iff _).2
      (MorphismProperty.of_isPushout hl.flip ((cofibration_iff _).1 hi)))
  let _ : Cofibration R.f₁₂ := hi
  let _ : Cofibration R.f₁₄ := inferInstance
  let _ : Cofibration R.f₂₅ := h₂₅
  have hZ : IsCofibrant R.X₂ := by
    with_unfolding_all exact isCofibrant_of_cofibration R.f₁₂
  have hX : IsCofibrant R.X₄ := by
    with_unfolding_all exact isCofibrant_of_cofibration R.f₁₄
  have hP : IsCofibrant R.X₅ := by
    with_unfolding_all exact isCofibrant_of_cofibration R.f₂₅
  with_unfolding_all exact
    { isPushout := hl.flip
      cofibrant₁ := (inferInstance : IsCofibrant sq.X₁)
      cofibrant₂ := hZ
      cofibrant₃ := hX
      cofibrant₄ := hP
      cofibration₁₂ := hi
      cofibration₁₃ := (inferInstance : Cofibration sq.f₁₃)
      cofibration₂₄ := h₂₅
      cofibration₃₄ := h₄₅ }

/-- The two factorization squares and their actual horizontal composite are homotopy
cocartesian. -/
theorem isHomotopyCocartesian_factorizationRectangle
    {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {sq : Square C} (h : IsPushout sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄)
    [IsCofibrant sq.X₁] [IsCofibrant sq.X₂] [Cofibration sq.f₁₃] :
    IsHomotopyCocartesian (weakEquivalences C) L LJ
      (leftSquare (factorizationRectangle h)) ∧
    IsHomotopyCocartesian (weakEquivalences C) L LJ
      (rightSquare (factorizationRectangle h)) ∧
    IsHomotopyCocartesian (weakEquivalences C) L LJ
      (compositeSquare (factorizationRectangle h)) := by
  let R := factorizationRectangle h
  have hL := (isCofibrantPushout_factorizationRectangle_left h).isHomotopyCocartesian L LJ
  have hp : WeakEquivalence R.f₂₃ := (weakEquivalence_iff _).2
    (cofibrationTrivialFibrationFactorization sq.f₁₂).hp.2
  let _ : WeakEquivalence R.f₂₃ := hp
  let _ : IsCofibrant R.X₂ :=
    (isCofibrantPushout_factorizationRectangle_left h).cofibrant₂
  let _ : Cofibration R.f₂₅ :=
    (isCofibrantPushout_factorizationRectangle_left h).cofibration₂₄
  let _ : IsCofibrant R.X₃ := by
    with_unfolding_all exact (inferInstance : IsCofibrant sq.X₂)
  have hb : WeakEquivalence R.f₅₆ := by
    with_unfolding_all exact
      weakEquivalence_of_isPushout_of_isCofibrant (factorizationRectangle_right h)
  have hR : IsHomotopyCocartesian (weakEquivalences C) L LJ (rightSquare R) := by
    with_unfolding_all exact
      isHomotopyCocartesian_of_weakEquivalence_horizontal L LJ (S := rightSquare R) hp hb
  have hc := isHomotopyCocartesian_composite_of_right L LJ R hL hR
  exact ⟨hL, hR, hc⟩

/-- Every actual pushout square of a map between cofibrant objects along a cofibration is
homotopy cocartesian, for every choice of localized categories of objects and spans. -/
theorem isHomotopyCocartesian_of_isPushout_of_isCofibrant
    {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {sq : Square C} (h : IsPushout sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄)
    [IsCofibrant sq.X₁] [IsCofibrant sq.X₂] [Cofibration sq.f₁₃] :
    IsHomotopyCocartesian (weakEquivalences C) L LJ (Square.toArrowArrowFunctor'.obj sq) := by
  have hc := (isHomotopyCocartesian_factorizationRectangle L LJ h).2.2
  exact (isHomotopyCocartesian_iff_of_weakEquivalence L LJ
    (factorizationRectangleCompositeMap h)
    (weakEquivalence_factorizationRectangleCompositeMap h)).1 hc

end Projective.CommutativeSquare

/-- A model category in which every object is cofibrant is left proper. -/
instance isLeftProper_of_forall_isCofibrant [ModelCategory C]
    [h : ∀ X : C, IsCofibrant X] : IsLeftProper C := by
  rw [isLeftProper_iff]
  intro A B X Y t l r b hpo _hl _ht
  let _ : IsCofibrant A := h A
  let _ : IsCofibrant B := h B
  exact weakEquivalence_of_isPushout_of_isCofibrant hpo

end HomotopicalAlgebra
