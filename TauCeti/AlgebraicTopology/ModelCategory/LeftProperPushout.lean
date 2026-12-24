/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.HomotopyCocartesianPasting
public import TauCeti.AlgebraicTopology.ModelCategory.Proper

/-!
# Left proper pushouts by factorization and pasting

An actual pushout square with a cofibration left leg is homotopy cocartesian in a left proper
model category. The proof factors the other span map as a cofibration followed by a trivial
fibration. Left properness gives the second square weak-equivalence horizontal maps, and actual
rectangle pasting and levelwise invariance identify the original square.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization

universe v u vD uD vDJ uDJ

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C]

/-- A factorization as a cofibration followed by a trivial fibration. -/
noncomputable abbrev leftProperFactorizationData [ModelCategory C]
    {X Y : C} (x : X ⟶ Y) :=
  MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C) x

namespace Projective.CommutativeSquare

open HorizontalRectangle

variable [ModelCategory C]

/-- The horizontal rectangle obtained by factoring the top map of an actual pushout square and
pushing out the cofibration part. -/
noncomputable abbrev leftProperFactorizationRectangle {sq : Square C}
    (h : IsPushout sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄) :
    HorizontalRectangle C := by
  let d := leftProperFactorizationData sq.f₁₂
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

lemma leftProperFactorizationRectangle_top {sq : Square C}
    (h : IsPushout sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄) :
    (leftProperFactorizationRectangle h).f₁₂ ≫
      (leftProperFactorizationRectangle h).f₂₃ = sq.f₁₂ := by
  with_unfolding_all exact (leftProperFactorizationData sq.f₁₂).fac

lemma leftProperFactorizationRectangle_bottom {sq : Square C}
    (h : IsPushout sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄) :
    (leftProperFactorizationRectangle h).f₄₅ ≫
      (leftProperFactorizationRectangle h).f₅₆ = sq.f₃₄ := by
  with_unfolding_all exact (IsPushout.of_hasPushout
    (leftProperFactorizationData sq.f₁₂).i sq.f₁₃).inr_desc _ _ _

lemma leftProperFactorizationRectangle_left {sq : Square C}
    (h : IsPushout sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄) :
    IsPushout (leftProperFactorizationRectangle h).f₁₂
      (leftProperFactorizationRectangle h).f₁₄
      (leftProperFactorizationRectangle h).f₂₅
      (leftProperFactorizationRectangle h).f₄₅ := by
  with_unfolding_all exact IsPushout.of_hasPushout _ _

lemma leftProperFactorizationRectangle_right {sq : Square C}
    (h : IsPushout sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄) :
    IsPushout (leftProperFactorizationRectangle h).f₂₃
      (leftProperFactorizationRectangle h).f₂₅
      (leftProperFactorizationRectangle h).f₃₆
      (leftProperFactorizationRectangle h).f₅₆ := by
  let R := leftProperFactorizationRectangle h
  have ho : IsPushout (R.f₁₂ ≫ R.f₂₃) R.f₁₄ R.f₃₆ (R.f₄₅ ≫ R.f₅₆) := by
    rw [leftProperFactorizationRectangle_top, leftProperFactorizationRectangle_bottom]
    exact h
  exact ho.of_left R.rightFac (leftProperFactorizationRectangle_left h)

/-- The identity-component comparison from the pasted factorization rectangle to the original
square. -/
noncomputable abbrev leftProperFactorizationCompositeMap {sq : Square C}
    (h : IsPushout sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄) :
    compositeSquare (leftProperFactorizationRectangle h) ⟶
      Square.toArrowArrowFunctor'.obj sq :=
  Square.toArrowArrowFunctor'.map
    (show HorizontalRectangle.outerSquare (leftProperFactorizationRectangle h) ⟶ sq from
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
            leftProperFactorizationRectangle_top h
        comm₁₃ := by with_unfolding_all simp only [Category.comp_id, Category.id_comp]
        comm₂₄ := by with_unfolding_all simp only [Category.comp_id, Category.id_comp]
        comm₃₄ := by
          simpa only [HorizontalRectangle.compositeSquare, Square.toArrowArrowFunctor',
            Square.fromArrowArrowFunctor', CategoryTheory.Arrow.homMk_left,
            CategoryTheory.Arrow.homMk_right, CategoryTheory.Arrow.mk_hom,
            CategoryTheory.Arrow.mk_left, CategoryTheory.Arrow.mk_right,
            Category.comp_id, Category.id_comp] using
            leftProperFactorizationRectangle_bottom h })

lemma weakEquivalence_leftProperFactorizationCompositeMap {sq : Square C}
    (h : IsPushout sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄) :
    WeakEquivalence (leftProperFactorizationCompositeMap h) := by
  rw [Projective.weakEquivalence_square_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · change WeakEquivalence (𝟙 sq.X₁)
    infer_instance
  · change WeakEquivalence (𝟙 sq.X₂)
    infer_instance
  · change WeakEquivalence (𝟙 sq.X₃)
    infer_instance
  · change WeakEquivalence (𝟙 sq.X₄)
    infer_instance

/-- Left properness makes the right factorization square homotopy cocartesian; the remaining
hypothesis is exactly the two-cofibration left square. -/
theorem isHomotopyCocartesian_leftProperFactorization_of_left
    {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]
    [IsLeftProper C] [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {sq : Square C} (h : IsPushout sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄)
    [Cofibration sq.f₁₃]
    (hL : IsHomotopyCocartesian (weakEquivalences C) L LJ
      (leftSquare (leftProperFactorizationRectangle h))) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ
      (rightSquare (leftProperFactorizationRectangle h)) ∧
    IsHomotopyCocartesian (weakEquivalences C) L LJ
      (compositeSquare (leftProperFactorizationRectangle h)) := by
  let R := leftProperFactorizationRectangle h
  have hp : WeakEquivalence R.f₂₃ := (weakEquivalence_iff _).2
    (leftProperFactorizationData sq.f₁₂).hp.2
  have h₂₅ : Cofibration R.f₂₅ := (cofibration_iff _).2
    (MorphismProperty.of_isPushout (leftProperFactorizationRectangle_left h)
      ((cofibration_iff _).1 inferInstance))
  let _ : WeakEquivalence R.f₂₃ := hp
  let _ : Cofibration R.f₂₅ := h₂₅
  have hb : WeakEquivalence R.f₅₆ :=
    IsLeftProper.weakEquivalence_of_isPushout (leftProperFactorizationRectangle_right h)
  have hR : IsHomotopyCocartesian (weakEquivalences C) L LJ (rightSquare R) := by
    with_unfolding_all exact
      isHomotopyCocartesian_of_weakEquivalence_horizontal L LJ (S := rightSquare R) hp hb
  exact ⟨hR, isHomotopyCocartesian_composite_of_right L LJ R hL hR⟩

end Projective.CommutativeSquare
end HomotopicalAlgebra
