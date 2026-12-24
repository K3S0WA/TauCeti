/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.HomotopyCocartesianPasting

/-!
# Consumers of weak-equivalence cancellation and homotopy-cocartesian pasting

Identity squares exercise both parallel-edge orientations and both cancellation statements.
An explicit identity rectangle checks reconstruction of its left, right, and composite squares,
and both directions of the pasting equivalence. Initial-object instances supply non-vacuity in
an arbitrary model category without any additional cofibrancy assumption.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization

universe v u vD uD vDJ uDJ

namespace HomotopicalAlgebra.Projective.CommutativeSquare

variable {C : Type u} [Category.{v} C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]

/-- Ordinary-import consumer of the vertical parallel-weak-equivalence theorem. -/
theorem id_isHomotopyCocartesian_vertical_parallel [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)] (X : C) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ (id X) := by
  apply isHomotopyCocartesian_of_vertical_weakEquivalence L LJ
  · change WeakEquivalence (𝟙 X)
    infer_instance
  · change WeakEquivalence (𝟙 X)
    infer_instance

/-- Ordinary-import consumer of the horizontal parallel-weak-equivalence theorem. -/
theorem id_isHomotopyCocartesian_horizontal_parallel [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)] (X : C) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ (id X) := by
  apply isHomotopyCocartesian_of_horizontal_weakEquivalence L LJ
  · change WeakEquivalence (𝟙 X)
    infer_instance
  · change WeakEquivalence (𝟙 X)
    infer_instance

/-- Non-vacuity for both parallel-edge consumers at the initial object. -/
theorem initial_parallel_nonvacuity [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)] :
    IsHomotopyCocartesian (weakEquivalences C) L LJ (id (⊥_ C)) ∧
      IsHomotopyCocartesian (weakEquivalences C) L LJ (id (⊥_ C)) :=
  ⟨id_isHomotopyCocartesian_vertical_parallel L LJ _,
    id_isHomotopyCocartesian_horizontal_parallel L LJ _⟩

/-- Ordinary-import consumer of cancellation between the two vertical edges. -/
theorem vertical_cancellation_consumer [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : CommutativeSquare C} (hS : IsHomotopyCocartesian (weakEquivalences C) L LJ S)
    (ha : WeakEquivalence S.hom.left) : WeakEquivalence S.hom.right :=
  weakEquivalence_right_of_isHomotopyCocartesian L LJ hS ha

/-- Ordinary-import consumer of cancellation between the two horizontal edges. -/
theorem horizontal_cancellation_consumer [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : CommutativeSquare C} (hS : IsHomotopyCocartesian (weakEquivalences C) L LJ S)
    (hf : WeakEquivalence S.left.hom) : WeakEquivalence S.right.hom :=
  weakEquivalence_bottom_of_isHomotopyCocartesian L LJ hS hf

/-- Non-vacuity for both cancellation consumers at the initial identity square. -/
theorem initial_cancellation_nonvacuity [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)] :
    WeakEquivalence (id (⊥_ C)).hom.right ∧ WeakEquivalence (id (⊥_ C)).right.hom := by
  have h := id_isHomotopyCocartesian_vertical_parallel L LJ (⊥_ C)
  exact ⟨vertical_cancellation_consumer L LJ h (by
      change WeakEquivalence (𝟙 (⊥_ C)); infer_instance),
    horizontal_cancellation_consumer L LJ h (by
      change WeakEquivalence (𝟙 (⊥_ C)); infer_instance)⟩

namespace HorizontalRectangle

/-- The horizontal rectangle made from three identity squares on the same object. -/
def identity (X : C) : HorizontalRectangle C where
  X₁ := X
  X₂ := X
  X₃ := X
  X₄ := X
  X₅ := X
  X₆ := X
  f₁₂ := 𝟙 X
  f₂₃ := 𝟙 X
  f₁₄ := 𝟙 X
  f₂₅ := 𝟙 X
  f₃₆ := 𝟙 X
  f₄₅ := 𝟙 X
  f₅₆ := 𝟙 X
  fac₁ := by simp
  fac₂ := by simp

/-- The left square of the identity rectangle reconstructs the identity square. -/
@[simp] lemma identity_left (X : C) : (identity X).left = id X := rfl

/-- The right square of the identity rectangle reconstructs the identity square. -/
@[simp] lemma identity_right (X : C) : (identity X).right = id X := rfl

/-- The full identity rectangle has the four expected sides, including both composites. -/
lemma identity_paste_sides (X : C) :
    (identity X).paste.left.hom = 𝟙 X ∧ (identity X).paste.hom.left = 𝟙 X ∧
      (identity X).paste.hom.right = 𝟙 X ∧ (identity X).paste.right.hom = 𝟙 X := by
  refine ⟨?_, rfl, rfl, ?_⟩ <;> simp [identity, paste] <;> rfl

/-- Explicit round-trip and both pasting directions at the initial identity rectangle. -/
theorem initial_rectangle_roundTrip_and_pasting [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)] :
    ((identity (⊥_ C)).left = id (⊥_ C) ∧ (identity (⊥_ C)).right = id (⊥_ C)) ∧
      ((identity (⊥_ C)).paste.left.hom = 𝟙 (⊥_ C) ∧
        (identity (⊥_ C)).paste.hom.left = 𝟙 (⊥_ C) ∧
        (identity (⊥_ C)).paste.hom.right = 𝟙 (⊥_ C) ∧
        (identity (⊥_ C)).paste.right.hom = 𝟙 (⊥_ C)) ∧
    (IsHomotopyCocartesian (weakEquivalences C) L LJ (identity (⊥_ C)).paste ∧
      IsHomotopyCocartesian (weakEquivalences C) L LJ (identity (⊥_ C)).right) := by
  have hleft : IsHomotopyCocartesian (weakEquivalences C) L LJ
      (identity (⊥_ C)).left := by
    rw [identity_left]
    exact id_isHomotopyCocartesian_vertical_parallel L LJ _
  have hright : IsHomotopyCocartesian (weakEquivalences C) L LJ
      (identity (⊥_ C)).right := by
    rw [identity_right]
    exact id_isHomotopyCocartesian_horizontal_parallel L LJ _
  have hpaste := (isHomotopyCocartesian_right_iff_paste L LJ _ hleft).1 hright
  have hback := (isHomotopyCocartesian_right_iff_paste L LJ _ hleft).2 hpaste
  exact ⟨⟨identity_left _, identity_right _⟩, identity_paste_sides _, hpaste, hback⟩

end HorizontalRectangle

end HomotopicalAlgebra.Projective.CommutativeSquare
