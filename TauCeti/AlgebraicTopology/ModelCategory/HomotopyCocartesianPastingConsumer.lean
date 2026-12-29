/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.HomotopyCocartesianPasting

/-!
# Consumers of weak equivalences and pasting for squares

Identity squares and identity rectangles give non-vacuous consumers of both edge orientations,
both cancellation maps, the explicit rectangle projections, and both horizontal pasting directions.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization

universe v u vD uD vDJ uDJ

namespace HomotopicalAlgebra.Projective.CommutativeSquare

variable {C : Type u} [Category.{v} C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]

/-- Both horizontal identity maps are inputs to the parallel-weak-equivalence theorem. -/
theorem id_isHomotopyCocartesian_horizontal_parallel [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)] (X : C) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ (id X) := by
  apply isHomotopyCocartesian_of_weakEquivalence_horizontal L LJ
  · change WeakEquivalence (𝟙 X)
    infer_instance
  · change WeakEquivalence (𝟙 X)
    infer_instance

/-- Both vertical identity maps are inputs to the other edge orientation. -/
theorem id_isHomotopyCocartesian_vertical_parallel [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)] (X : C) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ (id X) := by
  apply isHomotopyCocartesian_of_weakEquivalence_vertical L LJ
  · change WeakEquivalence (𝟙 X)
    infer_instance
  · change WeakEquivalence (𝟙 X)
    infer_instance

/-- The top-to-bottom cancellation theorem applies to an identity square. -/
theorem id_weakEquivalence_bottom_cancellation [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)] (X : C) :
    WeakEquivalence (id X).right.hom := by
  apply weakEquivalence_bottom_of_isHomotopyCocartesian L LJ
    (id_isHomotopyCocartesian_horizontal_parallel L LJ X)
  change WeakEquivalence (𝟙 X)
  infer_instance

/-- The left-to-right cancellation theorem applies to the same explicit square. -/
theorem id_weakEquivalence_right_cancellation [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)] (X : C) :
    WeakEquivalence (id X).hom.right := by
  apply weakEquivalence_right_of_isHomotopyCocartesian L LJ
    (id_isHomotopyCocartesian_vertical_parallel L LJ X)
  change WeakEquivalence (𝟙 X)
  infer_instance

namespace HorizontalRectangle

variable {C : Type u} [Category.{v} C]

/-- The horizontal rectangle made from three identity squares. -/
def id (X : C) : HorizontalRectangle C where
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
  leftFac := by simp
  rightFac := by simp

/-- Projecting and recomposing the identity rectangle returns the identity square in all three
positions, and the two input squares have the same shared edge. -/
theorem id_rectangle_roundTrip (X : C) :
    leftSquare (id X) = CommutativeSquare.id X ∧
      rightSquare (id X) = CommutativeSquare.id X ∧
      compositeSquare (id X) = CommutativeSquare.id X ∧
      (leftSquare (id X)).hom.right = (rightSquare (id X)).hom.left :=
  ⟨rfl, rfl, by
    simp only [compositeSquare, Square.toArrowArrowFunctor', CategoryTheory.Arrow.mk_left,
      Arrow.mk_right, id, CommutativeSquare.id]
    apply CategoryTheory.Arrow.ext
    case h₁ =>
      apply (CategoryTheory.Arrow.mk_inj _ _).2
      simp
    case h₂ =>
      apply (CategoryTheory.Arrow.mk_inj _ _).2
      simp
    case h₃ =>
      apply CategoryTheory.Arrow.hom_ext <;>
        simp [CategoryTheory.Arrow.eqToHom_left, CategoryTheory.Arrow.eqToHom_right],
    rfl⟩

variable {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]

/-- Forward horizontal pasting applies to the identity rectangle. -/
theorem id_isHomotopyCocartesian_composite_of_right [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)] (X : C) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ (compositeSquare (id X)) := by
  apply isHomotopyCocartesian_composite_of_right L LJ (id X)
  · exact CommutativeSquare.id_isHomotopyCocartesian_horizontal_parallel L LJ X
  · exact CommutativeSquare.id_isHomotopyCocartesian_horizontal_parallel L LJ X

/-- Backward horizontal pasting applies to the same non-vacuous rectangle. -/
theorem id_isHomotopyCocartesian_right_of_composite [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)] (X : C) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ (rightSquare (id X)) := by
  apply isHomotopyCocartesian_right_of_composite L LJ (id X)
  · exact CommutativeSquare.id_isHomotopyCocartesian_horizontal_parallel L LJ X
  · apply isHomotopyCocartesian_of_weakEquivalence_horizontal L LJ
    · change WeakEquivalence (𝟙 X ≫ 𝟙 X)
      infer_instance
    · change WeakEquivalence (𝟙 X ≫ 𝟙 X)
      infer_instance

end HorizontalRectangle

end HomotopicalAlgebra.Projective.CommutativeSquare
