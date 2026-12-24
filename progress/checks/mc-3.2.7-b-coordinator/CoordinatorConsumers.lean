import TauCeti.AlgebraicTopology.ModelCategory.HomotopyCartesianConsumer

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization

universe v u vD uD vDJ uDJ

namespace HomotopicalAlgebra.Projective.CommutativeSquare.CoordinatorConsumers

section

open HorizontalRectangle

variable {C : Type u} [Category.{v} C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]

/-- An identity horizontal rectangle used to exercise both direct pasting directions. -/
def idRectangle (X : C) : HorizontalRectangle C where
  X₁ := X
  X₂ := X
  X₃ := X
  X₄ := X
  X₅ := X
  X₆ := X
  f₁₂ := 𝟙 _
  f₂₃ := 𝟙 _
  f₁₄ := 𝟙 _
  f₂₅ := 𝟙 _
  f₃₆ := 𝟙 _
  f₄₅ := 𝟙 _
  f₅₆ := 𝟙 _
  leftFac := by simp
  rightFac := by simp

/-- Forward direct pasting on an explicit non-vacuous rectangle. -/
theorem idRectangle_composite [ModelCategory C]
    [HasLimitsOfShape WalkingSpanᵒᵖ C] [HasColimitsOfShape WalkingSpan Cᵒᵖ]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpanᵒᵖ ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpanᵒᵖ)]
    (X : C) [IsFibrant X] :
    IsHomotopyCartesian (weakEquivalences C) L LJ (compositeSquare (idRectangle X)) := by
  apply HorizontalRectangle.isHomotopyCartesian_composite_of_left L LJ
  · exact (id_isFibrantPullback X).isHomotopyCartesian L LJ
  · exact (id_isFibrantPullback X).isHomotopyCartesian L LJ

/-- Backward direct pasting on the same explicit rectangle. -/
theorem idRectangle_cancel [ModelCategory C]
    [HasLimitsOfShape WalkingSpanᵒᵖ C] [HasColimitsOfShape WalkingSpan Cᵒᵖ]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpanᵒᵖ ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpanᵒᵖ)]
    (X : C) [IsFibrant X] :
    IsHomotopyCartesian (weakEquivalences C) L LJ (leftSquare (idRectangle X)) := by
  apply HorizontalRectangle.isHomotopyCartesian_left_of_composite L LJ
  · exact (id_isFibrantPullback X).isHomotopyCartesian L LJ
  · exact idRectangle_composite L LJ X

end

end HomotopicalAlgebra.Projective.CommutativeSquare.CoordinatorConsumers
