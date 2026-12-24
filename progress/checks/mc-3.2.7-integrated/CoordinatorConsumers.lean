import TauCeti.AlgebraicTopology.ModelCategory.HomotopyCartesianConsumer

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization

universe v u vD uD vDJ uDJ

namespace HomotopicalAlgebra.Projective.CommutativeSquare.CoordinatorConsumers

section

open HorizontalRectangle

variable {C : Type u} [Category.{v} C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]

/-- An identity horizontal rectangle used to exercise both dual pasting directions. -/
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

/-- Forward dual pasting on an explicit non-vacuous rectangle. -/
theorem idRectangle_composite [ModelCategory C]
    [HasLimitsOfShape WalkingCospan C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    (X : C) [IsFibrant X] :
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ)
      (compositeSquare (idRectangle X)) := by
  apply HorizontalRectangle.isHomotopyCartesian_composite_of_left L LJ
  · exact HomotopyCartesianConsumer.id_isHomotopyCartesian_of_fibrantPullback L LJ X
  · exact HomotopyCartesianConsumer.id_isHomotopyCartesian_of_fibrantPullback L LJ X

/-- Backward dual pasting on the same explicit rectangle. -/
theorem idRectangle_cancel [ModelCategory C]
    [HasLimitsOfShape WalkingCospan C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    (X : C) [IsFibrant X] :
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ)
      (leftSquare (idRectangle X)) := by
  apply HorizontalRectangle.isHomotopyCartesian_left_of_composite L LJ
  · exact HomotopyCartesianConsumer.id_isHomotopyCartesian_of_fibrantPullback L LJ X
  · exact idRectangle_composite L LJ X

/-- Opposite/unopposite rectangle transport round-trips on the explicit rectangle. -/
theorem idRectangle_op_roundTrip (X : C) :
    HorizontalRectangle.unop (HorizontalRectangle.op (idRectangle X)) = idRectangle X :=
  HorizontalRectangle.unop_op _

end

end HomotopicalAlgebra.Projective.CommutativeSquare.CoordinatorConsumers
