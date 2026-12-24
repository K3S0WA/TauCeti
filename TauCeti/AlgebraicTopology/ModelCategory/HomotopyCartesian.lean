/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.HomotopyCocartesianPasting
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite

/-!
# Homotopy-cartesian pullback squares

This file proves the pullback clauses of ModelCategories §3.2.7 by transporting the accepted
homotopy-cocartesian results across the genuine opposite-square equivalence. In particular,
homotopy cartesianness is always the notion defined by the left-opposite cone.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization

universe v u vD uD vDJ uDJ

namespace HomotopicalAlgebra.Projective.CommutativeSquare

variable {C : Type u} [Category.{v} C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]

/-- A pullback square whose sides are fibrations between fibrant objects. -/
structure IsFibrantPullback (S : CommutativeSquare C) [ModelCategory C] : Prop where
  isPullback : IsPullback S.hom.left S.left.hom S.right.hom S.hom.right
  fibrant₁ : IsFibrant S.left.left
  fibrant₂ : IsFibrant S.left.right
  fibrant₃ : IsFibrant S.right.left
  fibrant₄ : IsFibrant S.right.right
  fibration₁₂ : Fibration S.left.hom
  fibration₁₃ : Fibration S.hom.left
  fibration₂₄ : Fibration S.hom.right
  fibration₃₄ : Fibration S.right.hom

private lemma isCofibrant_op [ModelCategory C] {X : C} (hX : IsFibrant X) :
    IsCofibrant (Opposite.op X) := by
  rw [isCofibrant_iff_of_isInitial (terminal.from X).op
    (initialOpOfTerminal terminalIsTerminal), cofibration_op_iff]
  exact hX

/-- The opposite of a fibrant pullback square is a cofibrant pushout square. -/
lemma IsFibrantPullback.op [ModelCategory C] {S : CommutativeSquare C}
    (h : IsFibrantPullback S) : IsCofibrantPushout (CommutativeSquare.op S) := by
  exact
    { isPushout := h.isPullback.op.flip
      cofibrant₁ := isCofibrant_op h.fibrant₄
      cofibrant₂ := isCofibrant_op h.fibrant₂
      cofibrant₃ := isCofibrant_op h.fibrant₃
      cofibrant₄ := isCofibrant_op h.fibrant₁
      cofibration₁₂ := (cofibration_op_iff _).2 h.fibration₂₄
      cofibration₁₃ := (cofibration_op_iff _).2 h.fibration₃₄
      cofibration₂₄ := (cofibration_op_iff _).2 h.fibration₁₂
      cofibration₃₄ := (cofibration_op_iff _).2 h.fibration₁₃ }

/-- A pullback square with fibration sides between fibrant objects is homotopy cartesian. -/
theorem IsFibrantPullback.isHomotopyCartesian [ModelCategory C]
    [HasLimitsOfShape WalkingCospan C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    {S : CommutativeSquare C} (h : IsFibrantPullback S) :
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) S := by
  apply (isHomotopyCartesian_op_iff (weakEquivalences Cᵒᵖ) LJ L S).2
  exact h.op.isHomotopyCocartesian L LJ

end HomotopicalAlgebra.Projective.CommutativeSquare
