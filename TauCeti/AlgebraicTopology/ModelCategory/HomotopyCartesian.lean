/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.DerivedLimits
public import TauCeti.AlgebraicTopology.ModelCategory.HomotopySquare
public import TauCeti.AlgebraicTopology.ModelCategory.Injective.Cospan

import all TauCeti.AlgebraicTopology.ModelCategory.HomotopySquare

/-!
# Homotopy-cartesian pullback squares

The actual cone of a commutative square is identified with its pullback cone. A pullback square
whose four objects are fibrant and whose four sides are fibrations is therefore homotopy
cartesian, by the direct derived-limit criterion for a fibrant cospan.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization

universe v u vD uD vDJ uDJ

namespace HomotopicalAlgebra.Projective.CommutativeSquare

variable {C : Type u} [Category.{v} C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]

/-- The cospan formed by the three noninitial corners of a commutative square. -/
abbrev cospan (S : CommutativeSquare C) : WalkingSpanᵒᵖ ⥤ C :=
  (span (op S)).leftOp

/-- The actual cone of a commutative square on its noninitial cospan. -/
abbrev pullbackCone (S : CommutativeSquare C) : Cone (cospan S) :=
  spanCone S

/-- A square is a pullback exactly when its actual left-opposite cone is limiting. -/
def isLimit_spanCone_of_isPullback {S : CommutativeSquare C}
    (h : IsPullback S.left.hom S.hom.left S.hom.right S.right.hom) :
    IsLimit (spanCone S) := by
  exact isLimitConeLeftOpOfCocone (span (op S)) h.op.isColimit

private lemma isCofibrant_of_iso [ModelCategory C] {X Y : C} (e : X ≅ Y)
    (hY : IsCofibrant Y) : IsCofibrant X := by
  rw [isCofibrant_iff] at hY ⊢
  let _ : Cofibration (initial.to Y) := hY
  rw [show initial.to X = initial.to Y ≫ e.inv from by simp]
  infer_instance

/-- A pullback square whose sides are fibrations between fibrant objects. -/
structure IsFibrantPullback (S : CommutativeSquare C) [ModelCategory C] : Prop where
  isPullback : IsPullback S.left.hom S.hom.left S.hom.right S.right.hom
  fibrant₁ : IsFibrant S.left.left
  fibrant₂ : IsFibrant S.left.right
  fibrant₃ : IsFibrant S.right.left
  fibrant₄ : IsFibrant S.right.right
  fibration₁₂ : Fibration S.left.hom
  fibration₁₃ : Fibration S.hom.left
  fibration₂₄ : Fibration S.hom.right
  fibration₃₄ : Fibration S.right.hom

lemma IsFibrantPullback.isFibrant_cospan [ModelCategory C] {S : CommutativeSquare C}
    (h : IsFibrantPullback S) : IsFibrant (cospan S) := by
  let _ : ModelCategory (WalkingSpanᵒᵖ ⥤ C) := Injective.ModelCategory.cospan
  apply (Injective.isFibrant_cospan_iff_rightOp (cospan S)).2
  apply isCofibrant_of_iso (Functor.leftOpRightOpIso (span (op S)))
  rw [Projective.isCofibrant_span_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (Injective.isCofibrant_op_iff_isFibrant_unop).2 h.fibrant₄
  · exact (Injective.isCofibrant_op_iff_isFibrant_unop).2 h.fibrant₃
  · exact (Injective.isCofibrant_op_iff_isFibrant_unop).2 h.fibrant₂
  · exact (cofibration_op_iff _).2 h.fibration₃₄
  · exact (cofibration_op_iff _).2 h.fibration₂₄

/-- A pullback square with fibrant corners and fibration sides is homotopy cartesian. -/
theorem IsFibrantPullback.isHomotopyCartesian [ModelCategory C]
    [HasLimitsOfShape WalkingSpanᵒᵖ C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpanᵒᵖ ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpanᵒᵖ)]
    {S : CommutativeSquare C} (h : IsFibrantPullback S) :
    IsHomotopyCartesian (weakEquivalences C) L LJ S := by
  let _ : ModelCategory (WalkingSpanᵒᵖ ⥤ C) := Injective.ModelCategory.cospan
  let _ : (constLimAdj (J := WalkingSpanᵒᵖ) (C := C)).IsQuillen :=
    Injective.limitConstAdjIsQuillen
  unfold IsHomotopyCartesian
  exact Quillen.isHomotopyLimitCone_of_isLimit L LJ Injective.weakEquivalences_cospan_def
    h.isFibrant_cospan (spanCone S) (isLimit_spanCone_of_isPullback h.isPullback)

end HomotopicalAlgebra.Projective.CommutativeSquare
