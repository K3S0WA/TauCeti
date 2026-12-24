/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.CofibrantSpanGluing
public import TauCeti.AlgebraicTopology.ModelCategory.HomotopyCocartesianPasting
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Pullbacks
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

namespace HomotopicalAlgebra.Projective

variable {C : Type u} [Category.{v} C]

private lemma isCofibrant_op [ModelCategory C] {X : C} (hX : IsFibrant X) :
    IsCofibrant (Opposite.op X) := by
  rw [isCofibrant_iff_of_isInitial (terminal.from X).op
    (initialOpOfTerminal terminalIsTerminal), cofibration_op_iff]
  exact hX

namespace CommutativeSquare

variable {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]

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

@[simp]
lemma op_transpose (S : CommutativeSquare C) :
    op (transpose S) = transpose (op S) := by
  cases S
  rfl

/-- Homotopy-cartesianness passes to the actual transpose of a square. -/
theorem isHomotopyCartesian_transpose [ModelCategory C]
    [HasLimitsOfShape WalkingCospan C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    {S : CommutativeSquare C}
    (hS : IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) S) :
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) (transpose S) := by
  apply (isHomotopyCartesian_op_iff (weakEquivalences Cᵒᵖ) LJ L (transpose S)).2
  rw [op_transpose]
  exact isHomotopyCocartesian_transpose L LJ
    ((isHomotopyCartesian_op_iff (weakEquivalences Cᵒᵖ) LJ L S).1 hS)

/-- A square is homotopy cartesian exactly when its actual transpose is. -/
theorem isHomotopyCartesian_transpose_iff [ModelCategory C]
    [HasLimitsOfShape WalkingCospan C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    (S : CommutativeSquare C) :
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) S ↔
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) (transpose S) :=
  ⟨isHomotopyCartesian_transpose L LJ, fun h ↦ by
    simpa only [transpose_transpose] using isHomotopyCartesian_transpose L LJ h⟩

/-- A square whose horizontal maps are weak equivalences is homotopy cartesian. -/
theorem isHomotopyCartesian_of_weakEquivalence_horizontal [ModelCategory C]
    [HasLimitsOfShape WalkingCospan C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    {S : CommutativeSquare C} (h₁₂ : WeakEquivalence S.left.hom)
    (h₃₄ : WeakEquivalence S.right.hom) :
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) S := by
  apply (isHomotopyCartesian_op_iff (weakEquivalences Cᵒᵖ) LJ L S).2
  exact isHomotopyCocartesian_of_weakEquivalence_vertical L LJ
    ((weakEquivalences_op_iff _).2 h₃₄) ((weakEquivalences_op_iff _).2 h₁₂)

/-- A square whose vertical maps are weak equivalences is homotopy cartesian. -/
theorem isHomotopyCartesian_of_weakEquivalence_vertical [ModelCategory C]
    [HasLimitsOfShape WalkingCospan C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    {S : CommutativeSquare C} (h₁₃ : WeakEquivalence S.hom.left)
    (h₂₄ : WeakEquivalence S.hom.right) :
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) S := by
  apply (isHomotopyCartesian_op_iff (weakEquivalences Cᵒᵖ) LJ L S).2
  exact isHomotopyCocartesian_of_weakEquivalence_horizontal L LJ
    ((weakEquivalences_op_iff _).2 h₂₄) ((weakEquivalences_op_iff _).2 h₁₃)

/-- In a homotopy-cartesian square, weakness of the right map implies weakness of the left. -/
theorem weakEquivalence_left_of_isHomotopyCartesian [ModelCategory C]
    [HasLimitsOfShape WalkingCospan C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    {S : CommutativeSquare C}
    (hS : IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) S)
    (h₂₄ : WeakEquivalence S.hom.right) : WeakEquivalence S.hom.left := by
  apply (weakEquivalences_op_iff S.hom.left).1
  exact weakEquivalence_bottom_of_isHomotopyCocartesian L LJ
    ((isHomotopyCartesian_op_iff (weakEquivalences Cᵒᵖ) LJ L S).1 hS)
    ((weakEquivalences_op_iff _).2 h₂₄)

/-- In a homotopy-cartesian square, weakness of the bottom map implies weakness of the top. -/
theorem weakEquivalence_top_of_isHomotopyCartesian [ModelCategory C]
    [HasLimitsOfShape WalkingCospan C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    {S : CommutativeSquare C}
    (hS : IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) S)
    (h₃₄ : WeakEquivalence S.right.hom) : WeakEquivalence S.left.hom := by
  apply (weakEquivalences_op_iff S.left.hom).1
  exact weakEquivalence_right_of_isHomotopyCocartesian L LJ
    ((isHomotopyCartesian_op_iff (weakEquivalences Cᵒᵖ) LJ L S).1 hS)
    ((weakEquivalences_op_iff _).2 h₃₄)

/-- The opposite of a morphism of commutative squares. -/
def opMap {S T : CommutativeSquare C} (φ : S ⟶ T) : op T ⟶ op S :=
  Square.toArrowArrowFunctor'.map
    (Square.opFunctor.map (Quiver.Hom.op (Square.fromArrowArrowFunctor'.map φ)))

lemma weakEquivalence_opMap [ModelCategory C]
    {S T : CommutativeSquare C} (φ : S ⟶ T) (hφ : WeakEquivalence φ) :
    WeakEquivalence (opMap φ) := by
  rw [Projective.weakEquivalence_square_iff] at hφ ⊢
  exact ⟨⟨(weakEquivalences_op_iff _).2 hφ.2.2,
      (weakEquivalences_op_iff _).2 hφ.1.2⟩,
    (weakEquivalences_op_iff _).2 hφ.2.1,
    (weakEquivalences_op_iff _).2 hφ.1.1⟩

/-- Homotopy-cartesianness is invariant under a levelwise weak equivalence of squares. -/
theorem isHomotopyCartesian_iff_of_weakEquivalence [ModelCategory C]
    [HasLimitsOfShape WalkingCospan C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    {S T : CommutativeSquare C} (φ : S ⟶ T) (hφ : WeakEquivalence φ) :
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) S ↔
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) T := by
  rw [isHomotopyCartesian_op_iff (weakEquivalences Cᵒᵖ) LJ L,
    isHomotopyCartesian_op_iff (weakEquivalences Cᵒᵖ) LJ L]
  exact (isHomotopyCocartesian_iff_of_weakEquivalence L LJ (opMap φ)
    (weakEquivalence_opMap φ hφ)).symm

namespace HorizontalRectangle

/-- The opposite of a horizontal rectangle. -/
def op (R : HorizontalRectangle C) : HorizontalRectangle Cᵒᵖ where
  X₁ := Opposite.op R.X₆
  X₂ := Opposite.op R.X₅
  X₃ := Opposite.op R.X₄
  X₄ := Opposite.op R.X₃
  X₅ := Opposite.op R.X₂
  X₆ := Opposite.op R.X₁
  f₁₂ := R.f₅₆.op
  f₂₃ := R.f₄₅.op
  f₁₄ := R.f₃₆.op
  f₂₅ := R.f₂₅.op
  f₃₆ := R.f₁₄.op
  f₄₅ := R.f₂₃.op
  f₅₆ := R.f₁₂.op
  leftFac := Quiver.Hom.unop_inj R.rightFac.symm
  rightFac := Quiver.Hom.unop_inj R.leftFac.symm

/-- Unopposite a horizontal rectangle in the opposite category. -/
def unop (R : HorizontalRectangle Cᵒᵖ) : HorizontalRectangle C where
  X₁ := R.X₆.unop
  X₂ := R.X₅.unop
  X₃ := R.X₄.unop
  X₄ := R.X₃.unop
  X₅ := R.X₂.unop
  X₆ := R.X₁.unop
  f₁₂ := R.f₅₆.unop
  f₂₃ := R.f₄₅.unop
  f₁₄ := R.f₃₆.unop
  f₂₅ := R.f₂₅.unop
  f₃₆ := R.f₁₄.unop
  f₄₅ := R.f₂₃.unop
  f₅₆ := R.f₁₂.unop
  leftFac := Quiver.Hom.op_inj R.rightFac.symm
  rightFac := Quiver.Hom.op_inj R.leftFac.symm

@[simp]
lemma unop_op (R : HorizontalRectangle C) : unop (op R) = R := by
  cases R
  rfl

@[simp]
lemma op_unop (R : HorizontalRectangle Cᵒᵖ) : op (unop R) = R := by
  cases R
  rfl

lemma leftSquare_op (R : HorizontalRectangle C) :
    leftSquare (op R) = transpose (CommutativeSquare.op (rightSquare R)) := by
  cases R
  rfl

lemma rightSquare_op (R : HorizontalRectangle C) :
    rightSquare (op R) = transpose (CommutativeSquare.op (leftSquare R)) := by
  cases R
  rfl

lemma compositeSquare_op (R : HorizontalRectangle C) :
    compositeSquare (op R) = transpose (CommutativeSquare.op (compositeSquare R)) := by
  cases R
  rfl

lemma leftSquare_unop (R : HorizontalRectangle Cᵒᵖ) :
    leftSquare (unop R) = transpose (CommutativeSquare.unop (rightSquare R)) := by
  cases R
  rfl

lemma rightSquare_unop (R : HorizontalRectangle Cᵒᵖ) :
    rightSquare (unop R) = transpose (CommutativeSquare.unop (leftSquare R)) := by
  cases R
  rfl

lemma compositeSquare_unop (R : HorizontalRectangle Cᵒᵖ) :
    compositeSquare (unop R) = transpose (CommutativeSquare.unop (compositeSquare R)) := by
  cases R
  rfl

/-- With the right square, which contains the terminal corner, homotopy cartesian,
the left square is homotopy cartesian exactly when the actual composite rectangle is. -/
theorem isHomotopyCartesian_left_iff_composite [ModelCategory C]
    [HasLimitsOfShape WalkingCospan C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    (R : HorizontalRectangle C)
    (hR : IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) (rightSquare R)) :
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) (leftSquare R) ↔
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) (compositeSquare R) := by
  have hR' : IsHomotopyCocartesian (weakEquivalences Cᵒᵖ) L LJ
      (leftSquare (op R)) := by
    rw [leftSquare_op]
    exact isHomotopyCocartesian_transpose L LJ
      ((isHomotopyCartesian_op_iff (weakEquivalences Cᵒᵖ) LJ L (rightSquare R)).1 hR)
  have h := isHomotopyCocartesian_right_iff_composite L LJ (op R) hR'
  rw [rightSquare_op, compositeSquare_op,
    ← isHomotopyCocartesian_transpose_iff L LJ (CommutativeSquare.op (leftSquare R)),
    ← isHomotopyCocartesian_transpose_iff L LJ (CommutativeSquare.op (compositeSquare R))] at h
  rw [isHomotopyCartesian_op_iff (weakEquivalences Cᵒᵖ) LJ L,
    isHomotopyCartesian_op_iff (weakEquivalences Cᵒᵖ) LJ L]
  exact h

/-- Pasting homotopy-cartesian squares horizontally. -/
theorem isHomotopyCartesian_composite_of_left [ModelCategory C]
    [HasLimitsOfShape WalkingCospan C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    (R : HorizontalRectangle C)
    (hR : IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) (rightSquare R))
    (hL : IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) (leftSquare R)) :
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) (compositeSquare R) :=
  (isHomotopyCartesian_left_iff_composite L LJ R hR).1 hL

/-- Cancelling the terminal-corner square in horizontal pasting. -/
theorem isHomotopyCartesian_left_of_composite [ModelCategory C]
    [HasLimitsOfShape WalkingCospan C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    (R : HorizontalRectangle C)
    (hR : IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) (rightSquare R))
    (hC : IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) (compositeSquare R)) :
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) (leftSquare R) :=
  (isHomotopyCartesian_left_iff_composite L LJ R hR).2 hC

end HorizontalRectangle

end CommutativeSquare

/-- The span in the opposite category associated to a cospan. -/
abbrev cospanOp (S : WalkingCospan ⥤ C) : WalkingSpan ⥤ Cᵒᵖ :=
  walkingCospanOpEquiv.inverse ⋙ S.op

/-- The map of opposite spans induced by a map of cospans. -/
abbrev cospanOpMap {S T : WalkingCospan ⥤ C} (φ : S ⟶ T) :
    cospanOp T ⟶ cospanOp S :=
  Functor.whiskerLeft walkingCospanOpEquiv.inverse (NatTrans.op φ)


/-- The cospan recovered from a span in the opposite category. -/
abbrev cospanUnop (S : WalkingSpan ⥤ Cᵒᵖ) : WalkingCospan ⥤ C :=
  walkingSpanOpEquiv.inverse ⋙ S.leftOp

/-- The map of unopposed cospans induced by a map of opposite spans. -/
abbrev cospanUnopMap {S T : WalkingSpan ⥤ Cᵒᵖ} (φ : S ⟶ T) :
    cospanUnop T ⟶ cospanUnop S :=
  Functor.whiskerLeft walkingSpanOpEquiv.inverse (NatTrans.leftOp φ)

/-- The opposite-span form of fibrant-cospan gluing. -/
theorem weakEquivalence_colim_map_cospanOp [ModelCategory C]
    [HasLimitsOfShape WalkingCospan C] {S T : WalkingCospan ⥤ C} (φ : S ⟶ T)
    (hS₀ : IsFibrant (S.obj WalkingCospan.one))
    (hSₗ : IsFibrant (S.obj WalkingCospan.left))
    (hSᵣ : IsFibrant (S.obj WalkingCospan.right))
    (hSinl : Fibration (S.map WalkingCospan.Hom.inl))
    (hSinr : Fibration (S.map WalkingCospan.Hom.inr))
    (hT₀ : IsFibrant (T.obj WalkingCospan.one))
    (hTₗ : IsFibrant (T.obj WalkingCospan.left))
    (hTᵣ : IsFibrant (T.obj WalkingCospan.right))
    (hTinl : Fibration (T.map WalkingCospan.Hom.inl))
    (hTinr : Fibration (T.map WalkingCospan.Hom.inr))
    (hφ₀ : WeakEquivalence (φ.app WalkingCospan.one))
    (hφₗ : WeakEquivalence (φ.app WalkingCospan.left))
    (hφᵣ : WeakEquivalence (φ.app WalkingCospan.right)) :
    WeakEquivalence (colim.map (cospanOpMap φ)) := by
  refine weakEquivalence_colim_map_of_cofibrant_span (cospanOpMap φ)
    (isCofibrant_op hT₀) (isCofibrant_op hTₗ) (isCofibrant_op hTᵣ)
    ((cofibration_op_iff _).2 hTinl) ((cofibration_op_iff _).2 hTinr)
    (isCofibrant_op hS₀) (isCofibrant_op hSₗ) (isCofibrant_op hSᵣ)
    ((cofibration_op_iff _).2 hSinl) ((cofibration_op_iff _).2 hSinr)
    ((weakEquivalences_op_iff _).2 hφ₀) ((weakEquivalences_op_iff _).2 hφₗ)
    ((weakEquivalences_op_iff _).2 hφᵣ)

lemma colim_map_op_lim_map [HasLimitsOfShape WalkingCospan C]
    [HasColimitsOfShape WalkingCospanᵒᵖ Cᵒᵖ]
    {S T : WalkingCospan ⥤ C} (φ : S ⟶ T) :
    colim.map (NatTrans.op φ) ≫ (colimitOpIsoOpLimit S).hom =
      (colimitOpIsoOpLimit T).hom ≫ (lim.map φ).op := by
  apply colimit.hom_ext
  intro j
  simp only [Functor.op_obj, colim_obj, colim_map, ι_colimMap_assoc, NatTrans.op_app,
    ι_comp_colimitOpIsoOpLimit_hom, lim_obj, lim_map,
    ι_comp_colimitOpIsoOpLimit_hom_assoc]
  rw [← op_comp, ← op_comp, limMap_π]

/-- The actual induced limit map is identified with the opposite-span colimit map. -/
lemma weakEquivalence_lim_map_of_colim_map_cospanOp [ModelCategory C]
    [HasLimitsOfShape WalkingCospan C] {S T : WalkingCospan ⥤ C} (φ : S ⟶ T)
    (h : WeakEquivalence (colim.map (cospanOpMap φ))) :
    WeakEquivalence (lim.map φ) := by
  apply (weakEquivalences_op_iff (lim.map φ)).1
  let _ : HasColimitsOfShape WalkingCospanᵒᵖ Cᵒᵖ :=
    hasColimitsOfShape_of_equivalence walkingCospanOpEquiv.symm
  let eT := asIso (colimit.pre T.op walkingCospanOpEquiv.inverse) ≪≫
    colimitOpIsoOpLimit T
  let eS := asIso (colimit.pre S.op walkingCospanOpEquiv.inverse) ≪≫
    colimitOpIsoOpLimit S
  have he : colim.map (cospanOpMap φ) ≫ eS.hom = eT.hom ≫ (lim.map φ).op := by
    dsimp [eT, eS]
    simp only [Category.assoc]
    rw [← Category.assoc, colimMap_eq]
    rw [← colimit.pre_map (NatTrans.op φ) walkingCospanOpEquiv.inverse]
    rw [Category.assoc, colim_map_op_lim_map, limMap_eq]
  have hi : weakEquivalences Cᵒᵖ (colim.map (cospanOpMap φ)) ↔
      weakEquivalences Cᵒᵖ (lim.map φ).op :=
    (weakEquivalences Cᵒᵖ).arrow_mk_iso_iff (CategoryTheory.Arrow.isoMk eT eS he.symm)
  exact (weakEquivalence_iff _).2 (hi.1 ((weakEquivalence_iff _).1 h))

/-- **Gluing lemma for fibrant cospans**, ModelCategories §3.2.7.

If all three objects in each cospan are fibrant, both legs in each cospan are fibrations, and
all three components of a map of cospans are weak equivalences, then the actual induced limit
morphism `lim.map` is a weak equivalence. -/
theorem weakEquivalence_lim_map_of_fibrant_cospan [ModelCategory C]
    [HasLimitsOfShape WalkingCospan C] {S T : WalkingCospan ⥤ C} (φ : S ⟶ T)
    (hS₀ : IsFibrant (S.obj WalkingCospan.one))
    (hSₗ : IsFibrant (S.obj WalkingCospan.left))
    (hSᵣ : IsFibrant (S.obj WalkingCospan.right))
    (hSinl : Fibration (S.map WalkingCospan.Hom.inl))
    (hSinr : Fibration (S.map WalkingCospan.Hom.inr))
    (hT₀ : IsFibrant (T.obj WalkingCospan.one))
    (hTₗ : IsFibrant (T.obj WalkingCospan.left))
    (hTᵣ : IsFibrant (T.obj WalkingCospan.right))
    (hTinl : Fibration (T.map WalkingCospan.Hom.inl))
    (hTinr : Fibration (T.map WalkingCospan.Hom.inr))
    (hφ₀ : WeakEquivalence (φ.app WalkingCospan.one))
    (hφₗ : WeakEquivalence (φ.app WalkingCospan.left))
    (hφᵣ : WeakEquivalence (φ.app WalkingCospan.right)) :
    WeakEquivalence (lim.map φ) :=
  weakEquivalence_lim_map_of_colim_map_cospanOp φ
    (weakEquivalence_colim_map_cospanOp φ hS₀ hSₗ hSᵣ hSinl hSinr
      hT₀ hTₗ hTᵣ hTinl hTinr hφ₀ hφₗ hφᵣ)

end HomotopicalAlgebra.Projective
