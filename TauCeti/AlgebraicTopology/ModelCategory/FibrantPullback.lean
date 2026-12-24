/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.CofibrantPushout
public import TauCeti.AlgebraicTopology.ModelCategory.HomotopyCartesian
public import TauCeti.AlgebraicTopology.ModelCategory.LeftProperPushout

/-!
# Pullbacks along fibrations

The pullback of a weak equivalence between fibrant objects along a fibration is a weak
equivalence. The actual pullback square is homotopy cartesian, and in a right proper model
category every actual pullback square with a fibration leg is homotopy cartesian. The proofs
transport the corresponding cofibrant-pushout and left-proper-pushout results through the
genuine opposite-square characterization of homotopy-cartesian squares.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization

universe v u vD uD vDJ uDJ

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C]

private lemma isCofibrant_op_of_isFibrant [ModelCategory C] {X : C} (hX : IsFibrant X) :
    IsCofibrant (Opposite.op X) := by
  rw [isCofibrant_iff_of_isInitial (terminal.from X).op
    (initialOpOfTerminal terminalIsTerminal), cofibration_op_iff]
  exact hX

/-- In an arbitrary model category, the pullback of a weak equivalence between fibrant objects
along a fibration is a weak equivalence. -/
theorem weakEquivalence_of_isPullback_of_isFibrant [ModelCategory C]
    {X X' A B : C} {x : X ⟶ X'} {l : X ⟶ A} {r : X' ⟶ B} {b : A ⟶ B}
    (h : IsPullback x l r b) [IsFibrant A] [IsFibrant B]
    [WeakEquivalence b] [Fibration r] : WeakEquivalence x := by
  apply (weakEquivalences_op_iff x).1
  let _ : IsCofibrant (Opposite.op A) := isCofibrant_op_of_isFibrant inferInstance
  let _ : IsCofibrant (Opposite.op B) := isCofibrant_op_of_isFibrant inferInstance
  exact weakEquivalence_of_isPushout_of_isCofibrant h.op

/-- The transposed form of `weakEquivalence_of_isPullback_of_isFibrant`. -/
theorem weakEquivalence_of_isPullback_of_isFibrant_flip [ModelCategory C]
    {X X' A B : C} {x : X ⟶ X'} {l : X ⟶ A} {r : X' ⟶ B} {b : A ⟶ B}
    (h : IsPullback x l r b) [IsFibrant X'] [IsFibrant B]
    [WeakEquivalence r] [Fibration b] : WeakEquivalence l :=
  weakEquivalence_of_isPullback_of_isFibrant h.flip

namespace Projective.CommutativeSquare

variable {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]

/-- An actual pullback square with a fibration bottom leg and fibrant middle-right and terminal
objects is homotopy cartesian, for arbitrary object and cospan localizations. -/
theorem isHomotopyCartesian_of_isPullback_of_isFibrant [ModelCategory C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    {S : CommutativeSquare C}
    (hS : IsPullback S.hom.left S.left.hom S.right.hom S.hom.right)
    [IsFibrant S.left.right] [IsFibrant S.right.right] [Fibration S.right.hom] :
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) S := by
  apply (isHomotopyCartesian_op_iff (weakEquivalences Cᵒᵖ) LJ L S).2
  let _ : IsCofibrant (Square.fromArrowArrowFunctor'.obj (op S)).X₁ := by
    with_unfolding_all exact
      isCofibrant_op_of_isFibrant (show IsFibrant S.right.right from inferInstance)
  let _ : IsCofibrant (Square.fromArrowArrowFunctor'.obj (op S)).X₂ := by
    with_unfolding_all exact
      isCofibrant_op_of_isFibrant (show IsFibrant S.left.right from inferInstance)
  let _ : Cofibration (Square.fromArrowArrowFunctor'.obj (op S)).f₁₃ := by
    with_unfolding_all exact (inferInstance : Cofibration S.right.hom.op)
  exact isHomotopyCocartesian_of_isPushout_of_isCofibrant
    (sq := Square.fromArrowArrowFunctor'.obj (op S)) L LJ hS.op

/-- The pullback of a weak equivalence between fibrant objects along a fibration is a weak
equivalence, and the actual square is homotopy cartesian. -/
theorem weakEquivalence_and_isHomotopyCartesian_of_isPullback_of_isFibrant [ModelCategory C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    {S : CommutativeSquare C}
    (hS : IsPullback S.hom.left S.left.hom S.right.hom S.hom.right)
    [IsFibrant S.left.right] [IsFibrant S.right.right]
    [WeakEquivalence S.hom.right] [Fibration S.right.hom] :
    WeakEquivalence S.hom.left ∧
      IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
        (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) S :=
  ⟨weakEquivalence_of_isPullback_of_isFibrant hS,
    isHomotopyCartesian_of_isPullback_of_isFibrant L LJ hS⟩

/-- The transposed fibrant-pullback conclusion, with the weak equivalence on the bottom leg and
the fibration on the right leg. -/
theorem weakEquivalence_and_isHomotopyCartesian_of_isPullback_of_isFibrant_flip
    [ModelCategory C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    {S : CommutativeSquare C}
    (hS : IsPullback S.hom.left S.left.hom S.right.hom S.hom.right)
    [IsFibrant S.right.left] [IsFibrant S.right.right]
    [WeakEquivalence S.right.hom] [Fibration S.hom.right] :
    WeakEquivalence S.left.hom ∧
      IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
        (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) S := by
  let _ : IsFibrant (transpose S).left.right := by
    with_unfolding_all exact (inferInstance : IsFibrant S.right.left)
  let _ : IsFibrant (transpose S).right.right := by
    with_unfolding_all exact (inferInstance : IsFibrant S.right.right)
  let _ : WeakEquivalence (transpose S).hom.right := by
    with_unfolding_all exact (inferInstance : WeakEquivalence S.right.hom)
  let _ : Fibration (transpose S).right.hom := by
    with_unfolding_all exact (inferInstance : Fibration S.hom.right)
  have h := weakEquivalence_and_isHomotopyCartesian_of_isPullback_of_isFibrant
    (S := transpose S) L LJ hS.flip
  exact ⟨h.1, (isHomotopyCartesian_transpose_iff L LJ S).2 h.2⟩

/-- In a right proper model category, an actual pullback square whose bottom leg is a fibration
is homotopy cartesian, for arbitrary object and cospan localizations. -/
theorem isHomotopyCartesian_of_isPullback_of_isRightProper [ModelCategory C] [IsRightProper C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    {S : CommutativeSquare C}
    (hS : IsPullback S.hom.left S.left.hom S.right.hom S.hom.right)
    [Fibration S.right.hom] :
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) S := by
  apply (isHomotopyCartesian_op_iff (weakEquivalences Cᵒᵖ) LJ L S).2
  let _ : Cofibration (op S).hom.left := by
    with_unfolding_all exact (inferInstance : Cofibration S.right.hom.op)
  exact isHomotopyCocartesian_of_isPushout_of_isLeftProper L LJ hS.op

/-- The transposed right-proper conclusion: an actual pullback square whose right leg is a
fibration is homotopy cartesian. -/
theorem isHomotopyCartesian_of_isPullback_of_isRightProper_flip [ModelCategory C]
    [IsRightProper C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    {S : CommutativeSquare C}
    (hS : IsPullback S.hom.left S.left.hom S.right.hom S.hom.right)
    [Fibration S.hom.right] :
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) S := by
  let _ : Fibration (transpose S).right.hom := by
    with_unfolding_all exact (inferInstance : Fibration S.hom.right)
  apply (isHomotopyCartesian_transpose_iff L LJ S).2
  exact isHomotopyCartesian_of_isPullback_of_isRightProper (S := transpose S) L LJ hS.flip

end Projective.CommutativeSquare

end HomotopicalAlgebra
