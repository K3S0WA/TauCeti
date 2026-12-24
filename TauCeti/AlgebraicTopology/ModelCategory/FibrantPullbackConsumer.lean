/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.FibrantPullback

/-!
# Consumers of pullbacks along fibrations

Chosen pullbacks instantiate both orientations of the two main theorems. The terminal identity
square is an explicit non-vacuity witness. An arbitrary actual pullback square also has a full
levelwise comparison to its standard fibrant-cospan resolution.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization

universe v u vD uD vDJ uDJ

namespace HomotopicalAlgebra.Projective.CommutativeSquare

variable {C : Type u} [Category.{v} C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]

/-- A chosen pullback of a weak equivalence between fibrant objects along a fibration has both
main conclusions: its first projection is a weak equivalence and its actual square is homotopy
cartesian. -/
theorem explicitPullback_weakEquivalence_and_isHomotopyCartesian [ModelCategory C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    {X B Y : C} (b : X ⟶ Y) (r : B ⟶ Y)
    [IsFibrant X] [IsFibrant Y] [WeakEquivalence b] [Fibration r] :
    WeakEquivalence (pullback.fst r b) ∧
      IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
        (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ)
        (pullbackSquare (Limits.cospan r b)) := by
  let _ : IsFibrant (pullbackSquare (Limits.cospan r b)).left.right := by
    with_unfolding_all exact (inferInstance : IsFibrant X)
  let _ : IsFibrant (pullbackSquare (Limits.cospan r b)).right.right := by
    with_unfolding_all exact (inferInstance : IsFibrant Y)
  let _ : WeakEquivalence (pullbackSquare (Limits.cospan r b)).hom.right := by
    with_unfolding_all exact (inferInstance : WeakEquivalence b)
  let _ : Fibration (pullbackSquare (Limits.cospan r b)).right.hom := by
    with_unfolding_all exact (inferInstance : Fibration r)
  have h := weakEquivalence_and_isHomotopyCartesian_of_isPullback_of_isFibrant L LJ
    (S := pullbackSquare (Limits.cospan r b)) (isPullback_pullbackSquare _)
  exact ⟨h.1, h.2⟩

/-- The other fibration-leg orientation on a chosen pullback gives the second projection and
the same actual homotopy-cartesian conclusion. -/
theorem explicitPullback_weakEquivalence_and_isHomotopyCartesian_flip [ModelCategory C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    {X B Y : C} (b : X ⟶ Y) (r : B ⟶ Y)
    [IsFibrant X] [IsFibrant Y] [WeakEquivalence b] [Fibration r] :
    WeakEquivalence (pullback.snd b r) ∧
      IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
        (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ)
        (pullbackSquare (Limits.cospan b r)) := by
  let _ : IsFibrant (pullbackSquare (Limits.cospan b r)).right.left := by
    with_unfolding_all exact (inferInstance : IsFibrant X)
  let _ : IsFibrant (pullbackSquare (Limits.cospan b r)).right.right := by
    with_unfolding_all exact (inferInstance : IsFibrant Y)
  let _ : WeakEquivalence (pullbackSquare (Limits.cospan b r)).right.hom := by
    with_unfolding_all exact (inferInstance : WeakEquivalence b)
  let _ : Fibration (pullbackSquare (Limits.cospan b r)).hom.right := by
    with_unfolding_all exact (inferInstance : Fibration r)
  have h := weakEquivalence_and_isHomotopyCartesian_of_isPullback_of_isFibrant_flip L LJ
    (S := pullbackSquare (Limits.cospan b r)) (isPullback_pullbackSquare _)
  exact ⟨h.1, h.2⟩

/-- In a right proper model category, an arbitrary chosen pullback with a fibration left leg is
homotopy cartesian, for arbitrary object and cospan localizations. -/
theorem explicitPullback_isHomotopyCartesian_of_isRightProper [ModelCategory C]
    [IsRightProper C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    {X B Y : C} (b : X ⟶ Y) (r : B ⟶ Y) [Fibration r] :
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ)
      (pullbackSquare (Limits.cospan r b)) := by
  let _ : Fibration (pullbackSquare (Limits.cospan r b)).right.hom := by
    with_unfolding_all exact (inferInstance : Fibration r)
  exact isHomotopyCartesian_of_isPullback_of_isRightProper L LJ
    (S := pullbackSquare (Limits.cospan r b)) (isPullback_pullbackSquare _)

/-- The transposed right-proper chosen-pullback consumer, with a fibration right leg. -/
theorem explicitPullback_isHomotopyCartesian_of_isRightProper_flip [ModelCategory C]
    [IsRightProper C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    {X B Y : C} (b : X ⟶ Y) (r : B ⟶ Y) [Fibration r] :
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ)
      (pullbackSquare (Limits.cospan b r)) := by
  let _ : Fibration (pullbackSquare (Limits.cospan b r)).hom.right := by
    with_unfolding_all exact (inferInstance : Fibration r)
  exact isHomotopyCartesian_of_isPullback_of_isRightProper_flip L LJ
    (S := pullbackSquare (Limits.cospan b r)) (isPullback_pullbackSquare _)

/-- The terminal identity square is a concrete witness for both fibrant-pullback conclusions. -/
theorem terminal_id_weakEquivalence_and_isHomotopyCartesian [ModelCategory C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)] :
    WeakEquivalence (𝟙 (⊤_ C)) ∧
      IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
        (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) (id (⊤_ C)) := by
  let _ : IsFibrant (⊤_ C) := by
    rw [isFibrant_iff_of_isTerminal (𝟙 (⊤_ C)) terminalIsTerminal]
    infer_instance
  let _ : IsFibrant (id (⊤_ C)).left.right := by
    with_unfolding_all exact (inferInstance : IsFibrant (⊤_ C))
  let _ : IsFibrant (id (⊤_ C)).right.right := by
    with_unfolding_all exact (inferInstance : IsFibrant (⊤_ C))
  let _ : WeakEquivalence (id (⊤_ C)).hom.right := by
    with_unfolding_all exact (inferInstance : WeakEquivalence (𝟙 (⊤_ C)))
  let _ : Fibration (id (⊤_ C)).right.hom := by
    with_unfolding_all exact (inferInstance : Fibration (𝟙 (⊤_ C)))
  exact weakEquivalence_and_isHomotopyCartesian_of_isPullback_of_isFibrant L LJ
    (S := id (⊤_ C)) IsPullback.of_id_fst

/-- The terminal identity square is also a concrete right-proper consumer. -/
theorem terminal_id_isHomotopyCartesian_of_isRightProper [ModelCategory C]
    [IsRightProper C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)] :
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) (id (⊤_ C)) := by
  let _ : Fibration (id (⊤_ C)).right.hom := by
    with_unfolding_all exact (inferInstance : Fibration (𝟙 (⊤_ C)))
  exact isHomotopyCartesian_of_isPullback_of_isRightProper L LJ
    (S := id (⊤_ C)) IsPullback.of_id_fst

/-- The standard fibrant-cospan resolution of an actual pullback square gives a full levelwise
weak-equivalence comparison and homotopy-cartesianness of the input square. -/
theorem standardResolution_weakEquivalence_and_isHomotopyCartesian [ModelCategory C]
    [IsRightProper C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    {S : CommutativeSquare C}
    (hS : IsPullback S.hom.left S.left.hom S.right.hom S.hom.right)
    [Fibration S.right.hom] :
    WeakEquivalence (pullbackSquareMap (standardFibrantCospanMap (S := S))) ∧
      IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
        (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) S := by
  exact ⟨weakEquivalence_pullbackSquareMap standardFibrantCospanMap hS
      weakEquivalence_standardFibrantCospanMap_app
      (fibration_standardFibrantCospan_inr _ _),
    isHomotopyCartesian_of_isPullback_of_isRightProper L LJ hS⟩

end HomotopicalAlgebra.Projective.CommutativeSquare
