/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.FibrantPullback

/-!
# Consumers of pullbacks along fibrations

Chosen pullbacks of arbitrary cospan maps with either fibration leg are homotopy cartesian in a
right proper model category. With a weak equivalence between fibrant objects, the pulled-back map
is also a weak equivalence in every model category. The terminal identity square is an explicit
non-vacuity witness.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization

universe v u vD uD vDJ uDJ

namespace HomotopicalAlgebra.Projective.FibrantPullbackConsumer

open CommutativeSquare

variable {C : Type u} [Category.{v} C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]

/-- The chosen pullback square of an arbitrary cospan. -/
noncomputable abbrev explicitPullbackSquare [HasLimitsOfShape WalkingCospan C]
    {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) : CommutativeSquare C :=
  Square.toArrowArrowFunctor'.obj
    { X₁ := pullback f g
      X₂ := X
      X₃ := Y
      X₄ := Z
      f₁₂ := pullback.fst f g
      f₁₃ := pullback.snd f g
      f₂₄ := f
      f₃₄ := g
      fac := pullback.condition }

/-- The chosen pullback square has its defining actual pullback witness. -/
theorem isPullback_explicitPullbackSquare [HasLimitsOfShape WalkingCospan C]
    {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback (explicitPullbackSquare f g).hom.left (explicitPullbackSquare f g).left.hom
      (explicitPullbackSquare f g).right.hom (explicitPullbackSquare f g).hom.right := by
  with_unfolding_all exact (IsPullback.of_hasPullback f g).flip

/-- The chosen pullback of a weak equivalence between fibrant objects along the second cospan
leg, assumed to be a fibration, is a weak equivalence and its actual square is homotopy
cartesian. -/
theorem explicitPullback_weakEquivalence_and_isHomotopyCartesian [ModelCategory C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsFibrant X] [IsFibrant Z] [WeakEquivalence f] [Fibration g] :
    WeakEquivalence (pullback.snd f g) ∧
      IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
        (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) (explicitPullbackSquare f g) := by
  let _ : IsFibrant (explicitPullbackSquare f g).left.right := by
    with_unfolding_all exact (inferInstance : IsFibrant X)
  let _ : IsFibrant (explicitPullbackSquare f g).right.right := by
    with_unfolding_all exact (inferInstance : IsFibrant Z)
  let _ : WeakEquivalence (explicitPullbackSquare f g).hom.right := by
    with_unfolding_all exact (inferInstance : WeakEquivalence f)
  let _ : Fibration (explicitPullbackSquare f g).right.hom := by
    with_unfolding_all exact (inferInstance : Fibration g)
  have h := weakEquivalence_and_isHomotopyCartesian_of_isPullback_of_isFibrant
    (S := explicitPullbackSquare f g) L LJ (isPullback_explicitPullbackSquare f g)
  with_unfolding_all exact h

/-- The other-leg chosen-pullback consumer: the first cospan leg is the fibration and the second
is a weak equivalence between fibrant objects. -/
theorem explicitPullback_weakEquivalence_and_isHomotopyCartesian_flip [ModelCategory C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsFibrant Y] [IsFibrant Z] [WeakEquivalence g] [Fibration f] :
    WeakEquivalence (pullback.fst f g) ∧
      IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
        (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) (explicitPullbackSquare f g) := by
  let _ : IsFibrant (explicitPullbackSquare f g).right.left := by
    with_unfolding_all exact (inferInstance : IsFibrant Y)
  let _ : IsFibrant (explicitPullbackSquare f g).right.right := by
    with_unfolding_all exact (inferInstance : IsFibrant Z)
  let _ : WeakEquivalence (explicitPullbackSquare f g).right.hom := by
    with_unfolding_all exact (inferInstance : WeakEquivalence g)
  let _ : Fibration (explicitPullbackSquare f g).hom.right := by
    with_unfolding_all exact (inferInstance : Fibration f)
  have h := weakEquivalence_and_isHomotopyCartesian_of_isPullback_of_isFibrant_flip
    (S := explicitPullbackSquare f g) L LJ (isPullback_explicitPullbackSquare f g)
  with_unfolding_all exact h

/-- In a right proper model category, a chosen pullback with fibration second leg is homotopy
cartesian. -/
theorem explicitPullback_isHomotopyCartesian_of_isRightProper [ModelCategory C] [IsRightProper C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) [Fibration g] :
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) (explicitPullbackSquare f g) := by
  let _ : Fibration (explicitPullbackSquare f g).right.hom := by
    with_unfolding_all exact (inferInstance : Fibration g)
  exact isHomotopyCartesian_of_isPullback_of_isRightProper L LJ
    (isPullback_explicitPullbackSquare f g)

/-- In a right proper model category, a chosen pullback with fibration first leg is homotopy
cartesian. -/
theorem explicitPullback_isHomotopyCartesian_of_isRightProper_flip [ModelCategory C]
    [IsRightProper C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)]
    {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) [Fibration f] :
    IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
      (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ) (explicitPullbackSquare f g) := by
  let _ : Fibration (explicitPullbackSquare f g).hom.right := by
    with_unfolding_all exact (inferInstance : Fibration f)
  exact isHomotopyCartesian_of_isPullback_of_isRightProper_flip L LJ
    (isPullback_explicitPullbackSquare f g)

/-- The terminal identity square is an explicit fibrant-pullback witness: its pulled-back
identity is a weak equivalence and the actual square is homotopy cartesian. -/
theorem terminal_id_weakEquivalence_and_isHomotopyCartesian [ModelCategory C]
    (L : Cᵒᵖ ⥤ D) [L.IsLocalization (weakEquivalences Cᵒᵖ)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan)] :
    WeakEquivalence (CommutativeSquare.id (⊤_ C)).hom.left ∧
      IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop L.rightOp
        (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ) LJ)
        (CommutativeSquare.id (⊤_ C)) := by
  have hT : IsFibrant (⊤_ C) := by
    rw [isFibrant_iff_of_isTerminal (𝟙 (⊤_ C)) terminalIsTerminal]
    infer_instance
  let _ : IsFibrant (CommutativeSquare.id (⊤_ C)).left.right := by
    with_unfolding_all exact hT
  let _ : IsFibrant (CommutativeSquare.id (⊤_ C)).right.right := by
    with_unfolding_all exact hT
  let _ : WeakEquivalence (CommutativeSquare.id (⊤_ C)).hom.right := by
    with_unfolding_all exact (inferInstance : WeakEquivalence (𝟙 (⊤_ C)))
  let _ : Fibration (CommutativeSquare.id (⊤_ C)).right.hom := by
    with_unfolding_all exact (inferInstance : Fibration (𝟙 (⊤_ C)))
  exact weakEquivalence_and_isHomotopyCartesian_of_isPullback_of_isFibrant L LJ
    IsPullback.of_id_fst

end HomotopicalAlgebra.Projective.FibrantPullbackConsumer
