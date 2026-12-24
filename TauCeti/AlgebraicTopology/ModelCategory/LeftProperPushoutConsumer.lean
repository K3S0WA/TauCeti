/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.LeftProperPushout

/-!
# Consumers of pushouts in a left proper model category

Explicit chosen pushouts with either cofibration leg are homotopy cocartesian. The initial
identity square gives a concrete non-vacuity witness. An arbitrary actual pushout square also
has a full levelwise weak-equivalence comparison from its explicit cofibrant resolution.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization

universe v u vD uD vDJ uDJ

namespace HomotopicalAlgebra.Projective.CommutativeSquare

variable {C : Type u} [Category.{v} C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]

/-- A chosen pushout with a cofibration left leg is homotopy cocartesian. -/
theorem explicitPushout_isHomotopyCocartesian_of_isLeftProper [ModelCategory C]
    [IsLeftProper C] [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {A B X : C} (f : A ⟶ B) (g : A ⟶ X) [Cofibration g] :
    IsHomotopyCocartesian (weakEquivalences C) L LJ
      (pushoutSquare (Limits.span g f)) := by
  let F := Limits.span g f
  let _ : Cofibration (pushoutSquare F).hom.left := by
    with_unfolding_all exact (inferInstance : Cofibration g)
  exact isHomotopyCocartesian_of_isPushout_of_isLeftProper L LJ
    (IsPushout.of_isColimit_cocone (colimit.isColimit F)).flip

/-- The transposed chosen-pushout consumer, with a cofibration top leg. -/
theorem explicitPushout_isHomotopyCocartesian_of_isLeftProper_flip [ModelCategory C]
    [IsLeftProper C] [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {A B X : C} (f : A ⟶ B) (g : A ⟶ X) [Cofibration f] :
    IsHomotopyCocartesian (weakEquivalences C) L LJ
      (pushoutSquare (Limits.span g f)) := by
  let F := Limits.span g f
  let _ : Cofibration (pushoutSquare F).left.hom := by
    with_unfolding_all exact (inferInstance : Cofibration f)
  exact isHomotopyCocartesian_of_isPushout_of_isLeftProper_flip L LJ
    (IsPushout.of_isColimit_cocone (colimit.isColimit F)).flip

/-- Explicit non-vacuity: the initial identity square is homotopy cocartesian. -/
theorem initial_id_isHomotopyCocartesian_of_isLeftProper [ModelCategory C]
    [IsLeftProper C] [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)] :
    IsHomotopyCocartesian (weakEquivalences C) L LJ (id (⊥_ C)) := by
  let _ : Cofibration (id (⊥_ C)).hom.left := by
    with_unfolding_all exact (inferInstance : Cofibration (𝟙 (⊥_ C)))
  exact isHomotopyCocartesian_of_isPushout_of_isLeftProper L LJ IsPushout.of_id_fst

/-- The standard cofibrant resolution of an actual pushout square is a square-level weak
equivalence, and the actual square is homotopy cocartesian. -/
theorem standardResolution_weakEquivalence_and_isHomotopyCocartesian [ModelCategory C]
    [IsLeftProper C] [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : CommutativeSquare C}
    (hS : IsPushout S.left.hom S.hom.left S.hom.right S.right.hom)
    [Cofibration S.hom.left] :
    WeakEquivalence (pushoutSquareMap
      (CofibrantObject.HoCat.pResolutionObj (span S))) ∧
      IsHomotopyCocartesian (weakEquivalences C) L LJ S := by
  let F := CofibrantObject.HoCat.resolutionObj (span S)
  let τ := CofibrantObject.HoCat.pResolutionObj (span S)
  have hF : IsCofibrant F := by dsimp [F]; infer_instance
  have hτ : WeakEquivalence τ := by dsimp [τ]; infer_instance
  exact ⟨weakEquivalence_pushoutSquareMap_of_isPushout hF τ hτ hS,
    isHomotopyCocartesian_of_isPushout_of_isLeftProper L LJ hS⟩

end HomotopicalAlgebra.Projective.CommutativeSquare
