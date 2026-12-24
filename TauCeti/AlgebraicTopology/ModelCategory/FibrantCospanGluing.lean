/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.DerivedLimits
public import TauCeti.AlgebraicTopology.ModelCategory.Injective.Cospan

/-!
# Gluing fibrant cospans

A levelwise weak equivalence of fibrant cospans induces a weak equivalence of their actual
limits. The proof uses the right-Quillen limit functor and naturality of its right derived unit;
it concludes for `lim.map`, not merely for a derived-limit assertion.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization

universe v u vD uD vDJ uDJ

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]

/-- The transported injective model structure on cospans, used locally. -/
local instance modelCategoryCospan [ModelCategory C] : ModelCategory (WalkingSpanᵒᵖ ⥤ C) :=
  Injective.ModelCategory.cospan

/-- The limit/constant adjunction is Quillen for the local cospan model structure. -/
local instance cospanConstLimAdjIsQuillen [ModelCategory C] [HasLimitsOfShape WalkingSpanᵒᵖ C] :
    (constLimAdj (J := WalkingSpanᵒᵖ) (C := C)).IsQuillen :=
  Injective.limitConstAdjIsQuillen

private lemma isIso_derivedLimitUnit_of_isFibrant [ModelCategory C]
    [HasLimitsOfShape WalkingSpanᵒᵖ C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpanᵒᵖ ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpanᵒᵖ)]
    {F : WalkingSpanᵒᵖ ⥤ C} (hF : IsFibrant F) :
    IsIso ((Quillen.derivedLimitUnit L LJ Injective.weakEquivalences_cospan_def).app F) := by
  let _ : ModelCategory (WalkingSpanᵒᵖ ⥤ C) := Injective.ModelCategory.cospan
  let _ : (constLimAdj (J := WalkingSpanᵒᵖ) (C := C)).IsQuillen :=
    Injective.limitConstAdjIsQuillen
  let _ : IsRightQuillen (lim : (WalkingSpanᵒᵖ ⥤ C) ⥤ C) :=
    (constLimAdj (J := WalkingSpanᵒᵖ) (C := C)).isRightQuillen
  let _ : IsLeftQuillen (Functor.const WalkingSpanᵒᵖ : C ⥤ (WalkingSpanᵒᵖ ⥤ C)) :=
    (constLimAdj (J := WalkingSpanᵒᵖ) (C := C)).isLeftQuillen
  let _ := Quillen.isLocalization_diagram_of_levelwise LJ Injective.weakEquivalences_cospan_def
  exact (isRightDerivedFunctor_iff_isIso_app_of_isFibrant (lim : (WalkingSpanᵒᵖ ⥤ C) ⥤ C)
    LJ L (Quillen.derivedLimit L LJ Injective.weakEquivalences_cospan_def)
    (Quillen.derivedLimitUnit L LJ Injective.weakEquivalences_cospan_def)).1
    (Quillen.isRightDerivedFunctor_totalRightDerived L LJ
      (constLimAdj (J := WalkingSpanᵒᵖ) (C := C))) F hF

/-- A levelwise weak equivalence between fibrant cospans induces a weak equivalence of their
actual limits. -/
theorem weakEquivalence_lim_map_of_fibrant [ModelCategory C]
    [HasLimitsOfShape WalkingSpanᵒᵖ C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpanᵒᵖ ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpanᵒᵖ)]
    {F G : WalkingSpanᵒᵖ ⥤ C} (τ : F ⟶ G)
    (hτ : ∀ j, weakEquivalences C (τ.app j)) (hF : IsFibrant F) (hG : IsFibrant G) :
    WeakEquivalence (lim.map τ) := by
  let _ : ModelCategory (WalkingSpanᵒᵖ ⥤ C) := Injective.ModelCategory.cospan
  let _ : (constLimAdj (J := WalkingSpanᵒᵖ) (C := C)).IsQuillen :=
    Injective.limitConstAdjIsQuillen
  let _ := Quillen.isLocalization_diagram_of_levelwise LJ Injective.weakEquivalences_cospan_def
  have hτ' : WeakEquivalence τ := by
    rw [weakEquivalence_iff, Injective.weakEquivalences_cospan_def]
    exact hτ
  let _ : WeakEquivalence τ := hτ'
  let _ : IsIso (LJ.map τ) :=
    Localization.inverts LJ (weakEquivalences (WalkingSpanᵒᵖ ⥤ C)) τ
      (mem_weakEquivalences τ)
  let _ : IsIso ((Quillen.derivedLimit L LJ Injective.weakEquivalences_cospan_def).map
    (LJ.map τ)) := inferInstance
  let _ : IsIso ((Quillen.derivedLimitUnit L LJ
    Injective.weakEquivalences_cospan_def).app F) := isIso_derivedLimitUnit_of_isFibrant L LJ hF
  let _ : IsIso ((Quillen.derivedLimitUnit L LJ
    Injective.weakEquivalences_cospan_def).app G) := isIso_derivedLimitUnit_of_isFibrant L LJ hG
  rw [weakEquivalence_iff_isIso_map L (lim.map τ)]
  apply (isIso_comp_right_iff (L.map (lim.map τ)) ((Quillen.derivedLimitUnit L LJ
    Injective.weakEquivalences_cospan_def).app G)).1
  have hnat := (Quillen.derivedLimitUnit L LJ
    Injective.weakEquivalences_cospan_def).naturality τ
  simp only [Functor.comp_map] at hnat
  rw [hnat]
  infer_instance

end HomotopicalAlgebra
