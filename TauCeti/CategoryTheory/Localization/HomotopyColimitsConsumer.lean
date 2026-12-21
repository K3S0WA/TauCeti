/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Localization.HomotopyColimits

/-!
# Using homotopy colimit and limit cocones

This ordinary-import consumer checks that localization independence can be applied by downstream
code. Starting with either universal property for one pair of localizations, the definitions below
transport it to a second pair and use the resulting bijection to construct an actual map.
-/

public section

noncomputable section

namespace CategoryTheory.Localization.HomotopyColimitsConsumer

open CategoryTheory Category Limits

universe vJ uJ vC uC vD₁ uD₁ vD₂ uD₂ vDJ₁ uDJ₁ vDJ₂ uDJ₂

variable {J : Type uJ} [SmallCategory J]
variable {C : Type uC} [Category.{vC} C] (W : MorphismProperty C)
variable {D₁ : Type uD₁} [Category.{vD₁} D₁] {D₂ : Type uD₂} [Category.{vD₂} D₂]
variable {DJ₁ : Type uDJ₁} [Category.{vDJ₁} DJ₁]
variable {DJ₂ : Type uDJ₂} [Category.{vDJ₂} DJ₂]
variable (L₁ : C ⥤ D₁) [L₁.IsLocalization W] (L₂ : C ⥤ D₂) [L₂.IsLocalization W]
variable (LJ₁ : (J ⥤ C) ⥤ DJ₁) [LJ₁.IsLocalization (W.functorCategory J)]
variable (LJ₂ : (J ⥤ C) ⥤ DJ₂) [LJ₂.IsLocalization (W.functorCategory J)]

/-- Transport a homotopy-colimit cocone and use its Hom bijection to construct a map. -/
def colimitDesc {F : J ⥤ C} (c : Cocone F)
    (h : IsHomotopyColimitCocone W L₁ LJ₁ c) {Y : D₂}
    (τ : LJ₂.obj F ⟶ (homotopyConst W L₂ LJ₂).obj Y) : L₂.obj c.pt ⟶ Y :=
  IsHomotopyColimitCocone.desc W L₂ LJ₂
    (h.transport W L₁ L₂ LJ₁ LJ₂ c) τ

/-- The map constructed after changing localizations has the required cocone image. -/
lemma colimitDesc_spec {F : J ⥤ C} (c : Cocone F)
    (h : IsHomotopyColimitCocone W L₁ LJ₁ c) {Y : D₂}
    (τ : LJ₂.obj F ⟶ (homotopyConst W L₂ LJ₂).obj Y) :
    homotopyColimitMap W L₂ LJ₂ c (colimitDesc W L₁ L₂ LJ₁ LJ₂ c h τ) = τ :=
  IsHomotopyColimitCocone.desc_spec W L₂ LJ₂ _ τ

/-- Transport a homotopy-limit cone and use its Hom bijection to construct a map. -/
def limitLift {F : J ⥤ C} (c : Cone F)
    (h : IsHomotopyLimitCone W L₁ LJ₁ c) {Y : D₂}
    (τ : (homotopyConst W L₂ LJ₂).obj Y ⟶ LJ₂.obj F) : Y ⟶ L₂.obj c.pt :=
  IsHomotopyLimitCone.lift W L₂ LJ₂
    (h.transport W L₁ L₂ LJ₁ LJ₂ c) τ

/-- The map constructed after changing localizations has the required cone image. -/
lemma limitLift_spec {F : J ⥤ C} (c : Cone F)
    (h : IsHomotopyLimitCone W L₁ LJ₁ c) {Y : D₂}
    (τ : (homotopyConst W L₂ LJ₂).obj Y ⟶ LJ₂.obj F) :
    homotopyLimitMap W L₂ LJ₂ c (limitLift W L₁ L₂ LJ₁ LJ₂ c h τ) = τ :=
  IsHomotopyLimitCone.lift_spec W L₂ LJ₂ _ τ

end CategoryTheory.Localization.HomotopyColimitsConsumer
