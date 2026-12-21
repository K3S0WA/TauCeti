/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Localization.HomotopyColimit

/-!
# Using homotopy colimits and limits

These examples check the public interface: localization independence transports the universal
property, and the transported bijections produce actual maps satisfying the expected equations.
-/

public section

namespace CategoryTheory.Localization

open Limits

universe uJ

variable {C D₁ D₂ DJ₁ DJ₂ : Type*} [Category* C] [Category* D₁] [Category* D₂]
  [Category* DJ₁] [Category* DJ₂]
variable {J : Type uJ} [SmallCategory J] {F : J ⥤ C}
variable (L₁ : C ⥤ D₁) (L₂ : C ⥤ D₂) (W : MorphismProperty C)
  [L₁.IsLocalization W] [L₂.IsLocalization W]
variable (LJ₁ : (J ⥤ C) ⥤ DJ₁) (LJ₂ : (J ⥤ C) ⥤ DJ₂)
  [LJ₁.IsLocalization (W.functorCategory J)]
  [LJ₂.IsLocalization (W.functorCategory J)]

example (c : Cocone F) (hc : IsHomotopyColimit L₁ W LJ₁ c) {Y : D₂}
    (β : LJ₂.obj F ⟶ (homotopyConst (L := L₂) (W := W) (LJ := LJ₂)).obj Y) :
    ∃ f : L₂.obj c.pt ⟶ Y,
      homotopyColimitHom (L := L₂) (W := W) (LJ := LJ₂) c f = β := by
  have hc₂ : IsHomotopyColimit L₂ W LJ₂ c :=
    (isHomotopyColimit_iff_uniq L₁ L₂ W LJ₁ LJ₂ c).1 hc
  exact ⟨homotopyColimitDesc L₂ W LJ₂ hc₂ β,
    homotopyColimitHom_desc L₂ W LJ₂ hc₂ β⟩

example (c : Cone F) (hc : IsHomotopyLimit L₁ W LJ₁ c) {Y : D₂}
    (β : (homotopyConst (L := L₂) (W := W) (LJ := LJ₂)).obj Y ⟶ LJ₂.obj F) :
    ∃ f : Y ⟶ L₂.obj c.pt,
      homotopyLimitHom (L := L₂) (W := W) (LJ := LJ₂) c f = β := by
  have hc₂ : IsHomotopyLimit L₂ W LJ₂ c :=
    (isHomotopyLimit_iff_uniq L₁ L₂ W LJ₁ LJ₂ c).1 hc
  exact ⟨homotopyLimitLift L₂ W LJ₂ hc₂ β, homotopyLimitHom_lift L₂ W LJ₂ hc₂ β⟩

end CategoryTheory.Localization
