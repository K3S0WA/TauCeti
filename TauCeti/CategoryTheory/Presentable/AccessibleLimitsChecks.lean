/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Presentable.AccessibleLimits

/-!
# Accessible limits and colimits checks

Ordinary-import checks of the equivalence between limits and colimits in accessible categories.
The forward and reverse directions use only accessibility and the displayed (co)limit assumption.
The exposed reflective construction uses a small dense functor, accessibility of its codomain,
`κ`-presentability of its values, and the same limit assumption.
-/

public section

universe w v u

namespace AccessibleLimitsConsumer

open CategoryTheory Limits

variable (C : Type u) [Category.{v} C]

/-- The exact Suggested.lean §7.1.3 statement, proved by an ordinary import. -/
theorem exact_suggested [IsAccessibleCategory.{w} C] :
    HasLimitsOfSize.{w, w} C ↔ HasColimitsOfSize.{w, w} C :=
  hasLimitsOfSize_iff_hasColimitsOfSize

/-- The reverse direction as a separately usable theorem. -/
theorem complete_imp_cocomplete [IsAccessibleCategory.{w} C] [HasLimitsOfSize.{w, w} C] :
    HasColimitsOfSize.{w, w} C :=
  IsAccessibleCategory.hasColimitsOfSize C

/-- The forward direction as a separately usable theorem. -/
theorem cocomplete_imp_complete [IsAccessibleCategory.{w} C] [HasColimitsOfSize.{w, w} C] :
    HasLimitsOfSize.{w, w} C :=
  IsAccessibleCategory.hasLimitsOfSize C

/-- The explicit reflector is available to downstream users. -/
@[instance_reducible]
noncomputable def reflector {A : Type w} [SmallCategory A] (F : A ⥤ C)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsAccessibleCategory.{w} C]
    [HasLimitsOfSize.{w, w} C] [F.IsDense] [∀ a, IsCardinalPresentable (F.obj a) κ] :
    Reflective (Presheaf.restrictedShrinkYoneda.{w} F) :=
  Presheaf.reflectiveRestrictedShrinkYonedaOfHasLimits F κ

end AccessibleLimitsConsumer
