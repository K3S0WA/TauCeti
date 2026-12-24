/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Localization.HomotopyColimits
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Yoneda

import all TauCeti.CategoryTheory.Localization.HomotopyColimits

/-!
# Derived limits and homotopy-limit cones

A right derived limit functor which is right adjoint to the localized constant-diagram functor
detects homotopy-limit cones. The comparison associated to a cone is invertible exactly when the
cone has the homotopy-limit universal property, provided the derived counit is compatible with
the ordinary limit-constant counit.
-/

public section

noncomputable section

namespace CategoryTheory.Localization

open CategoryTheory Category Limits

universe vJ uJ vC uC vD uD vDJ uDJ

variable {J : Type uJ} [SmallCategory J]
variable {C : Type uC} [Category.{vC} C] [HasLimitsOfShape J C]
variable (W : MorphismProperty C)
variable {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]
variable (L : C ⥤ D) [L.IsLocalization W]
variable (LJ : (J ⥤ C) ⥤ DJ) [LJ.IsLocalization (W.functorCategory J)]

/-- The comparison from the localized point of a cone to the value of a right derived limit. -/
@[expose] def derivedLimitComparison {Rlim : DJ ⥤ D} (α : lim ⋙ L ⟶ LJ ⋙ Rlim)
    {F : J ⥤ C} (c : Cone F) : L.obj c.pt ⟶ Rlim.obj (LJ.obj F) :=
  L.map (limit.lift F c) ≫ α.app F

/-- The defining equation for the derived-limit comparison of a cone. -/
lemma derivedLimitComparison_eq {Rlim : DJ ⥤ D} (α : lim ⋙ L ⟶ LJ ⋙ Rlim)
    {F : J ⥤ C} (c : Cone F) :
    derivedLimitComparison L LJ α c = L.map (limit.lift F c) ≫ α.app F :=
  rfl

/-- The constant image of a cone's induced map followed by the limit counit is the cone. -/
lemma constLimAdj_const_map_lift_comp_counit {F : J ⥤ C} (c : Cone F) :
    (Functor.const J).map (limit.lift F c) ≫
      (constLimAdj (J := J) (C := C)).counit.app F = c.π := by
  ext j
  exact limit.lift_π c j

variable {Rlim : DJ ⥤ D} {α : lim ⋙ L ⟶ LJ ⋙ Rlim}
variable (adj : homotopyConst W L LJ ⊣ Rlim)
variable (hcounit : ∀ F : J ⥤ C,
  (homotopyConst W L LJ).map (α.app F) ≫ adj.counit.app (LJ.obj F) =
    (homotopyConstFac W L LJ).hom.app (limit F) ≫
      LJ.map ((constLimAdj (J := J) (C := C)).counit.app F))

include hcounit

/-- The inverse derived-adjunction Hom equivalence sends the derived-limit comparison to the
localized cone legs. -/
lemma homEquiv_symm_derivedLimitComparison {F : J ⥤ C} (c : Cone F) :
    (adj.homEquiv (L.obj c.pt) (LJ.obj F)).symm (derivedLimitComparison L LJ α c) =
      homotopyLimitConeπ W L LJ c := by
  rw [Adjunction.homEquiv_counit]
  simp only [derivedLimitComparison, Functor.map_comp, Category.assoc]
  rw [hcounit F]
  have hfac := (homotopyConstFac W L LJ).hom.naturality (limit.lift F c)
  simp only [Functor.comp_map] at hfac
  rw [← Category.assoc, hfac]
  simp only [Category.assoc, ← LJ.map_comp, constLimAdj_const_map_lift_comp_counit,
    homotopyLimitConeπ]

/-- Transporting a map precomposed with the derived-limit comparison through the inverse derived
adjunction gives the homotopy-limit Hom map of that map. -/
lemma homEquiv_symm_derivedLimitComparison_comp {F : J ⥤ C} (c : Cone F)
    {Y : D} (f : Y ⟶ L.obj c.pt) :
    (adj.homEquiv Y (LJ.obj F)).symm (f ≫ derivedLimitComparison L LJ α c) =
      homotopyLimitMap W L LJ c f := by
  rw [adj.homEquiv_naturality_left_symm, homEquiv_symm_derivedLimitComparison W L LJ adj hcounit c]
  rfl

/-- At each source, postcomposition with the derived-limit comparison is bijective exactly when
the cone's homotopy-limit Hom map is bijective. -/
lemma bijective_derivedLimitComparison_comp_iff {F : J ⥤ C} (c : Cone F) (Y : D) :
    Function.Bijective (fun f : Y ⟶ L.obj c.pt ↦ f ≫ derivedLimitComparison L LJ α c) ↔
      Function.Bijective (homotopyLimitMap W L LJ c (Y := Y)) := by
  let e := (adj.homEquiv Y (LJ.obj F)).symm
  have heq : homotopyLimitMap W L LJ c (Y := Y) =
      e ∘ (fun f : Y ⟶ L.obj c.pt ↦ f ≫ derivedLimitComparison L LJ α c) := by
    funext f
    exact (homEquiv_symm_derivedLimitComparison_comp W L LJ adj hcounit c f).symm
  rw [heq]
  exact (Equiv.comp_bijective _ e).symm

/-- A cone exhibits a homotopy limit exactly when its induced right-derived-limit comparison is
invertible. -/
theorem isHomotopyLimitCone_iff_isIso_derivedLimitComparison
    [_hRlim : Rlim.IsRightDerivedFunctor α (W.functorCategory J)]
    {F : J ⥤ C} (c : Cone F) :
    IsHomotopyLimitCone W L LJ c ↔ IsIso (derivedLimitComparison L LJ α c) := by
  rw [isIso_iff_yoneda_map_bijective]
  constructor
  · intro h Y
    exact (bijective_derivedLimitComparison_comp_iff W L LJ adj hcounit c Y).2
      (h Y)
  · intro h Y
    exact (bijective_derivedLimitComparison_comp_iff W L LJ adj hcounit c Y).1 (h Y)

end CategoryTheory.Localization
