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

/-!
# Derived limits and homotopy-limit cones

A right derived limit functor which is right adjoint to the localized constant-diagram functor
detects homotopy-limit cones. The comparison associated to a cone is invertible exactly when the
cone has the homotopy-limit universal property. The calculation transports the comparison through
the Hom equivalence of the derived adjunction and uses compatibility of its counit with the
ordinary constant-limit counit.

This is the dual of `TauCeti/CategoryTheory/Localization/HomotopyDerivedColimits.lean`.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Proposition 2.3.14 and
  Definition 2.3.20.
* J. Lurie, *Higher topos theory*, text after Proposition A.2.8.7 and Remark A.2.8.8.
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

/-- The comparison from the localized point of a cone to the value of a right derived limit
functor. -/
def derivedLimitComparison {Rlim : DJ ⥤ D} (β : lim ⋙ L ⟶ LJ ⋙ Rlim)
    {F : J ⥤ C} (c : Cone F) : L.obj c.pt ⟶ Rlim.obj (LJ.obj F) :=
  L.map (limit.lift F c) ≫ β.app F

/-- The defining equation for the derived-limit comparison of a cone. -/
lemma derivedLimitComparison_eq {Rlim : DJ ⥤ D} (β : lim ⋙ L ⟶ LJ ⋙ Rlim)
    {F : J ⥤ C} (c : Cone F) :
    derivedLimitComparison L LJ β c = L.map (limit.lift F c) ≫ β.app F := (rfl)

/-- The constant image of a cone's induced map composed with the constant-limit counit is the
cone itself. -/
lemma constLimAdj_const_map_lift_comp_counit {F : J ⥤ C} (c : Cone F) :
    (Functor.const J).map (limit.lift F c) ≫
      (constLimAdj (J := J) (C := C)).counit.app F = c.π := by
  ext j
  exact limit.lift_π c j

variable {Rlim : DJ ⥤ D} {β : lim ⋙ L ⟶ LJ ⋙ Rlim}
variable (adj : homotopyConst W L LJ ⊣ Rlim)
variable (hcomp : ∀ F : J ⥤ C,
  (homotopyConst W L LJ).map (β.app F) ≫ adj.counit.app (LJ.obj F) =
    (homotopyConstFac W L LJ).hom.app (limit F) ≫
      LJ.map ((constLimAdj (J := J) (C := C)).counit.app F))

include hcomp

/-- The derived-adjunction Hom equivalence sends the localized cone legs to the derived-limit
comparison. This is the counit-compatibility equation in Hom-equivalence form. -/
lemma homEquiv_derivedLimitComparison {F : J ⥤ C} (c : Cone F) :
    adj.homEquiv (L.obj c.pt) (LJ.obj F) (homotopyLimitConeπ W L LJ c) =
      derivedLimitComparison L LJ β c := by
  apply (adj.homEquiv _ _).symm.injective
  simp only [Equiv.symm_apply_apply, Adjunction.homEquiv_counit,
    derivedLimitComparison, homotopyLimitConeπ_eq, Functor.map_comp, Category.assoc]
  rw [hcomp F]
  have hfac := (homotopyConstFac W L LJ).hom.naturality (limit.lift F c)
  simp only [Functor.comp_map] at hfac
  rw [reassoc_of% hfac, ← LJ.map_comp,
    constLimAdj_const_map_lift_comp_counit]

/-- Transporting a map into the cone point through the derived adjunction gives the corresponding
postcomposite with the derived-limit comparison. -/
lemma homEquiv_homotopyLimitMap {F : J ⥤ C} (c : Cone F) {Y : D}
    (f : Y ⟶ L.obj c.pt) :
    adj.homEquiv Y (LJ.obj F) (homotopyLimitMap W L LJ c f) =
      f ≫ derivedLimitComparison L LJ β c := by
  rw [homotopyLimitMap_eq, adj.homEquiv_naturality_left,
    homEquiv_derivedLimitComparison W L LJ adj hcomp c]

/-- At each source, postcomposition with the derived-limit comparison is bijective exactly when
the cone's homotopy-limit Hom map is bijective. -/
lemma bijective_comp_derivedLimitComparison_iff {F : J ⥤ C} (c : Cone F) (Y : D) :
    Function.Bijective (fun f : Y ⟶ L.obj c.pt ↦ f ≫ derivedLimitComparison L LJ β c) ↔
      Function.Bijective (homotopyLimitMap W L LJ c (Y := Y)) := by
  let e := adj.homEquiv Y (LJ.obj F)
  have heq : (fun f : Y ⟶ L.obj c.pt ↦ f ≫ derivedLimitComparison L LJ β c) =
      e ∘ (homotopyLimitMap W L LJ c (Y := Y)) := by
    funext f
    exact (homEquiv_homotopyLimitMap W L LJ adj hcomp c f).symm
  rw [heq]
  exact Equiv.comp_bijective _ e

/-- A cone exhibits a homotopy limit exactly when the induced right-derived-limit comparison is
invertible. -/
theorem isHomotopyLimitCone_iff_isIso_derivedLimitComparison
    [_hRlim : Rlim.IsRightDerivedFunctor β (W.functorCategory J)]
    {F : J ⥤ C} (c : Cone F) :
    IsHomotopyLimitCone W L LJ c ↔ IsIso (derivedLimitComparison L LJ β c) := by
  rw [isIso_iff_yoneda_map_bijective]
  constructor
  · intro h Y
    exact (bijective_comp_derivedLimitComparison_iff W L LJ adj hcomp c Y).2
      (IsHomotopyLimitCone.bijective W L LJ h Y)
  · intro h
    apply IsHomotopyLimitCone.of_bijective
    intro Y
    exact (bijective_comp_derivedLimitComparison_iff W L LJ adj hcomp c Y).1 (h Y)

end CategoryTheory.Localization
