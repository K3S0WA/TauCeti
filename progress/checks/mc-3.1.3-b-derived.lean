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
# Derived colimits and homotopy-colimit cocones

A compatible derived adjunction identifies the homotopy-colimit universal property with
invertibility of the derived-colimit comparison. The proof computes the mate of that comparison
using the unit compatibility, and then applies the coyoneda characterization of isomorphisms.
-/

public section

noncomputable section

namespace CategoryTheory.Localization

open CategoryTheory Category Limits

universe vJ uJ vC uC vD uD vDJ uDJ

variable {J : Type uJ} [SmallCategory J]
variable {C : Type uC} [Category.{vC} C] (W : MorphismProperty C)
variable {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]
variable (L : C ⥤ D) [L.IsLocalization W]
variable (LJ : (J ⥤ C) ⥤ DJ) [LJ.IsLocalization (W.functorCategory J)]
variable [HasColimitsOfShape J C]
variable (Lcolim : DJ ⥤ D) (α : LJ ⋙ Lcolim ⟶ colim ⋙ L)
variable (adj : Lcolim ⊣ homotopyConst W L LJ)

/-- The ordinary colimit unit followed by the localized constant-functor comparison is the
localized cocone obtained by descending to its point. -/
lemma colimConstAdj_unit_comp_homotopyConstFac_inv {F : J ⥤ C} (c : Cocone F) :
    LJ.map ((colimConstAdj (J := J) (C := C)).unit.app F) ≫
        (homotopyConstFac W L LJ).inv.app (colimit F) ≫
        (homotopyConst W L LJ).map (L.map (colimit.desc F c)) =
      homotopyColimitCoconeι W L LJ c := by
  have h := (homotopyConstFac W L LJ).inv.naturality (colimit.desc F c)
  simp only [Functor.comp_map] at h
  rw [← h, ← Category.assoc, ← LJ.map_comp]
  have hι : (colimConstAdj (J := J) (C := C)).unit.app F ≫
      (Functor.const J).map (colimit.desc F c) = c.ι := by
    ext j
    exact colimit.ι_desc c j
  rw [hι, homotopyColimitCoconeι_eq]

/-- With the derived unit compatible with `α` and the ordinary colimit unit, the mate of the
induced derived-colimit comparison is precisely the localized cocone. -/
lemma homEquiv_derivedColimitComparison {F : J ⥤ C} (c : Cocone F)
    (hunit : ∀ G : J ⥤ C, adj.unit.app (LJ.obj G) ≫
        (homotopyConst W L LJ).map (α.app G) =
      LJ.map ((colimConstAdj (J := J) (C := C)).unit.app G) ≫
        (homotopyConstFac W L LJ).inv.app (colimit G)) :
    adj.homEquiv (LJ.obj F) (L.obj c.pt)
        (α.app F ≫ L.map (colimit.desc F c)) =
      homotopyColimitCoconeι W L LJ c := by
  rw [adj.homEquiv_naturality_right, Adjunction.homEquiv_unit,
    hunit F, Category.assoc, colimConstAdj_unit_comp_homotopyConstFac_inv]

/-- Postcomposition with the induced comparison is transported by the derived-adjunction Hom
equivalence to the homotopy-colimit Hom map. -/
lemma homotopyColimitMap_eq_homEquiv_comp_derivedColimitComparison {F : J ⥤ C} (c : Cocone F)
    (hunit : ∀ G : J ⥤ C, adj.unit.app (LJ.obj G) ≫
        (homotopyConst W L LJ).map (α.app G) =
      LJ.map ((colimConstAdj (J := J) (C := C)).unit.app G) ≫
        (homotopyConstFac W L LJ).inv.app (colimit G))
    {Y : D} (f : L.obj c.pt ⟶ Y) :
    homotopyColimitMap W L LJ c f =
      adj.homEquiv (LJ.obj F) Y
        ((α.app F ≫ L.map (colimit.desc F c)) ≫ f) := by
  rw [adj.homEquiv_naturality_right,
    homEquiv_derivedColimitComparison W L LJ Lcolim α adj c hunit]
  simpa only [Category.id_comp, homotopyColimitMap_id] using
    homotopyColimitMap_comp W L LJ c (𝟙 (L.obj c.pt)) f

/-- At each test object, the homotopy-colimit Hom map is bijective exactly when postcomposition
with the induced derived-colimit comparison is bijective. -/
lemma bijective_homotopyColimitMap_iff_bijective_comp_derivedColimitComparison
    {F : J ⥤ C} (c : Cocone F)
    (hunit : ∀ G : J ⥤ C, adj.unit.app (LJ.obj G) ≫
        (homotopyConst W L LJ).map (α.app G) =
      LJ.map ((colimConstAdj (J := J) (C := C)).unit.app G) ≫
        (homotopyConstFac W L LJ).inv.app (colimit G)) (Y : D) :
    Function.Bijective (homotopyColimitMap W L LJ c (Y := Y)) ↔
      Function.Bijective (fun f : L.obj c.pt ⟶ Y ↦
        (α.app F ≫ L.map (colimit.desc F c)) ≫ f) := by
  let e := adj.homEquiv (LJ.obj F) Y
  have heq : homotopyColimitMap W L LJ c (Y := Y) = e ∘ (fun f : L.obj c.pt ⟶ Y ↦
      (α.app F ≫ L.map (colimit.desc F c)) ≫ f) := by
    funext f
    exact homotopyColimitMap_eq_homEquiv_comp_derivedColimitComparison
      W L LJ Lcolim α adj c hunit f
  rw [heq]
  exact Equiv.comp_bijective _ e

/-- A cocone exhibits a homotopy colimit exactly when its induced map from the left derived
colimit is an isomorphism. The compatibility hypothesis is the unit equation of
`Adjunction.derived`, with `homotopyConstFac.inv` as the right-derived comparison. -/
theorem isHomotopyColimitCocone_iff_isIso_derivedColimitComparison
    {F : J ⥤ C} (c : Cocone F)
    (hunit : ∀ G : J ⥤ C, adj.unit.app (LJ.obj G) ≫
        (homotopyConst W L LJ).map (α.app G) =
      LJ.map ((colimConstAdj (J := J) (C := C)).unit.app G) ≫
        (homotopyConstFac W L LJ).inv.app (colimit G)) :
    IsHomotopyColimitCocone W L LJ c ↔
      IsIso (α.app F ≫ L.map (colimit.desc F c)) := by
  constructor
  · intro hc
    rw [isIso_iff_coyoneda_map_bijective]
    intro Y
    exact (bijective_homotopyColimitMap_iff_bijective_comp_derivedColimitComparison
      W L LJ Lcolim α adj c hunit Y).1 (IsHomotopyColimitCocone.bijective W L LJ hc Y)
  · intro hq
    apply IsHomotopyColimitCocone.of_bijective
    intro Y
    apply (bijective_homotopyColimitMap_iff_bijective_comp_derivedColimitComparison
      W L LJ Lcolim α adj c hunit Y).2
    exact (isIso_iff_coyoneda_map_bijective _).1 hq Y

/-- The roadmap-strength characterization, retaining the left-derived universal-property premise
for the derived-colimit pair. -/
theorem _isHomotopyColimitCocone_iff_isIso_derivedColimitComparison
    [Lcolim.IsLeftDerivedFunctor α (W.functorCategory J)] {F : J ⥤ C} (c : Cocone F)
    (hunit : ∀ G : J ⥤ C, adj.unit.app (LJ.obj G) ≫
        (homotopyConst W L LJ).map (α.app G) =
      LJ.map ((colimConstAdj (J := J) (C := C)).unit.app G) ≫
        (homotopyConstFac W L LJ).inv.app (colimit G)) :
    IsHomotopyColimitCocone W L LJ c ↔
      IsIso (α.app F ≫ L.map (colimit.desc F c)) :=
  isHomotopyColimitCocone_iff_isIso_derivedColimitComparison
    W L LJ Lcolim α adj c hunit

end CategoryTheory.Localization
