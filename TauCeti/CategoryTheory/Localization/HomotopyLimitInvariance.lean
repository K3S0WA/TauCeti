/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Localization.HomotopyColimits

import all TauCeti.CategoryTheory.Localization.HomotopyColimits

/-!
# Invariance and comparison for homotopy-limit cones

Homotopy-limit cones are invariant under levelwise weak equivalences of their diagrams and under
weak equivalences into their cone points. Two homotopy-limit cones on the same diagram have a
canonical comparison isomorphism compatible with their localized legs.
-/

@[expose] public section

noncomputable section

open CategoryTheory Category Limits MorphismProperty

namespace CategoryTheory.Localization

universe vJ uJ vC uC vD uD vDJ uDJ

variable {J : Type uJ} [SmallCategory J]
  {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]
  (W : MorphismProperty C) (L : C ⥤ D) [L.IsLocalization W]
  (LJ : (J ⥤ C) ⥤ DJ) [LJ.IsLocalization (W.functorCategory J)]

/-- The localized legs of a cone postcomposed by a diagram morphism. -/
lemma homotopyLimitConeπ_postcompose {F G : J ⥤ C} (τ : F ⟶ G) (c : Cone F) :
    homotopyLimitConeπ W L LJ ((Cone.postcompose τ).obj c) =
      homotopyLimitConeπ W L LJ c ≫ LJ.map τ := by
  simp [homotopyLimitConeπ, Category.assoc]

/-- The Hom map of a cone postcomposed by a diagram morphism. -/
lemma homotopyLimitMap_postcompose {F G : J ⥤ C} (τ : F ⟶ G) (c : Cone F)
    {Y : D} (f : Y ⟶ L.obj c.pt) :
    homotopyLimitMap W L LJ ((Cone.postcompose τ).obj c) f =
      homotopyLimitMap W L LJ c f ≫ LJ.map τ := by
  unfold homotopyLimitMap
  rw [homotopyLimitConeπ_postcompose]
  simp only [Category.assoc]

/-- The homotopy-limit property is invariant under levelwise weak equivalences of diagrams. -/
theorem isHomotopyLimitCone_postcompose_iff {F G : J ⥤ C} (τ : F ⟶ G)
    (hτ : ∀ j, W (τ.app j)) (c : Cone F) :
    IsHomotopyLimitCone W L LJ ((Cone.postcompose τ).obj c) ↔
      IsHomotopyLimitCone W L LJ c := by
  let e := Localization.isoOfHom LJ (W.functorCategory J) τ hτ
  let E := fun Y : D ↦ Iso.homCongr (Iso.refl ((homotopyConst W L LJ).obj Y)) e
  have heq (Y : D) : E Y ∘ homotopyLimitMap W L LJ c =
      homotopyLimitMap W L LJ ((Cone.postcompose τ).obj c) := by
    funext f
    simp only [Function.comp_apply, E, e, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp]
    exact (homotopyLimitMap_postcompose W L LJ τ c f).symm
  constructor
  · intro h Y
    apply (Equiv.comp_bijective (homotopyLimitMap W L LJ c) (E Y)).mp
    rw [heq]
    exact h Y
  · intro h Y
    rw [← heq]
    exact (Equiv.comp_bijective (homotopyLimitMap W L LJ c) (E Y)).mpr (h Y)

/-- The localized legs of a cone extended by a map into its point. -/
lemma homotopyLimitConeπ_extend {F : J ⥤ C} (c : Cone F) {X : C}
    (w : X ⟶ c.pt) :
    homotopyLimitConeπ W L LJ (c.extend w) =
      (homotopyConst W L LJ).map (L.map w) ≫ homotopyLimitConeπ W L LJ c := by
  have h := (homotopyConstFac W L LJ).hom.naturality w
  simp only [Functor.comp_map] at h
  simp only [homotopyLimitConeπ, Cone.extend]
  -- Extending a cone precomposes its legs with the constant image of `w`.
  rw [LJ.map_comp]
  simp only [← Category.assoc, h]

/-- The Hom map of a cone extended by a map into its point. -/
lemma homotopyLimitMap_extend {F : J ⥤ C} (c : Cone F) {X : C}
    (w : X ⟶ c.pt) {Y : D} (f : Y ⟶ L.obj X) :
    homotopyLimitMap W L LJ (c.extend w) f = homotopyLimitMap W L LJ c (f ≫ L.map w) := by
  unfold homotopyLimitMap
  rw [homotopyLimitConeπ_extend]
  simp [Functor.map_comp, Category.assoc]

/-- The homotopy-limit property is invariant under weak equivalences into the cone point. -/
theorem isHomotopyLimitCone_extend_iff {F : J ⥤ C} (c : Cone F) {X : C}
    (w : X ⟶ c.pt) (hw : W w) :
    IsHomotopyLimitCone W L LJ (c.extend w) ↔ IsHomotopyLimitCone W L LJ c := by
  let e := Localization.isoOfHom L W w hw
  let E := fun Y : D ↦ Iso.homCongr (Iso.refl Y) e.symm
  have heq (Y : D) : homotopyLimitMap W L LJ (c.extend w) ∘ E Y =
      homotopyLimitMap W L LJ c := by
    funext f
    simp only [Function.comp_apply, E, e, Iso.homCongr_apply, Iso.refl_inv,
      Iso.symm_hom, Category.id_comp, homotopyLimitMap_extend]
    rw [Category.assoc, Localization.isoOfHom_inv_hom_id L W w hw, Category.comp_id]
  constructor
  · intro h Y
    rw [← heq]
    exact (Equiv.bijective_comp (E Y) (homotopyLimitMap W L LJ (c.extend w))).mpr (h Y)
  · intro h Y
    apply (Equiv.bijective_comp (E Y) (homotopyLimitMap W L LJ (c.extend w))).mp
    rw [heq]
    exact h Y

/-- Precomposition respects composition of maps into a homotopy-limit point. -/
lemma homotopyLimitMap_comp {F : J ⥤ C} (c : Cone F) {Y Z : D}
    (f : Y ⟶ L.obj c.pt) (g : Z ⟶ Y) :
    homotopyLimitMap W L LJ c (g ≫ f) =
      (homotopyConst W L LJ).map g ≫ homotopyLimitMap W L LJ c f := by
  simp [homotopyLimitMap, Category.assoc]

/-- Precomposition with the identity returns the localized cone legs. -/
lemma homotopyLimitMap_id {F : J ⥤ C} (c : Cone F) :
    homotopyLimitMap W L LJ c (𝟙 (L.obj c.pt)) = homotopyLimitConeπ W L LJ c := by
  simp [homotopyLimitMap]

namespace IsHomotopyLimitCone

variable {F : J ⥤ C} {c c' : Cone F}

/-- The canonical map to another cone, induced by a homotopy-limit universal property. -/
def compare (h : IsHomotopyLimitCone W L LJ c) (d : Cone F) :
    L.obj d.pt ⟶ L.obj c.pt :=
  lift W L LJ h (homotopyLimitConeπ W L LJ d)

/-- The canonical comparison is compatible with the localized cone legs. -/
lemma compare_comp_coneπ (h : IsHomotopyLimitCone W L LJ c) (d : Cone F) :
    (homotopyConst W L LJ).map (compare W L LJ h d) ≫
      homotopyLimitConeπ W L LJ c = homotopyLimitConeπ W L LJ d :=
  lift_spec W L LJ h _

/-- The canonical comparisons between two exhibited homotopy limits compose to the identity. -/
lemma compare_comp_compare (h : IsHomotopyLimitCone W L LJ c)
    (h' : IsHomotopyLimitCone W L LJ c') :
    compare W L LJ h' c ≫ compare W L LJ h c' = 𝟙 (L.obj c.pt) := by
  apply (h _).injective
  rw [homotopyLimitMap_comp, homotopyLimitMap_id, homotopyLimitMap,
    compare_comp_coneπ, compare_comp_coneπ]

/-- The canonical isomorphism between the localized points of two homotopy-limit cones. -/
def comparisonIso (h : IsHomotopyLimitCone W L LJ c)
    (h' : IsHomotopyLimitCone W L LJ c') : L.obj c.pt ≅ L.obj c'.pt where
  hom := compare W L LJ h' c
  inv := compare W L LJ h c'
  hom_inv_id := compare_comp_compare W L LJ h h'
  inv_hom_id := compare_comp_compare W L LJ h' h

/-- The forward comparison isomorphism is compatible with the localized cone legs. -/
lemma comparisonIso_hom_comp_coneπ (h : IsHomotopyLimitCone W L LJ c)
    (h' : IsHomotopyLimitCone W L LJ c') :
    (homotopyConst W L LJ).map (comparisonIso W L LJ h h').hom ≫
      homotopyLimitConeπ W L LJ c' = homotopyLimitConeπ W L LJ c :=
  compare_comp_coneπ W L LJ h' c

/-- The inverse comparison isomorphism is compatible with the localized cone legs. -/
lemma comparisonIso_inv_comp_coneπ (h : IsHomotopyLimitCone W L LJ c)
    (h' : IsHomotopyLimitCone W L LJ c') :
    (homotopyConst W L LJ).map (comparisonIso W L LJ h h').inv ≫
      homotopyLimitConeπ W L LJ c = homotopyLimitConeπ W L LJ c' :=
  compare_comp_coneπ W L LJ h c'

/-- A map compatible with both cones is the canonical comparison. -/
lemma eq_compare_of_comp_coneπ (h : IsHomotopyLimitCone W L LJ c) (d : Cone F)
    (f : L.obj d.pt ⟶ L.obj c.pt)
    (hf : (homotopyConst W L LJ).map f ≫ homotopyLimitConeπ W L LJ c =
      homotopyLimitConeπ W L LJ d) :
    f = compare W L LJ h d := by
  apply (h _).injective
  exact hf.trans (compare_comp_coneπ W L LJ h d).symm

/-- The comparison isomorphism is the unique isomorphism compatible with both cones. -/
lemma comparisonIso_unique (h : IsHomotopyLimitCone W L LJ c)
    (h' : IsHomotopyLimitCone W L LJ c') (e : L.obj c.pt ≅ L.obj c'.pt)
    (he : (homotopyConst W L LJ).map e.hom ≫ homotopyLimitConeπ W L LJ c' =
      homotopyLimitConeπ W L LJ c) :
    e = comparisonIso W L LJ h h' := by
  apply Iso.ext
  exact eq_compare_of_comp_coneπ W L LJ h' c e.hom he

end IsHomotopyLimitCone

end CategoryTheory.Localization
