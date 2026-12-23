/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Localization.HomotopyColimits

-- The private bodies are used only to establish the public computation rules below.
import all TauCeti.CategoryTheory.Localization.HomotopyColimits

/-!
# Invariance and uniqueness of homotopy-colimit cocones

This file proves the three assertions in ModelCategories §3.1.2. A levelwise weak equivalence
`τ : F ⟶ G` transports a cocone on `G` to a cocone on `F` by precomposition. The universal property
is invariant under this operation and under extension by a weak equivalence out of the cocone point.
Two cocones on the same diagram which exhibit homotopy colimits determine a canonical isomorphism
between their localized points, compatible with both cocones.

For the invariance results, the proof is first made in the canonical localizations `W.Q` and
`(W.functorCategory J).Q`, using the Hom equivalences induced by the localized isomorphisms. The
general statements then follow from the localization-independence theorem of §3.1.1. Uniqueness is
proved directly from the universal Hom bijections.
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

/-- Localized cocone legs are functorial under precomposition by a diagram morphism. -/
lemma homotopyColimitCoconeι_precompose {F G : J ⥤ C} (τ : F ⟶ G) (c : Cocone G) :
    homotopyColimitCoconeι W L LJ ((Cocone.precompose τ).obj c) =
      LJ.map τ ≫ homotopyColimitCoconeι W L LJ c := by
  simp [homotopyColimitCoconeι, Category.assoc]

/-- Localized cocone legs are functorial under extending the cocone point. -/
lemma homotopyColimitCoconeι_extend {F : J ⥤ C} (c : Cocone F) {X : C} (f : c.pt ⟶ X) :
    homotopyColimitCoconeι W L LJ (c.extend f) =
      homotopyColimitCoconeι W L LJ c ≫ (homotopyConst W L LJ).map (L.map f) := by
  have hf := (homotopyConstFac W L LJ).inv.naturality f
  simp only [Functor.comp_map] at hf
  simp only [homotopyColimitCoconeι, Cocone.extend_pt, Cocone.extend_ι,
    Functor.map_comp, Category.assoc]
  rw [hf]

/-- The homotopy-colimit Hom map for a precomposed cocone is precomposition on its target. -/
lemma homotopyColimitMap_precompose {F G : J ⥤ C} (τ : F ⟶ G) (c : Cocone G)
    {Y : D} (f : L.obj c.pt ⟶ Y) :
    homotopyColimitMap W L LJ ((Cocone.precompose τ).obj c) f =
      LJ.map τ ≫ homotopyColimitMap W L LJ c f := by
  simp [homotopyColimitMap, homotopyColimitCoconeι_precompose, Category.assoc]

/-- The Hom map for an extended cocone precomposes its input by the localized extension map. -/
lemma homotopyColimitMap_extend {F : J ⥤ C} (c : Cocone F) {X : C} (f : c.pt ⟶ X)
    {Y : D} (g : L.obj X ⟶ Y) :
    homotopyColimitMap W L LJ (c.extend f) g =
      homotopyColimitMap W L LJ c (L.map f ≫ g) := by
  simp [homotopyColimitMap, homotopyColimitCoconeι_extend, Category.assoc]

/-- Canonical-localization form of invariance under a levelwise weak equivalence. -/
lemma isHomotopyColimitCocone_precompose_iff_canonical {F G : J ⥤ C} (τ : F ⟶ G)
    (hτ : W.functorCategory J τ) (c : Cocone G) :
    IsHomotopyColimitCocone W W.Q (W.functorCategory J).Q
        ((Cocone.precompose τ).obj c) ↔
      IsHomotopyColimitCocone W W.Q (W.functorCategory J).Q c := by
  unfold IsHomotopyColimitCocone
  apply forall_congr'
  intro Y
  let e := (Localization.isoOfHom (W.functorCategory J).Q
    (W.functorCategory J) τ hτ).symm.homCongr
      (Iso.refl ((homotopyConst W W.Q (W.functorCategory J).Q).obj Y))
  have heq : homotopyColimitMap W W.Q (W.functorCategory J).Q
      ((Cocone.precompose τ).obj c) =
      e ∘ homotopyColimitMap W W.Q (W.functorCategory J).Q c := by
    funext f
    simp [e, homotopyColimitMap_precompose]
  rw [heq]
  exact Equiv.comp_bijective _ _

/-- The homotopy-colimit property is invariant under levelwise weak equivalence of diagrams. -/
theorem isHomotopyColimitCocone_precompose_iff {F G : J ⥤ C} (τ : F ⟶ G)
    (hτ : W.functorCategory J τ) (c : Cocone G) :
    IsHomotopyColimitCocone W L LJ ((Cocone.precompose τ).obj c) ↔
      IsHomotopyColimitCocone W L LJ c := by
  constructor
  · intro h
    have hQ := h.transport W L W.Q LJ (W.functorCategory J).Q _
    exact ((isHomotopyColimitCocone_precompose_iff_canonical W τ hτ c).mp hQ).transport
      W W.Q L (W.functorCategory J).Q LJ c
  · intro h
    have hQ := h.transport W L W.Q LJ (W.functorCategory J).Q c
    exact ((isHomotopyColimitCocone_precompose_iff_canonical W τ hτ c).mpr hQ).transport
      W W.Q L (W.functorCategory J).Q LJ _

/-- Canonical-localization form of invariance under a weak equivalence out of the point. -/
lemma isHomotopyColimitCocone_extend_iff_canonical {F : J ⥤ C} (c : Cocone F)
    {X : C} (f : c.pt ⟶ X) (hf : W f) :
    IsHomotopyColimitCocone W W.Q (W.functorCategory J).Q (c.extend f) ↔
      IsHomotopyColimitCocone W W.Q (W.functorCategory J).Q c := by
  unfold IsHomotopyColimitCocone
  apply forall_congr'
  intro Y
  let e := (Localization.isoOfHom W.Q W f hf).symm.homCongr (Iso.refl Y)
  have heq : homotopyColimitMap W W.Q (W.functorCategory J).Q (c.extend f) =
      homotopyColimitMap W W.Q (W.functorCategory J).Q c ∘ e := by
    funext g
    simp [e, homotopyColimitMap_extend]
  rw [heq]
  exact Equiv.bijective_comp _ _

/-- The homotopy-colimit property is invariant under a weak equivalence out of the cocone point. -/
theorem isHomotopyColimitCocone_extend_iff {F : J ⥤ C} (c : Cocone F)
    {X : C} (f : c.pt ⟶ X) (hf : W f) :
    IsHomotopyColimitCocone W L LJ (c.extend f) ↔ IsHomotopyColimitCocone W L LJ c := by
  constructor
  · intro h
    have hQ := h.transport W L W.Q LJ (W.functorCategory J).Q _
    exact ((isHomotopyColimitCocone_extend_iff_canonical W c f hf).mp hQ).transport
      W W.Q L (W.functorCategory J).Q LJ c
  · intro h
    have hQ := h.transport W L W.Q LJ (W.functorCategory J).Q c
    exact ((isHomotopyColimitCocone_extend_iff_canonical W c f hf).mpr hQ).transport
      W W.Q L (W.functorCategory J).Q LJ _

/-- The canonical localized isomorphism between two exhibited homotopy-colimit cocones. -/
def homotopyColimitIso {F : J ⥤ C} {c c' : Cocone F}
    (h : IsHomotopyColimitCocone W L LJ c) (h' : IsHomotopyColimitCocone W L LJ c') :
    L.obj c.pt ≅ L.obj c'.pt where
  hom := h.desc W L LJ (homotopyColimitCoconeι W L LJ c')
  inv := h'.desc W L LJ (homotopyColimitCoconeι W L LJ c)
  hom_inv_id := by
    have hh := h.desc_spec W L LJ (homotopyColimitCoconeι W L LJ c')
    have hh' := h'.desc_spec W L LJ (homotopyColimitCoconeι W L LJ c)
    simp only [homotopyColimitMap] at hh hh'
    apply (h _).1
    simp only [homotopyColimitMap, Functor.map_comp, Functor.map_id, Category.comp_id]
    rw [← Category.assoc, hh, hh']
  inv_hom_id := by
    have hh := h.desc_spec W L LJ (homotopyColimitCoconeι W L LJ c')
    have hh' := h'.desc_spec W L LJ (homotopyColimitCoconeι W L LJ c)
    simp only [homotopyColimitMap] at hh hh'
    apply (h' _).1
    simp only [homotopyColimitMap, Functor.map_comp, Functor.map_id, Category.comp_id]
    rw [← Category.assoc, hh', hh]

/-- The forward comparison map is compatible with the two localized cocones. -/
@[simp] lemma homotopyColimitIso_hom_spec {F : J ⥤ C} {c c' : Cocone F}
    (h : IsHomotopyColimitCocone W L LJ c) (h' : IsHomotopyColimitCocone W L LJ c') :
    homotopyColimitCoconeι W L LJ c ≫
        (homotopyConst W L LJ).map (homotopyColimitIso W L LJ h h').hom =
      homotopyColimitCoconeι W L LJ c' :=
  h.desc_spec W L LJ _

/-- The inverse comparison map is compatible with the two localized cocones. -/
@[simp] lemma homotopyColimitIso_inv_spec {F : J ⥤ C} {c c' : Cocone F}
    (h : IsHomotopyColimitCocone W L LJ c) (h' : IsHomotopyColimitCocone W L LJ c') :
    homotopyColimitCoconeι W L LJ c' ≫
        (homotopyConst W L LJ).map (homotopyColimitIso W L LJ h h').inv =
      homotopyColimitCoconeι W L LJ c :=
  h'.desc_spec W L LJ _

/-- A map between localized points is the canonical comparison when it respects the cocones. -/
lemma homotopyColimitIso_hom_eq {F : J ⥤ C} {c c' : Cocone F}
    (h : IsHomotopyColimitCocone W L LJ c) (h' : IsHomotopyColimitCocone W L LJ c')
    (f : L.obj c.pt ⟶ L.obj c'.pt)
    (hf : homotopyColimitCoconeι W L LJ c ≫ (homotopyConst W L LJ).map f =
      homotopyColimitCoconeι W L LJ c') :
    f = (homotopyColimitIso W L LJ h h').hom := by
  apply (h _).1
  exact hf.trans (homotopyColimitIso_hom_spec W L LJ h h').symm

end CategoryTheory.Localization
