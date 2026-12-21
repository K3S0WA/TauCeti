/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.Limits.Cones
public import Mathlib.CategoryTheory.Localization.Predicate

/-!
# Homotopy colimits and limits

This file defines homotopy colimit cocones and homotopy limit cones for a diagram in a category
with weak equivalences. The universal properties are formulated in arbitrary chosen localizations
of the original category and of its diagram category. The corresponding Hom maps use the exact
images of the given cocone or cone, together with the factorization isomorphism for the localized
constant-diagram functor.

## Main results

* `IsHomotopyColimit` and `IsHomotopyLimit` give the two universal properties.
* `isHomotopyColimit_iff_exists_unique` and `isHomotopyLimit_iff_exists_unique` give their
  unique-factorization formulations.
* `isHomotopyColimit_iff_uniq` and `isHomotopyLimit_iff_uniq` prove independence of both
  localization choices.
-/

public section

namespace CategoryTheory

open Limits

namespace Localization

universe uJ

variable {C D : Type*} [Category* C] [Category* D]
variable {J : Type uJ} [SmallCategory J] (L : C ⥤ D) (W : MorphismProperty C)
variable [L.IsLocalization W]
variable {DJ : Type*} [Category* DJ] (LJ : (J ⥤ C) ⥤ DJ)
variable [LJ.IsLocalization (W.functorCategory J)]

/-- The constant-diagram functor followed by localization of the diagram category inverts the
original weak equivalences. -/
lemma isInvertedBy_const_comp :
    W.IsInvertedBy ((Functor.const J (C := C)) ⋙ LJ) := by
  intro X Y f hf
  exact Localization.inverts LJ (W.functorCategory J) _ (fun _ ↦ hf)

/-- The constant-diagram functor between homotopy categories, induced by localization. -/
noncomputable def homotopyConst : D ⥤ DJ :=
  Localization.lift ((Functor.const J (C := C)) ⋙ LJ) (isInvertedBy_const_comp W LJ) L

/-- The factorization isomorphism exhibiting `homotopyConst` as a localization lift. -/
noncomputable def homotopyConstFac :
    L ⋙ homotopyConst (L := L) (W := W) (LJ := LJ) ≅ (Functor.const J (C := C)) ⋙ LJ :=
  Localization.fac _ _ _

variable {F : J ⥤ C}

/-- The action on maps into `Y` of a candidate homotopy-colimit cocone. -/
noncomputable def homotopyColimitHom (c : Cocone F) {Y : D} (f : L.obj c.pt ⟶ Y) :
    LJ.obj F ⟶ (homotopyConst (L := L) (W := W) (LJ := LJ)).obj Y :=
  LJ.map c.ι ≫ (homotopyConstFac (L := L) (W := W) (LJ := LJ)).inv.app c.pt ≫
    (homotopyConst (L := L) (W := W) (LJ := LJ)).map f

/-- The action on maps out of `Y` of a candidate homotopy-limit cone. -/
noncomputable def homotopyLimitHom (c : Cone F) {Y : D} (f : Y ⟶ L.obj c.pt) :
    (homotopyConst (L := L) (W := W) (LJ := LJ)).obj Y ⟶ LJ.obj F :=
  (homotopyConst (L := L) (W := W) (LJ := LJ)).map f ≫
    (homotopyConstFac (L := L) (W := W) (LJ := LJ)).hom.app c.pt ≫ LJ.map c.π

/-- A cocone exhibits its point as a homotopy colimit when composition with its image induces
all the expected bijections in the two homotopy categories. -/
def IsHomotopyColimit (c : Cocone F) : Prop :=
  ∀ Y : D, Function.Bijective (homotopyColimitHom (L := L) (W := W) (LJ := LJ) c (Y := Y))

/-- A cone exhibits its point as a homotopy limit when composition with its image induces all
the expected bijections in the two homotopy categories. -/
def IsHomotopyLimit (c : Cone F) : Prop :=
  ∀ Y : D, Function.Bijective (homotopyLimitHom (L := L) (W := W) (LJ := LJ) c (Y := Y))

/-- Unique factorization through a homotopy-colimit cocone. -/
theorem isHomotopyColimit_iff_exists_unique (c : Cocone F) :
    IsHomotopyColimit L W LJ c ↔ ∀ (Y : D) (α : LJ.obj F ⟶
      (homotopyConst (L := L) (W := W) (LJ := LJ)).obj Y),
      ∃! f : L.obj c.pt ⟶ Y,
        homotopyColimitHom (L := L) (W := W) (LJ := LJ) c f = α := by
  constructor
  · intro hc Y α
    obtain ⟨f, hf⟩ := (hc Y).2 α
    exact ⟨f, hf, fun g hg ↦ (hc Y).1 (hg.trans hf.symm)⟩
  · intro hc Y
    constructor
    · intro f g hfg
      obtain ⟨f', hf', hunique⟩ := hc Y (homotopyColimitHom
        (L := L) (W := W) (LJ := LJ) c f)
      rw [hunique f rfl, hunique g hfg.symm]
    · intro α
      obtain ⟨f, hf, _⟩ := hc Y α
      exact ⟨f, hf⟩

/-- Unique factorization through a homotopy-limit cone. -/
theorem isHomotopyLimit_iff_exists_unique (c : Cone F) :
    IsHomotopyLimit L W LJ c ↔ ∀ (Y : D) (α :
      (homotopyConst (L := L) (W := W) (LJ := LJ)).obj Y ⟶ LJ.obj F),
      ∃! f : Y ⟶ L.obj c.pt,
        homotopyLimitHom (L := L) (W := W) (LJ := LJ) c f = α := by
  constructor
  · intro hc Y α
    obtain ⟨f, hf⟩ := (hc Y).2 α
    exact ⟨f, hf, fun g hg ↦ (hc Y).1 (hg.trans hf.symm)⟩
  · intro hc Y
    constructor
    · intro f g hfg
      obtain ⟨f', hf', hunique⟩ := hc Y (homotopyLimitHom
        (L := L) (W := W) (LJ := LJ) c f)
      rw [hunique f rfl, hunique g hfg.symm]
    · intro α
      obtain ⟨f, hf, _⟩ := hc Y α
      exact ⟨f, hf⟩

/-- The map induced by a homotopy-colimit cocone. -/
noncomputable def homotopyColimitDesc {c : Cocone F}
    (hc : IsHomotopyColimit L W LJ c) {Y : D}
    (α : LJ.obj F ⟶ (homotopyConst (L := L) (W := W) (LJ := LJ)).obj Y) :
    L.obj c.pt ⟶ Y :=
  Classical.choose ((hc Y).2 α)

@[simp]
lemma homotopyColimitHom_desc {c : Cocone F}
    (hc : IsHomotopyColimit L W LJ c) {Y : D}
    (α : LJ.obj F ⟶ (homotopyConst (L := L) (W := W) (LJ := LJ)).obj Y) :
    homotopyColimitHom (L := L) (W := W) (LJ := LJ) c
      (homotopyColimitDesc L W LJ hc α) = α :=
  Classical.choose_spec ((hc Y).2 α)

lemma homotopyColimitDesc_unique {c : Cocone F}
    (hc : IsHomotopyColimit L W LJ c) {Y : D}
    (α : LJ.obj F ⟶ (homotopyConst (L := L) (W := W) (LJ := LJ)).obj Y)
    (f : L.obj c.pt ⟶ Y)
    (hf : homotopyColimitHom (L := L) (W := W) (LJ := LJ) c f = α) :
    f = homotopyColimitDesc L W LJ hc α :=
  (hc Y).1 (hf.trans (homotopyColimitHom_desc L W LJ hc α).symm)

/-- The map induced by a homotopy-limit cone. -/
noncomputable def homotopyLimitLift {c : Cone F}
    (hc : IsHomotopyLimit L W LJ c) {Y : D}
    (α : (homotopyConst (L := L) (W := W) (LJ := LJ)).obj Y ⟶ LJ.obj F) :
    Y ⟶ L.obj c.pt :=
  Classical.choose ((hc Y).2 α)

@[simp]
lemma homotopyLimitHom_lift {c : Cone F}
    (hc : IsHomotopyLimit L W LJ c) {Y : D}
    (α : (homotopyConst (L := L) (W := W) (LJ := LJ)).obj Y ⟶ LJ.obj F) :
    homotopyLimitHom (L := L) (W := W) (LJ := LJ) c
      (homotopyLimitLift L W LJ hc α) = α :=
  Classical.choose_spec ((hc Y).2 α)

lemma homotopyLimitLift_unique {c : Cone F}
    (hc : IsHomotopyLimit L W LJ c) {Y : D}
    (α : (homotopyConst (L := L) (W := W) (LJ := LJ)).obj Y ⟶ LJ.obj F)
    (f : Y ⟶ L.obj c.pt)
    (hf : homotopyLimitHom (L := L) (W := W) (LJ := LJ) c f = α) :
    f = homotopyLimitLift L W LJ hc α :=
  (hc Y).1 (hf.trans (homotopyLimitHom_lift L W LJ hc α).symm)

section LocalizationIndependence

variable {D₁ D₂ DJ₁ DJ₂ : Type*} [Category* D₁] [Category* D₂]
  [Category* DJ₁] [Category* DJ₂]

/-- Compatibility of the localized constant-diagram functors with the canonical equivalences
between two choices of localizations. -/
noncomputable def homotopyConstUniqIso
    (L₁ : C ⥤ D₁) (L₂ : C ⥤ D₂) (W : MorphismProperty C)
    [L₁.IsLocalization W] [L₂.IsLocalization W]
    (LJ₁ : (J ⥤ C) ⥤ DJ₁) (LJ₂ : (J ⥤ C) ⥤ DJ₂)
    [LJ₁.IsLocalization (W.functorCategory J)]
    [LJ₂.IsLocalization (W.functorCategory J)] :
    (uniq L₁ L₂ W).functor ⋙ homotopyConst (L := L₂) (W := W) (LJ := LJ₂) ≅
      homotopyConst (L := L₁) (W := W) (LJ := LJ₁) ⋙
        (uniq LJ₁ LJ₂ (W.functorCategory J)).functor := by
  refine Localization.liftNatIso L₁ W _ _ _ _ (calc
    L₁ ⋙ ((uniq L₁ L₂ W).functor ⋙
        homotopyConst (L := L₂) (W := W) (LJ := LJ₂)) ≅
      (L₁ ⋙ (uniq L₁ L₂ W).functor) ⋙
        homotopyConst (L := L₂) (W := W) (LJ := LJ₂) :=
      (Functor.associator _ _ _).symm
    _ ≅ L₂ ⋙ homotopyConst (L := L₂) (W := W) (LJ := LJ₂) :=
      Functor.isoWhiskerRight (compUniqFunctor L₁ L₂ W) _
    _ ≅ (Functor.const J (C := C)) ⋙ LJ₂ :=
      homotopyConstFac (L := L₂) (W := W) (LJ := LJ₂)
    _ ≅ (Functor.const J (C := C)) ⋙
        (LJ₁ ⋙ (uniq LJ₁ LJ₂ (W.functorCategory J)).functor) :=
      Functor.isoWhiskerLeft _ (compUniqFunctor LJ₁ LJ₂ (W.functorCategory J)).symm
    _ ≅ ((Functor.const J (C := C)) ⋙ LJ₁) ⋙
        (uniq LJ₁ LJ₂ (W.functorCategory J)).functor :=
      (Functor.associator _ _ _).symm
    _ ≅ (L₁ ⋙ homotopyConst (L := L₁) (W := W) (LJ := LJ₁)) ⋙
        (uniq LJ₁ LJ₂ (W.functorCategory J)).functor :=
      Functor.isoWhiskerRight
        (homotopyConstFac (L := L₁) (W := W) (LJ := LJ₁)).symm _
    _ ≅ L₁ ⋙ (homotopyConst (L := L₁) (W := W) (LJ := LJ₁) ⋙
        (uniq LJ₁ LJ₂ (W.functorCategory J)).functor) :=
      Functor.associator _ _ _)


/-- On an object coming from `C`, the compatibility isomorphism is the expected composite of
localization comparison maps and factorization isomorphisms. -/
@[simp]
lemma homotopyConstUniqIso_hom_app
    (L₁ : C ⥤ D₁) (L₂ : C ⥤ D₂) (W : MorphismProperty C)
    [L₁.IsLocalization W] [L₂.IsLocalization W]
    (LJ₁ : (J ⥤ C) ⥤ DJ₁) (LJ₂ : (J ⥤ C) ⥤ DJ₂)
    [LJ₁.IsLocalization (W.functorCategory J)]
    [LJ₂.IsLocalization (W.functorCategory J)] (X : C) :
    (homotopyConstUniqIso L₁ L₂ W LJ₁ LJ₂).hom.app (L₁.obj X) =
      (homotopyConst (L := L₂) (W := W) (LJ := LJ₂)).map
          ((compUniqFunctor L₁ L₂ W).hom.app X) ≫
        (homotopyConstFac (L := L₂) (W := W) (LJ := LJ₂)).hom.app X ≫
        (compUniqFunctor LJ₁ LJ₂ (W.functorCategory J)).inv.app
          ((Functor.const J (C := C)).obj X) ≫
        (uniq LJ₁ LJ₂ (W.functorCategory J)).functor.map
          ((homotopyConstFac (L := L₁) (W := W) (LJ := LJ₁)).inv.app X) := by
  simp [homotopyConstUniqIso]


/-- The equivalence on maps induced by the canonical equivalences of localizations. -/
noncomputable def homotopyColimitDomainUniqEquiv
    (L₁ : C ⥤ D₁) (L₂ : C ⥤ D₂) (W : MorphismProperty C)
    [L₁.IsLocalization W] [L₂.IsLocalization W] (X : C) (Y : D₁) :
    (L₁.obj X ⟶ Y) ≃ (L₂.obj X ⟶ (uniq L₁ L₂ W).functor.obj Y) :=
  (uniq L₁ L₂ W).fullyFaithfulFunctor.homEquiv.trans
    (Iso.homCongr ((compUniqFunctor L₁ L₂ W).app X) (Iso.refl _))

/-- The equivalence on diagram-category maps induced by the canonical equivalences of
localizations. -/
noncomputable def homotopyColimitCodomainUniqEquiv
    (L₁ : C ⥤ D₁) (L₂ : C ⥤ D₂) (W : MorphismProperty C)
    [L₁.IsLocalization W] [L₂.IsLocalization W]
    (LJ₁ : (J ⥤ C) ⥤ DJ₁) (LJ₂ : (J ⥤ C) ⥤ DJ₂)
    [LJ₁.IsLocalization (W.functorCategory J)]
    [LJ₂.IsLocalization (W.functorCategory J)] (F : J ⥤ C) (Y : D₁) :
    (LJ₁.obj F ⟶ (homotopyConst (L := L₁) (W := W) (LJ := LJ₁)).obj Y) ≃
      (LJ₂.obj F ⟶ (homotopyConst (L := L₂) (W := W) (LJ := LJ₂)).obj
        ((uniq L₁ L₂ W).functor.obj Y)) :=
  (uniq LJ₁ LJ₂ (W.functorCategory J)).fullyFaithfulFunctor.homEquiv.trans
    (Iso.homCongr ((compUniqFunctor LJ₁ LJ₂ (W.functorCategory J)).app F)
      ((homotopyConstUniqIso L₁ L₂ W LJ₁ LJ₂).symm.app Y))

/-- The candidate homotopy-colimit maps commute with the canonical equivalences between any two
choices of localizations. -/
lemma homotopyColimitHom_uniq
    (L₁ : C ⥤ D₁) (L₂ : C ⥤ D₂) (W : MorphismProperty C)
    [L₁.IsLocalization W] [L₂.IsLocalization W]
    (LJ₁ : (J ⥤ C) ⥤ DJ₁) (LJ₂ : (J ⥤ C) ⥤ DJ₂)
    [LJ₁.IsLocalization (W.functorCategory J)]
    [LJ₂.IsLocalization (W.functorCategory J)] {F : J ⥤ C} (c : Cocone F)
    {Y : D₁} (f : L₁.obj c.pt ⟶ Y) :
    homotopyColimitHom (L := L₂) (W := W) (LJ := LJ₂) c
        (homotopyColimitDomainUniqEquiv L₁ L₂ W c.pt Y f) =
      homotopyColimitCodomainUniqEquiv L₁ L₂ W LJ₁ LJ₂ F Y
        (homotopyColimitHom (L := L₁) (W := W) (LJ := LJ₁) c f) := by
  simp only [homotopyColimitHom, homotopyColimitDomainUniqEquiv,
    homotopyColimitCodomainUniqEquiv, Equiv.trans_apply, Functor.FullyFaithful.homEquiv_apply,
    Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, Functor.map_comp,
    Iso.app_hom, Iso.app_inv, Iso.symm_hom]
  rw [← Functor.comp_map]
  rw [← NatIso.naturality_2 (homotopyConstUniqIso L₁ L₂ W LJ₁ LJ₂) f]
  rw [homotopyConstUniqIso_hom_app]
  simp only [Functor.comp_map, Category.assoc, ← Functor.map_comp_assoc,
    Iso.inv_hom_id_app, Functor.map_id, Category.id_comp, Iso.inv_hom_id_app_assoc]
  rw [← cancel_epi ((compUniqFunctor LJ₁ LJ₂ (W.functorCategory J)).hom.app F)]
  rw [NatIso.naturality_2_assoc (compUniqFunctor LJ₁ LJ₂
    (W.functorCategory J)) c.ι]
  simp


/-- Transport of the homotopy-colimit bijection to an essential image of the canonical
equivalence. -/
lemma homotopyColimitHom_bijective_uniq
    (L₁ : C ⥤ D₁) (L₂ : C ⥤ D₂) (W : MorphismProperty C)
    [L₁.IsLocalization W] [L₂.IsLocalization W]
    (LJ₁ : (J ⥤ C) ⥤ DJ₁) (LJ₂ : (J ⥤ C) ⥤ DJ₂)
    [LJ₁.IsLocalization (W.functorCategory J)]
    [LJ₂.IsLocalization (W.functorCategory J)] {F : J ⥤ C} (c : Cocone F)
    (hc : IsHomotopyColimit L₁ W LJ₁ c) (Y : D₁) :
    Function.Bijective (homotopyColimitHom (L := L₂) (W := W) (LJ := LJ₂) c
      (Y := (uniq L₁ L₂ W).functor.obj Y)) := by
  let eD := homotopyColimitDomainUniqEquiv L₁ L₂ W c.pt Y
  let eC := homotopyColimitCodomainUniqEquiv L₁ L₂ W LJ₁ LJ₂ F Y
  let eH := Equiv.ofBijective (homotopyColimitHom (L := L₁) (W := W) (LJ := LJ₁) c
    (Y := Y)) (hc Y)
  let e := eD.symm.trans (eH.trans eC)
  have he (f : L₂.obj c.pt ⟶ (uniq L₁ L₂ W).functor.obj Y) :
      e f = homotopyColimitHom (L := L₂) (W := W) (LJ := LJ₂) c f := by
    dsimp [e, eH]
    rw [← homotopyColimitHom_uniq L₁ L₂ W LJ₁ LJ₂ c (eD.symm f)]
    simp [eD]
  have he' : (e : (L₂.obj c.pt ⟶ (uniq L₁ L₂ W).functor.obj Y) →
      (LJ₂.obj F ⟶ (homotopyConst (L := L₂) (W := W) (LJ := LJ₂)).obj
        ((uniq L₁ L₂ W).functor.obj Y))) =
      homotopyColimitHom (L := L₂) (W := W) (LJ := LJ₂) c := funext he
  rw [← he']
  exact e.bijective

/-- The homotopy-colimit property is independent of the localizations chosen for both the
original category and its diagram category. -/
theorem isHomotopyColimit_of_uniq
    (L₁ : C ⥤ D₁) (L₂ : C ⥤ D₂) (W : MorphismProperty C)
    [L₁.IsLocalization W] [L₂.IsLocalization W]
    (LJ₁ : (J ⥤ C) ⥤ DJ₁) (LJ₂ : (J ⥤ C) ⥤ DJ₂)
    [LJ₁.IsLocalization (W.functorCategory J)]
    [LJ₂.IsLocalization (W.functorCategory J)] {F : J ⥤ C} (c : Cocone F)
    (hc : IsHomotopyColimit L₁ W LJ₁ c) : IsHomotopyColimit L₂ W LJ₂ c := by
  intro Y₂
  let E := uniq L₁ L₂ W
  let Y₁ := E.functor.objPreimage Y₂
  let e : E.functor.obj Y₁ ≅ Y₂ := E.functor.objObjPreimageIso Y₂
  have h := homotopyColimitHom_bijective_uniq L₁ L₂ W LJ₁ LJ₂ c hc Y₁
  -- Expose the essential-image object chosen for `Y₂` in the transported bijection.
  change Function.Bijective (homotopyColimitHom (L := L₂) (W := W) (LJ := LJ₂) c
    (Y := E.functor.obj Y₁)) at h
  constructor
  · intro f g hfg
    rw [← cancel_mono e.inv]
    apply h.1
    simp only [homotopyColimitHom, Functor.map_comp] at hfg ⊢
    rw [reassoc_of% hfg]
  · intro α
    obtain ⟨f, hf⟩ := h.2 (α ≫ (homotopyConst (L := L₂) (W := W) (LJ := LJ₂)).map e.inv)
    refine ⟨f ≫ e.hom, ?_⟩
    simp only [homotopyColimitHom, Functor.map_comp] at hf ⊢
    rw [reassoc_of% hf]
    simp

/-- Equivalent formulations of localization independence for homotopy colimits. -/
theorem isHomotopyColimit_iff_uniq
    (L₁ : C ⥤ D₁) (L₂ : C ⥤ D₂) (W : MorphismProperty C)
    [L₁.IsLocalization W] [L₂.IsLocalization W]
    (LJ₁ : (J ⥤ C) ⥤ DJ₁) (LJ₂ : (J ⥤ C) ⥤ DJ₂)
    [LJ₁.IsLocalization (W.functorCategory J)]
    [LJ₂.IsLocalization (W.functorCategory J)] {F : J ⥤ C} (c : Cocone F) :
    IsHomotopyColimit L₁ W LJ₁ c ↔ IsHomotopyColimit L₂ W LJ₂ c :=
  ⟨isHomotopyColimit_of_uniq L₁ L₂ W LJ₁ LJ₂ c,
    isHomotopyColimit_of_uniq L₂ L₁ W LJ₂ LJ₁ c⟩


/-- The equivalence on maps into a cone point induced by the canonical equivalences of
localizations. -/
noncomputable def homotopyLimitDomainUniqEquiv
    (L₁ : C ⥤ D₁) (L₂ : C ⥤ D₂) (W : MorphismProperty C)
    [L₁.IsLocalization W] [L₂.IsLocalization W] (X : C) (Y : D₁) :
    (Y ⟶ L₁.obj X) ≃ ((uniq L₁ L₂ W).functor.obj Y ⟶ L₂.obj X) :=
  (uniq L₁ L₂ W).fullyFaithfulFunctor.homEquiv.trans
    (Iso.homCongr (Iso.refl _) ((compUniqFunctor L₁ L₂ W).app X))

/-- The equivalence on diagram-category maps out of a localized constant diagram. -/
noncomputable def homotopyLimitCodomainUniqEquiv
    (L₁ : C ⥤ D₁) (L₂ : C ⥤ D₂) (W : MorphismProperty C)
    [L₁.IsLocalization W] [L₂.IsLocalization W]
    (LJ₁ : (J ⥤ C) ⥤ DJ₁) (LJ₂ : (J ⥤ C) ⥤ DJ₂)
    [LJ₁.IsLocalization (W.functorCategory J)]
    [LJ₂.IsLocalization (W.functorCategory J)] (F : J ⥤ C) (Y : D₁) :
    ((homotopyConst (L := L₁) (W := W) (LJ := LJ₁)).obj Y ⟶ LJ₁.obj F) ≃
      ((homotopyConst (L := L₂) (W := W) (LJ := LJ₂)).obj
        ((uniq L₁ L₂ W).functor.obj Y) ⟶ LJ₂.obj F) :=
  (uniq LJ₁ LJ₂ (W.functorCategory J)).fullyFaithfulFunctor.homEquiv.trans
    (Iso.homCongr ((homotopyConstUniqIso L₁ L₂ W LJ₁ LJ₂).symm.app Y)
      ((compUniqFunctor LJ₁ LJ₂ (W.functorCategory J)).app F))

/-- The candidate homotopy-limit maps commute with the canonical equivalences between any two
choices of localizations. -/
lemma homotopyLimitHom_uniq
    (L₁ : C ⥤ D₁) (L₂ : C ⥤ D₂) (W : MorphismProperty C)
    [L₁.IsLocalization W] [L₂.IsLocalization W]
    (LJ₁ : (J ⥤ C) ⥤ DJ₁) (LJ₂ : (J ⥤ C) ⥤ DJ₂)
    [LJ₁.IsLocalization (W.functorCategory J)]
    [LJ₂.IsLocalization (W.functorCategory J)] {F : J ⥤ C} (c : Cone F)
    {Y : D₁} (f : Y ⟶ L₁.obj c.pt) :
    homotopyLimitHom (L := L₂) (W := W) (LJ := LJ₂) c
        (homotopyLimitDomainUniqEquiv L₁ L₂ W c.pt Y f) =
      homotopyLimitCodomainUniqEquiv L₁ L₂ W LJ₁ LJ₂ F Y
        (homotopyLimitHom (L := L₁) (W := W) (LJ := LJ₁) c f) := by
  simp only [homotopyLimitHom, homotopyLimitDomainUniqEquiv,
    homotopyLimitCodomainUniqEquiv, Equiv.trans_apply, Functor.FullyFaithful.homEquiv_apply,
    Iso.homCongr_apply, Iso.refl_inv, Category.id_comp, Functor.map_comp,
    Iso.app_hom, Iso.app_inv, Iso.symm_inv]
  rw [← Functor.comp_map (homotopyConst (L := L₁) (W := W) (LJ := LJ₁))
    (uniq LJ₁ LJ₂ (W.functorCategory J)).functor f]
  rw [← NatIso.naturality_1_assoc (homotopyConstUniqIso L₁ L₂ W LJ₁ LJ₂) f]
  simp only [Functor.comp_map, Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [homotopyConstUniqIso_hom_app]
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app_assoc]
  rw [← Functor.comp_map LJ₁ (uniq LJ₁ LJ₂ (W.functorCategory J)).functor c.π]
  rw [NatIso.naturality_1 (compUniqFunctor LJ₁ LJ₂ (W.functorCategory J)) c.π]


/-- Transport of the homotopy-limit bijection to an essential image of the canonical
equivalence. -/
lemma homotopyLimitHom_bijective_uniq
    (L₁ : C ⥤ D₁) (L₂ : C ⥤ D₂) (W : MorphismProperty C)
    [L₁.IsLocalization W] [L₂.IsLocalization W]
    (LJ₁ : (J ⥤ C) ⥤ DJ₁) (LJ₂ : (J ⥤ C) ⥤ DJ₂)
    [LJ₁.IsLocalization (W.functorCategory J)]
    [LJ₂.IsLocalization (W.functorCategory J)] {F : J ⥤ C} (c : Cone F)
    (hc : IsHomotopyLimit L₁ W LJ₁ c) (Y : D₁) :
    Function.Bijective (homotopyLimitHom (L := L₂) (W := W) (LJ := LJ₂) c
      (Y := (uniq L₁ L₂ W).functor.obj Y)) := by
  let eD := homotopyLimitDomainUniqEquiv L₁ L₂ W c.pt Y
  let eC := homotopyLimitCodomainUniqEquiv L₁ L₂ W LJ₁ LJ₂ F Y
  let eH := Equiv.ofBijective (homotopyLimitHom (L := L₁) (W := W) (LJ := LJ₁) c
    (Y := Y)) (hc Y)
  let e := eD.symm.trans (eH.trans eC)
  have he (f : (uniq L₁ L₂ W).functor.obj Y ⟶ L₂.obj c.pt) :
      e f = homotopyLimitHom (L := L₂) (W := W) (LJ := LJ₂) c f := by
    dsimp [e, eH]
    rw [← homotopyLimitHom_uniq L₁ L₂ W LJ₁ LJ₂ c (eD.symm f)]
    simp [eD]
  have he' : (e : ((uniq L₁ L₂ W).functor.obj Y ⟶ L₂.obj c.pt) →
      ((homotopyConst (L := L₂) (W := W) (LJ := LJ₂)).obj
        ((uniq L₁ L₂ W).functor.obj Y) ⟶ LJ₂.obj F)) =
      homotopyLimitHom (L := L₂) (W := W) (LJ := LJ₂) c := funext he
  rw [← he']
  exact e.bijective

/-- The homotopy-limit property is independent of the localizations chosen for both the
original category and its diagram category. -/
theorem isHomotopyLimit_of_uniq
    (L₁ : C ⥤ D₁) (L₂ : C ⥤ D₂) (W : MorphismProperty C)
    [L₁.IsLocalization W] [L₂.IsLocalization W]
    (LJ₁ : (J ⥤ C) ⥤ DJ₁) (LJ₂ : (J ⥤ C) ⥤ DJ₂)
    [LJ₁.IsLocalization (W.functorCategory J)]
    [LJ₂.IsLocalization (W.functorCategory J)] {F : J ⥤ C} (c : Cone F)
    (hc : IsHomotopyLimit L₁ W LJ₁ c) : IsHomotopyLimit L₂ W LJ₂ c := by
  intro Y₂
  let E := uniq L₁ L₂ W
  let Y₁ := E.functor.objPreimage Y₂
  let e : E.functor.obj Y₁ ≅ Y₂ := E.functor.objObjPreimageIso Y₂
  have h := homotopyLimitHom_bijective_uniq L₁ L₂ W LJ₁ LJ₂ c hc Y₁
  -- Expose the essential-image object chosen for `Y₂` in the transported bijection.
  change Function.Bijective (homotopyLimitHom (L := L₂) (W := W) (LJ := LJ₂) c
    (Y := E.functor.obj Y₁)) at h
  constructor
  · intro f g hfg
    rw [← cancel_epi e.hom]
    apply h.1
    simp only [homotopyLimitHom, Functor.map_comp, Category.assoc] at hfg ⊢
    rw [hfg]
  · intro α
    obtain ⟨f, hf⟩ := h.2 ((homotopyConst (L := L₂) (W := W) (LJ := LJ₂)).map e.hom ≫ α)
    refine ⟨e.inv ≫ f, ?_⟩
    simp only [homotopyLimitHom, Functor.map_comp, Category.assoc] at hf ⊢
    rw [hf]
    simp

/-- Equivalent formulations of localization independence for homotopy limits. -/
theorem isHomotopyLimit_iff_uniq
    (L₁ : C ⥤ D₁) (L₂ : C ⥤ D₂) (W : MorphismProperty C)
    [L₁.IsLocalization W] [L₂.IsLocalization W]
    (LJ₁ : (J ⥤ C) ⥤ DJ₁) (LJ₂ : (J ⥤ C) ⥤ DJ₂)
    [LJ₁.IsLocalization (W.functorCategory J)]
    [LJ₂.IsLocalization (W.functorCategory J)] {F : J ⥤ C} (c : Cone F) :
    IsHomotopyLimit L₁ W LJ₁ c ↔ IsHomotopyLimit L₂ W LJ₂ c :=
  ⟨isHomotopyLimit_of_uniq L₁ L₂ W LJ₁ LJ₂ c,
    isHomotopyLimit_of_uniq L₂ L₁ W LJ₂ LJ₁ c⟩

end LocalizationIndependence

end Localization

end CategoryTheory
