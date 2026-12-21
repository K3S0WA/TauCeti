/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.IsLimit
public import Mathlib.CategoryTheory.Localization.HomEquiv

/-!
# Homotopy colimit cocones and homotopy limit cones

Let `W` be a morphism property on a category `C`, let `J` be a small category, and localize the
functor category `J ⥤ C` at the objectwise morphisms in `W`. This file defines the universal
property of a homotopy colimit cocone and, dually, of a homotopy limit cone. The definition uses
morphisms in the localized diagram category itself, rather than an ordinary colimit or a
postcomposition localization of `J ⥤ C`.

The main results say that these universal properties do not depend on the choices of localization
of `C` and of `J ⥤ C`.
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

/-- The constant-diagram functor followed by localization inverts objectwise weak equivalences. -/
lemma isInvertedBy_const_comp :
    W.IsInvertedBy (Functor.const J ⋙ LJ) := by
  intro X Y f hf
  exact Localization.inverts LJ (W.functorCategory J) _ (fun _ ↦ hf)

/-- The constant-diagram functor between the localized categories. -/
def homotopyConst : D ⥤ DJ :=
  Localization.lift (Functor.const J ⋙ LJ) (isInvertedBy_const_comp W LJ) L

/-- The factorization identifying the localized constant-diagram functor on objects from `C`. -/
def homotopyConstFac : L ⋙ homotopyConst W L LJ ≅ Functor.const J ⋙ LJ :=
  Localization.fac _ _ _

/-- The legs in the localized diagram category of a candidate homotopy colimit cocone. -/
def homotopyColimitCoconeι {F : J ⥤ C} (c : Cocone F) :
    LJ.obj F ⟶ (homotopyConst W L LJ).obj (L.obj c.pt) :=
  LJ.map c.ι ≫ (homotopyConstFac W L LJ).inv.app c.pt

/-- Postcomposition with the image of a cocone in the localized diagram category. -/
def homotopyColimitMap {F : J ⥤ C} (c : Cocone F) {Y : D}
    (f : L.obj c.pt ⟶ Y) : LJ.obj F ⟶ (homotopyConst W L LJ).obj Y :=
  homotopyColimitCoconeι W L LJ c ≫ (homotopyConst W L LJ).map f

/-- A cocone exhibits a homotopy colimit when postcomposition with its localized legs induces all
of the stated bijections on morphism types. -/
def IsHomotopyColimitCocone {F : J ⥤ C} (c : Cocone F) : Prop :=
  ∀ Y : D, Function.Bijective (homotopyColimitMap W L LJ c (Y := Y))

/-- The legs in the localized diagram category of a candidate homotopy limit cone. -/
def homotopyLimitConeπ {F : J ⥤ C} (c : Cone F) :
    (homotopyConst W L LJ).obj (L.obj c.pt) ⟶ LJ.obj F :=
  (homotopyConstFac W L LJ).hom.app c.pt ≫ LJ.map c.π

/-- Precomposition with the image of a cone in the localized diagram category. -/
def homotopyLimitMap {F : J ⥤ C} (c : Cone F) {Y : D}
    (f : Y ⟶ L.obj c.pt) : (homotopyConst W L LJ).obj Y ⟶ LJ.obj F :=
  (homotopyConst W L LJ).map f ≫ homotopyLimitConeπ W L LJ c

/-- A cone exhibits a homotopy limit when precomposition with its localized legs induces all of
the stated bijections on morphism types. -/
def IsHomotopyLimitCone {F : J ⥤ C} (c : Cone F) : Prop :=
  ∀ Y : D, Function.Bijective (homotopyLimitMap W L LJ c (Y := Y))

/-- The map induced by a diagram morphism using the homotopy-colimit universal property. -/
def IsHomotopyColimitCocone.desc {F : J ⥤ C} {c : Cocone F}
    (h : IsHomotopyColimitCocone W L LJ c) {Y : D}
    (τ : LJ.obj F ⟶ (homotopyConst W L LJ).obj Y) : L.obj c.pt ⟶ Y :=
  ((h Y).2 τ).choose

/-- The induced homotopy-colimit map has the prescribed image in the localized diagram category. -/
lemma IsHomotopyColimitCocone.desc_spec {F : J ⥤ C} {c : Cocone F}
    (h : IsHomotopyColimitCocone W L LJ c) {Y : D}
    (τ : LJ.obj F ⟶ (homotopyConst W L LJ).obj Y) :
    homotopyColimitMap W L LJ c (IsHomotopyColimitCocone.desc W L LJ h τ) = τ :=
  ((h Y).2 τ).choose_spec

/-- The map induced by a diagram morphism using the homotopy-limit universal property. -/
def IsHomotopyLimitCone.lift {F : J ⥤ C} {c : Cone F}
    (h : IsHomotopyLimitCone W L LJ c) {Y : D}
    (τ : (homotopyConst W L LJ).obj Y ⟶ LJ.obj F) : Y ⟶ L.obj c.pt :=
  ((h Y).2 τ).choose

/-- The induced homotopy-limit map has the prescribed image in the localized diagram category. -/
lemma IsHomotopyLimitCone.lift_spec {F : J ⥤ C} {c : Cone F}
    (h : IsHomotopyLimitCone W L LJ c) {Y : D}
    (τ : (homotopyConst W L LJ).obj Y ⟶ LJ.obj F) :
    homotopyLimitMap W L LJ c (IsHomotopyLimitCone.lift W L LJ h τ) = τ :=
  ((h Y).2 τ).choose_spec

universe vD₁ uD₁ vD₂ uD₂ vDJ₁ uDJ₁ vDJ₂ uDJ₂

variable {D₁ : Type uD₁} [Category.{vD₁} D₁] {D₂ : Type uD₂} [Category.{vD₂} D₂]
variable {DJ₁ : Type uDJ₁} [Category.{vDJ₁} DJ₁]
variable {DJ₂ : Type uDJ₂} [Category.{vDJ₂} DJ₂]
variable (L₁ : C ⥤ D₁) [L₁.IsLocalization W] (L₂ : C ⥤ D₂) [L₂.IsLocalization W]
variable (LJ₁ : (J ⥤ C) ⥤ DJ₁) [LJ₁.IsLocalization (W.functorCategory J)]
variable (LJ₂ : (J ⥤ C) ⥤ DJ₂) [LJ₂.IsLocalization (W.functorCategory J)]

/-- Compatibility of the localized constant-diagram functors with the canonical equivalences
between two choices of localization. -/
def homotopyConstTransportIso :
    homotopyConst W L₁ LJ₁ ⋙ (Localization.uniq LJ₁ LJ₂ (W.functorCategory J)).functor ≅
      (Localization.uniq L₁ L₂ W).functor ⋙ homotopyConst W L₂ LJ₂ := by
  let e := Localization.compUniqFunctor L₁ L₂ W
  let eJ := Localization.compUniqFunctor LJ₁ LJ₂ (W.functorCategory J)
  let H₁ := homotopyConst W L₁ LJ₁
  let H₂ := homotopyConst W L₂ LJ₂
  let E := (Localization.uniq L₁ L₂ W).functor
  let EJ := (Localization.uniq LJ₁ LJ₂ (W.functorCategory J)).functor
  let a₁ : L₁ ⋙ (H₁ ⋙ EJ) ≅ Functor.const J ⋙ LJ₂ :=
    (Functor.associator L₁ H₁ EJ).symm ≪≫
      Functor.isoWhiskerRight (homotopyConstFac W L₁ LJ₁) EJ ≪≫
      Functor.associator (Functor.const J) LJ₁ EJ ≪≫
      Functor.isoWhiskerLeft (Functor.const J) eJ
  let a₂ : L₁ ⋙ (E ⋙ H₂) ≅ Functor.const J ⋙ LJ₂ :=
    (Functor.associator L₁ E H₂).symm ≪≫
      Functor.isoWhiskerRight e H₂ ≪≫ homotopyConstFac W L₂ LJ₂
  letI : Localization.Lifting L₁ W (Functor.const J ⋙ LJ₂) (H₁ ⋙ EJ) := ⟨a₁⟩
  letI : Localization.Lifting L₁ W (Functor.const J ⋙ LJ₂) (E ⋙ H₂) := ⟨a₂⟩
  -- Expose the local abbreviations before applying the lifting API.
  change H₁ ⋙ EJ ≅ E ⋙ H₂
  exact Localization.liftNatIso L₁ W (Functor.const J ⋙ LJ₂) (Functor.const J ⋙ LJ₂)
    (H₁ ⋙ EJ) (E ⋙ H₂) (Iso.refl _)

/-- Transport morphisms out of a localized object along canonical localization equivalences. -/
def homotopyColimitObjHomEquiv {X : C} (Y : D₂) :
    (L₁.obj X ⟶ (Localization.uniq L₁ L₂ W).inverse.obj Y) ≃ (L₂.obj X ⟶ Y) :=
  (Functor.FullyFaithful.ofFullyFaithful
    (Localization.uniq L₁ L₂ W).functor).homEquiv.trans
    (Iso.homCongr ((Localization.compUniqFunctor L₁ L₂ W).app X)
      ((Localization.uniq L₁ L₂ W).counitIso.app Y))

/-- Transport morphisms into a localized object along canonical localization equivalences. -/
def homotopyLimitObjHomEquiv {X : C} (Y : D₂) :
    ((Localization.uniq L₁ L₂ W).inverse.obj Y ⟶ L₁.obj X) ≃ (Y ⟶ L₂.obj X) :=
  (Functor.FullyFaithful.ofFullyFaithful
    (Localization.uniq L₁ L₂ W).functor).homEquiv.trans
    (Iso.homCongr ((Localization.uniq L₁ L₂ W).counitIso.app Y)
      ((Localization.compUniqFunctor L₁ L₂ W).app X))

/-- Transport the target of a homotopy-colimit Hom bijection. -/
def homotopyColimitDiagramHomEquiv {F : J ⥤ C} (Y : D₂) :
    (LJ₁.obj F ⟶ (homotopyConst W L₁ LJ₁).obj
      ((Localization.uniq L₁ L₂ W).inverse.obj Y)) ≃
    (LJ₂.obj F ⟶ (homotopyConst W L₂ LJ₂).obj Y) :=
  (Functor.FullyFaithful.ofFullyFaithful
    (Localization.uniq LJ₁ LJ₂ (W.functorCategory J)).functor).homEquiv.trans
    (Iso.homCongr ((Localization.compUniqFunctor LJ₁ LJ₂ (W.functorCategory J)).app F)
      ((homotopyConstTransportIso W L₁ L₂ LJ₁ LJ₂).app
          ((Localization.uniq L₁ L₂ W).inverse.obj Y) ≪≫
        (homotopyConst W L₂ LJ₂).mapIso
          ((Localization.uniq L₁ L₂ W).counitIso.app Y)))

/-- Transport the source of a homotopy-limit Hom bijection. -/
def homotopyLimitDiagramHomEquiv {F : J ⥤ C} (Y : D₂) :
    ((homotopyConst W L₁ LJ₁).obj ((Localization.uniq L₁ L₂ W).inverse.obj Y) ⟶
      LJ₁.obj F) ≃ ((homotopyConst W L₂ LJ₂).obj Y ⟶ LJ₂.obj F) :=
  (Functor.FullyFaithful.ofFullyFaithful
    (Localization.uniq LJ₁ LJ₂ (W.functorCategory J)).functor).homEquiv.trans
    (Iso.homCongr
      ((homotopyConstTransportIso W L₁ L₂ LJ₁ LJ₂).app
          ((Localization.uniq L₁ L₂ W).inverse.obj Y) ≪≫
        (homotopyConst W L₂ LJ₂).mapIso
          ((Localization.uniq L₁ L₂ W).counitIso.app Y))
      ((Localization.compUniqFunctor LJ₁ LJ₂ (W.functorCategory J)).app F))


/-- The component of the constant-functor comparison at an object coming from `C`. -/
lemma homotopyConstTransportIso_hom_app (X : C) :
    (homotopyConstTransportIso W L₁ L₂ LJ₁ LJ₂).hom.app (L₁.obj X) =
      (Localization.uniq LJ₁ LJ₂ (W.functorCategory J)).functor.map
          ((homotopyConstFac W L₁ LJ₁).hom.app X) ≫
        (Localization.compUniqFunctor LJ₁ LJ₂ (W.functorCategory J)).hom.app
          ((Functor.const J).obj X) ≫
        (homotopyConstFac W L₂ LJ₂).inv.app X ≫
        (homotopyConst W L₂ LJ₂).map
          ((Localization.compUniqFunctor L₁ L₂ W).inv.app X) := by
  simp [homotopyConstTransportIso, Localization.liftNatIso_hom,
    Localization.liftNatTrans_app, Localization.Lifting.iso, Category.assoc]

/-- The inverse component of the constant-functor comparison at an object coming from `C`. -/
lemma homotopyConstTransportIso_inv_app (X : C) :
    (homotopyConstTransportIso W L₁ L₂ LJ₁ LJ₂).inv.app (L₁.obj X) =
      (homotopyConst W L₂ LJ₂).map
          ((Localization.compUniqFunctor L₁ L₂ W).hom.app X) ≫
        (homotopyConstFac W L₂ LJ₂).hom.app X ≫
        (Localization.compUniqFunctor LJ₁ LJ₂ (W.functorCategory J)).inv.app
          ((Functor.const J).obj X) ≫
        (Localization.uniq LJ₁ LJ₂ (W.functorCategory J)).functor.map
          ((homotopyConstFac W L₁ LJ₁).inv.app X) := by
  rw [← cancel_mono ((homotopyConstTransportIso W L₁ L₂ LJ₁ LJ₂).hom.app (L₁.obj X)),
    Iso.inv_hom_id_app, homotopyConstTransportIso_hom_app]
  cat_disch

/-- The explicit square transporting a homotopy-colimit Hom map to another localization. -/
lemma homotopyColimitMap_transport {F : J ⥤ C} (c : Cocone F) (Y : D₂)
    (f : L₁.obj c.pt ⟶ (Localization.uniq L₁ L₂ W).inverse.obj Y) :
    homotopyColimitMap W L₂ LJ₂ c (homotopyColimitObjHomEquiv W L₁ L₂ Y f) =
      homotopyColimitDiagramHomEquiv W L₁ L₂ LJ₁ LJ₂ Y
        (homotopyColimitMap W L₁ LJ₁ c f) := by
  simp only [homotopyColimitObjHomEquiv, homotopyColimitDiagramHomEquiv,
    Equiv.trans_apply, Functor.FullyFaithful.homEquiv_apply, Iso.homCongr_apply,
    homotopyColimitMap, homotopyColimitCoconeι, Iso.trans_hom, Functor.map_comp,
    Iso.app_hom, Functor.mapIso_hom, Category.assoc]
  have hf := (homotopyConstTransportIso W L₁ L₂ LJ₁ LJ₂).hom.naturality f
  simp only [Functor.comp_map] at hf
  rw [reassoc_of% hf, homotopyConstTransportIso_hom_app]
  have hfac {Z : DJ₂}
      (h : (Localization.uniq LJ₁ LJ₂ (W.functorCategory J)).functor.obj
        (LJ₁.obj ((Functor.const J).obj c.pt)) ⟶ Z) :
      (Localization.uniq LJ₁ LJ₂ (W.functorCategory J)).functor.map
          ((homotopyConstFac W L₁ LJ₁).inv.app c.pt) ≫
        (Localization.uniq LJ₁ LJ₂ (W.functorCategory J)).functor.map
          ((homotopyConstFac W L₁ LJ₁).hom.app c.pt) ≫ h = h := by
    rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app, Functor.map_id, Category.id_comp]
  simp only [Category.assoc]
  rw [hfac]
  rw [reassoc_of% (Localization.compUniqFunctor LJ₁ LJ₂
    (W.functorCategory J)).hom.naturality c.ι]
  simp


/-- The homotopy-colimit universal property transports to any other choices of localization. -/
theorem IsHomotopyColimitCocone.transport {F : J ⥤ C} (c : Cocone F)
    (h : IsHomotopyColimitCocone W L₁ LJ₁ c) :
    IsHomotopyColimitCocone W L₂ LJ₂ c := by
  intro Y
  let e := homotopyColimitObjHomEquiv W L₁ L₂ (X := c.pt) Y
  let eJ := homotopyColimitDiagramHomEquiv W L₁ L₂ LJ₁ LJ₂ (F := F) Y
  refine (Equiv.bijective_comp e (homotopyColimitMap W L₂ LJ₂ c)).mp ?_
  have heq : homotopyColimitMap W L₂ LJ₂ c ∘ e =
      eJ ∘ homotopyColimitMap W L₁ LJ₁ c (Y :=
        (Localization.uniq L₁ L₂ W).inverse.obj Y) := by
    funext f
    exact homotopyColimitMap_transport W L₁ L₂ LJ₁ LJ₂ c Y f
  rw [heq]
  exact eJ.bijective.comp (h _)

/-- The homotopy-colimit universal property is independent of both localization choices. -/
theorem isHomotopyColimitCocone_iff {F : J ⥤ C} (c : Cocone F) :
    IsHomotopyColimitCocone W L₁ LJ₁ c ↔ IsHomotopyColimitCocone W L₂ LJ₂ c :=
  ⟨fun h ↦ h.transport W L₁ L₂ LJ₁ LJ₂ c,
    fun h ↦ h.transport W L₂ L₁ LJ₂ LJ₁ c⟩


/-- The explicit square transporting a homotopy-limit Hom map to another localization. -/
lemma homotopyLimitMap_transport {F : J ⥤ C} (c : Cone F) (Y : D₂)
    (f : (Localization.uniq L₁ L₂ W).inverse.obj Y ⟶ L₁.obj c.pt) :
    homotopyLimitMap W L₂ LJ₂ c (homotopyLimitObjHomEquiv W L₁ L₂ Y f) =
      homotopyLimitDiagramHomEquiv W L₁ L₂ LJ₁ LJ₂ Y
        (homotopyLimitMap W L₁ LJ₁ c f) := by
  simp only [homotopyLimitObjHomEquiv, homotopyLimitDiagramHomEquiv,
    Equiv.trans_apply, Functor.FullyFaithful.homEquiv_apply, Iso.homCongr_apply,
    homotopyLimitMap, homotopyLimitConeπ, Iso.trans_inv, Functor.map_comp,
    Iso.app_hom, Iso.app_inv, Functor.mapIso_inv, Category.assoc]
  have hf := (homotopyConstTransportIso W L₁ L₂ LJ₁ LJ₂).inv.naturality f
  simp only [Functor.comp_map] at hf
  rw [← reassoc_of% hf, homotopyConstTransportIso_inv_app]
  have hfac {Z : DJ₂}
      (h : (Localization.uniq LJ₁ LJ₂ (W.functorCategory J)).functor.obj
        (LJ₁.obj ((Functor.const J).obj c.pt)) ⟶ Z) :
      (Localization.uniq LJ₁ LJ₂ (W.functorCategory J)).functor.map
          ((homotopyConstFac W L₁ LJ₁).inv.app c.pt) ≫
        (Localization.uniq LJ₁ LJ₂ (W.functorCategory J)).functor.map
          ((homotopyConstFac W L₁ LJ₁).hom.app c.pt) ≫ h = h := by
    rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app, Functor.map_id, Category.id_comp]
  simp only [Category.assoc]
  rw [hfac]
  have hπ := (Localization.compUniqFunctor LJ₁ LJ₂
    (W.functorCategory J)).hom.naturality c.π
  simp only [Functor.comp_map] at hπ
  rw [hπ]
  simp


/-- The homotopy-limit Hom bijection transports a homotopy-limit universal property. -/
theorem IsHomotopyLimitCone.transport {F : J ⥤ C} (c : Cone F)
    (h : IsHomotopyLimitCone W L₁ LJ₁ c) : IsHomotopyLimitCone W L₂ LJ₂ c := by
  intro Y
  let e := homotopyLimitObjHomEquiv W L₁ L₂ (X := c.pt) Y
  let eJ := homotopyLimitDiagramHomEquiv W L₁ L₂ LJ₁ LJ₂ (F := F) Y
  refine (Equiv.bijective_comp e (homotopyLimitMap W L₂ LJ₂ c)).mp ?_
  have heq : homotopyLimitMap W L₂ LJ₂ c ∘ e =
      eJ ∘ homotopyLimitMap W L₁ LJ₁ c (Y :=
        (Localization.uniq L₁ L₂ W).inverse.obj Y) := by
    funext f
    exact homotopyLimitMap_transport W L₁ L₂ LJ₁ LJ₂ c Y f
  rw [heq]
  exact eJ.bijective.comp (h _)

/-- The homotopy-limit universal property is independent of both localization choices. -/
theorem isHomotopyLimitCone_iff {F : J ⥤ C} (c : Cone F) :
    IsHomotopyLimitCone W L₁ LJ₁ c ↔ IsHomotopyLimitCone W L₂ LJ₂ c :=
  ⟨fun h ↦ h.transport W L₁ L₂ LJ₁ LJ₂ c,
    fun h ↦ h.transport W L₂ L₁ LJ₂ LJ₁ c⟩

end CategoryTheory.Localization
