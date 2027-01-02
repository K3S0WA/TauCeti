/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Localization.Homotopy.Colimits
public import Mathlib.CategoryTheory.Localization.Opposite

import all TauCeti.CategoryTheory.Localization.Homotopy.Colimits

/-!
# Homotopy colimits and limits in opposite categories

Taking the opposite of a cocone gives a cone on the left-opposite diagram. We construct the
corresponding diagram localization and identify its localized constant-diagram functor with the
opposite of the original one. The induced maps on morphism types are related by explicit
bijections. Consequently, a cocone exhibits a homotopy colimit exactly when its left-opposite
cone exhibits a homotopy limit.
-/

public section

noncomputable section

namespace CategoryTheory.Localization

universe vJ uJ vC uC vD uD vDJ uDJ

variable {J : Type uJ} [SmallCategory J]
  {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]

/-- Turn an opposite diagram on `Jᵒᵖ` into a diagram on `J` in the opposite category. -/
def diagramRightOp : (Jᵒᵖ ⥤ C)ᵒᵖ ⥤ (J ⥤ Cᵒᵖ) where
  obj F := F.unop.rightOp
  map α := NatTrans.rightOp α.unop

/-- Package a diagram on `J` in the opposite category as an opposite diagram on `Jᵒᵖ`. -/
def diagramLeftOpOp : (J ⥤ Cᵒᵖ) ⥤ (Jᵒᵖ ⥤ C)ᵒᵖ where
  obj F := Opposite.op F.leftOp
  map α := Quiver.Hom.op (NatTrans.leftOp α)

/-- The equivalence between opposite diagrams on `J` and diagrams on `Jᵒᵖ`. -/
def functorLeftOpEquivalence : (J ⥤ Cᵒᵖ)ᵒᵖ ≌ (Jᵒᵖ ⥤ C) where
  functor := (diagramLeftOpOp (J := J) (C := C)).leftOp
  inverse := diagramRightOp.rightOp
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp X := by
    apply NatTrans.ext
    funext j
    simp [diagramLeftOpOp, diagramRightOp, NatTrans.leftOp, NatTrans.rightOp]

/-- The localization on left-opposite diagrams induced by a diagram localization. -/
abbrev diagramLocalizationLeftOp (_W : MorphismProperty Cᵒᵖ)
    (LJ : (J ⥤ Cᵒᵖ) ⥤ DJ) : (Jᵒᵖ ⥤ C) ⥤ DJᵒᵖ :=
  diagramRightOp.rightOp ⋙ LJ.op

variable (W : MorphismProperty Cᵒᵖ)
  (LJ : (J ⥤ Cᵒᵖ) ⥤ DJ) [LJ.IsLocalization (W.functorCategory J)]

private lemma leftOp_mem_of_mem {F G : (J ⥤ Cᵒᵖ)ᵒᵖ} (τ : F ⟶ G)
    (hτ : (W.functorCategory J).op τ) :
    ((W.unop).functorCategory Jᵒᵖ).isoClosure
      (functorLeftOpEquivalence.functor.map τ) := by
  apply MorphismProperty.le_isoClosure
  intro j
  exact hτ j.unop

private lemma isInvertedBy_diagramLocalizationLeftOp :
    ((W.unop).functorCategory Jᵒᵖ).IsInvertedBy (diagramLocalizationLeftOp W LJ) := by
  intro F G τ hτ
  -- This is the underlying opposite functor of `diagramLocalizationLeftOp`.
  change IsIso (LJ.op.map (diagramRightOp.rightOp.map τ))
  apply Localization.inverts LJ.op (W.functorCategory J).op
  intro j
  exact hτ (Opposite.op j)

/-- The induced localization really inverts levelwise morphisms in the original property. -/
noncomputable instance diagramLocalizationLeftOp_isLocalization :
    (diagramLocalizationLeftOp W LJ).IsLocalization ((W.unop).functorCategory Jᵒᵖ) := by
  apply Functor.IsLocalization.of_equivalence_source LJ.op (W.functorCategory J).op
    (diagramLocalizationLeftOp W LJ) ((W.unop).functorCategory Jᵒᵖ)
    functorLeftOpEquivalence (fun _ _ τ hτ ↦ leftOp_mem_of_mem W τ hτ)
    (isInvertedBy_diagramLocalizationLeftOp W LJ)
  exact Iso.refl _

/-- The right-opposite of a localization is a localization of the unopposed property. -/
noncomputable instance Functor.IsLocalization.rightOp (L : Cᵒᵖ ⥤ D) [L.IsLocalization W] :
    L.rightOp.IsLocalization W.unop := by
  apply Functor.IsLocalization.of_equivalence_source L.op W.op L.rightOp W.unop
    (opOpEquivalence C)
    (fun _ _ f hf ↦ MorphismProperty.le_isoClosure _ _ hf)
    (fun _ _ f hf ↦ by
      -- The right-opposite of the original localization is the functor being inverted here.
      change IsIso (L.map f.op).op
      let _ : IsIso (L.map f.op) := Localization.inverts L W _ hf
      infer_instance)
  exact Iso.refl _

/-- Natural isomorphisms contravariantly induce natural isomorphisms on right opposites. -/
def natIsoRightOp {E : Type*} [Category* E] {F G : Cᵒᵖ ⥤ E} (e : F ≅ G) :
    G.rightOp ≅ F.rightOp where
  hom := NatTrans.rightOp e.hom
  inv := NatTrans.rightOp e.inv
  hom_inv_id := by
    ext X
    dsimp
    exact e.inv_hom_id_app (Opposite.op X)
  inv_hom_id := by
    ext X
    dsimp
    exact e.hom_inv_id_app (Opposite.op X)

/-- The factorization identifying the localized constant functor on left-opposite diagrams. -/
noncomputable def homotopyConstLeftOpFac (L : Cᵒᵖ ⥤ D) [L.IsLocalization W] :
    L.rightOp ⋙ (homotopyConst W L LJ).op ≅
      Functor.const Jᵒᵖ ⋙ diagramLocalizationLeftOp W LJ := by
  calc
    L.rightOp ⋙ (homotopyConst W L LJ).op ≅ (L ⋙ homotopyConst W L LJ).rightOp :=
      (Functor.rightOpComp L (homotopyConst W L LJ)).symm
    _ ≅ (Functor.const J ⋙ LJ).rightOp := natIsoRightOp (homotopyConstFac W L LJ).symm
    _ ≅ Functor.const Jᵒᵖ ⋙ diagramLocalizationLeftOp W LJ :=
      NatIso.ofComponents (fun X ↦ LJ.op.mapIso (diagramRightOp.rightOp.mapIso
        ((Functor.const.opObjUnop (J := J) (Opposite.op X)).symm))) (by
          intro X Y f
          apply Quiver.Hom.unop_inj
          simp only [diagramLocalizationLeftOp, diagramRightOp, Functor.mapIso_hom,
            Iso.symm_hom, Functor.rightOp_map, Functor.comp_map, Functor.op_map,
            unop_comp, Quiver.Hom.unop_op]
          rw [← LJ.map_comp, ← LJ.map_comp]
          congr 1
          ext j
          simp [NatTrans.rightOp])

/-- The localized constant functor on left-opposite diagrams is the original one, opposed. -/
noncomputable def homotopyConstLeftOpIso (L : Cᵒᵖ ⥤ D) [L.IsLocalization W] :
    homotopyConst W.unop L.rightOp (diagramLocalizationLeftOp W LJ) ≅
      (homotopyConst W L LJ).op := by
  letI : Localization.Lifting L.rightOp W.unop
      (Functor.const Jᵒᵖ ⋙ diagramLocalizationLeftOp W LJ) (homotopyConst W L LJ).op :=
    ⟨homotopyConstLeftOpFac W LJ L⟩
  letI : Localization.Lifting L.rightOp W.unop
      (Functor.const Jᵒᵖ ⋙ diagramLocalizationLeftOp W LJ)
      (homotopyConst W.unop L.rightOp (diagramLocalizationLeftOp W LJ)) :=
    ⟨homotopyConstFac W.unop L.rightOp (diagramLocalizationLeftOp W LJ)⟩
  exact Localization.liftNatIso L.rightOp W.unop
    (Functor.const Jᵒᵖ ⋙ diagramLocalizationLeftOp W LJ)
    (Functor.const Jᵒᵖ ⋙ diagramLocalizationLeftOp W LJ)
    (homotopyConst W.unop L.rightOp (diagramLocalizationLeftOp W LJ))
    (homotopyConst W L LJ).op (Iso.refl _)

/-- The component formula for the comparison of localized constant functors. -/
lemma homotopyConstLeftOpIso_hom_app (L : Cᵒᵖ ⥤ D) [L.IsLocalization W] (X : C) :
    (homotopyConstLeftOpIso W LJ L).hom.app (L.rightOp.obj X) =
      (homotopyConstFac W.unop L.rightOp (diagramLocalizationLeftOp W LJ)).hom.app X ≫
        (homotopyConstLeftOpFac W LJ L).inv.app X := by
  simp only [homotopyConstLeftOpIso, CategoryTheory.Localization.liftNatIso_hom,
    CategoryTheory.Localization.liftNatTrans_app, Iso.refl_hom, NatTrans.id_app,
    Category.id_comp]

/-- The legs of the left-opposite cone are the opposite localized cocone legs. -/
lemma homotopyLimitConeπ_leftOp (L : Cᵒᵖ ⥤ D) [L.IsLocalization W]
    {F : J ⥤ Cᵒᵖ} (c : Cocone F) :
    homotopyLimitConeπ W.unop L.rightOp (diagramLocalizationLeftOp W LJ)
        (coneLeftOpOfCocone c) =
      (homotopyConstLeftOpIso W LJ L).hom.app (Opposite.op (L.obj c.pt)) ≫
        (homotopyColimitCoconeι W L LJ c).op := by
  rw [homotopyLimitConeπ, homotopyColimitCoconeι]
  -- The point of the left-opposite cone is definitionally the unopposed cocone point.
  change _ = (homotopyConstLeftOpIso W LJ L).hom.app (L.rightOp.obj c.pt.unop) ≫ _
  rw [homotopyConstLeftOpIso_hom_app]
  suffices hcone : (LJ.map (NatTrans.rightOp (coneLeftOpOfCocone c).π)).op =
      (LJ.map (NatTrans.rightOp (Functor.const.opObjUnop c.pt).hom)).op ≫
        (LJ.map c.ι).op by
    simpa [homotopyConstLeftOpFac, diagramLocalizationLeftOp, diagramRightOp,
      natIsoRightOp, Category.assoc] using hcone
  apply Quiver.Hom.unop_inj
  simp only [Quiver.Hom.unop_op, unop_comp]
  rw [← LJ.map_comp]
  congr 1
  ext j
  simp [coneLeftOpOfCocone, NatTrans.rightOp]

/-- Precomposition with a left-opposite cone is the opposite of postcomposition with a cocone. -/
lemma homotopyLimitMap_leftOp (L : Cᵒᵖ ⥤ D) [L.IsLocalization W]
    {F : J ⥤ Cᵒᵖ} (c : Cocone F) {Y : D} (f : L.obj c.pt ⟶ Y) :
    homotopyLimitMap W.unop L.rightOp (diagramLocalizationLeftOp W LJ)
        (coneLeftOpOfCocone c) f.op =
      (homotopyConstLeftOpIso W LJ L).hom.app (Opposite.op Y) ≫
        (homotopyColimitMap W L LJ c f).op := by
  rw [homotopyLimitMap, homotopyLimitConeπ_leftOp, homotopyColimitMap]
  have h := (homotopyConstLeftOpIso W LJ L).hom.naturality f.op
  rw [op_comp]
  with_unfolding_all exact
    ((reassoc_of% h) (homotopyColimitCoconeι W L LJ c).op)

/-- The ordinary Hom equivalence induced by taking opposite morphisms. -/
def homotopyColimitObjLeftOpEquiv (L : Cᵒᵖ ⥤ D) {X : Cᵒᵖ} (Y : D) :
    (L.obj X ⟶ Y) ≃ (Opposite.op Y ⟶ L.rightOp.obj X.unop) where
  toFun f := f.op
  invFun f := f.unop
  left_inv f := Quiver.Hom.unop_op f
  right_inv f := Quiver.Hom.op_unop f

private lemma leftOpRightOp_eq (F : J ⥤ Cᵒᵖ) : F.leftOp.rightOp = F := by
  cases F
  -- The object and map fields of a functor are unchanged by these two opposite operations.
  rfl

/-- The comparison between an opposed diagram object and its left-opposite localization. -/
def diagramLocalizationLeftOpObjIso (F : J ⥤ Cᵒᵖ) :
    Opposite.op (LJ.obj F) ≅ (diagramLocalizationLeftOp W LJ).obj F.leftOp :=
  (LJ.mapIso (Functor.leftOpRightOpIso F)).op

omit [LJ.IsLocalization (W.functorCategory J)] in

private lemma eq_comp_diagramLocalizationLeftOpObjIso_hom {Z : DJᵒᵖ} (F : J ⥤ Cᵒᵖ)
    (f : Z ⟶ Opposite.op (LJ.obj F)) :
    f = f ≫ (diagramLocalizationLeftOpObjIso W LJ F).hom := by
  cases F with
  | mk obj map map_id map_comp =>
    let F' : J ⥤ Cᵒᵖ :=
      { obj := obj, map := map, map_id := map_id, map_comp := map_comp }
    have h : (Functor.leftOpRightOpIso F').hom = eqToHom (leftOpRightOp_eq _) := by
      apply NatTrans.ext
      funext j
      -- Each component is the identity after removing both opposite operations.
      rfl
    suffices hf : f = f ≫ 𝟙 (Opposite.op (LJ.obj F'.leftOp.rightOp)) by
      simpa [F', diagramLocalizationLeftOpObjIso, diagramRightOp, h] using hf
    -- This is only the identity on the opposed localized diagram object.
    with_unfolding_all exact (Category.comp_id f).symm

/-- Taking opposite morphisms on diagrams is a Hom equivalence. -/
noncomputable def diagramOpEquiv (L : Cᵒᵖ ⥤ D) [L.IsLocalization W]
    (F : J ⥤ Cᵒᵖ) (Y : D) :
    (LJ.obj F ⟶ (homotopyConst W L LJ).obj Y) ≃
      (Opposite.op ((homotopyConst W L LJ).obj Y) ⟶ Opposite.op (LJ.obj F)) where
  toFun τ := τ.op
  invFun τ := τ.unop
  left_inv τ := Quiver.Hom.unop_op τ
  right_inv τ := Quiver.Hom.op_unop τ

/-- The explicit equivalence between the diagram Hom types on the two sides of duality. -/
noncomputable def homotopyColimitDiagramLeftOpEquiv (L : Cᵒᵖ ⥤ D) [L.IsLocalization W]
    {F : J ⥤ Cᵒᵖ} (Y : D) :
    (LJ.obj F ⟶ (homotopyConst W L LJ).obj Y) ≃
      ((homotopyConst W.unop L.rightOp (diagramLocalizationLeftOp W LJ)).obj
          (Opposite.op Y) ⟶ (diagramLocalizationLeftOp W LJ).obj F.leftOp) :=
  (diagramOpEquiv W LJ L F Y).trans
    (Iso.homCongr ((homotopyConstLeftOpIso W LJ L).symm.app (Opposite.op Y))
      (diagramLocalizationLeftOpObjIso W LJ F))

private lemma homotopyLimitMap_leftOp_comp (L : Cᵒᵖ ⥤ D) [L.IsLocalization W]
    {F : J ⥤ Cᵒᵖ} (c : Cocone F) (Y : D) :
    homotopyLimitMap W.unop L.rightOp (diagramLocalizationLeftOp W LJ)
        (coneLeftOpOfCocone c) ∘ homotopyColimitObjLeftOpEquiv L (X := c.pt) Y =
      homotopyColimitDiagramLeftOpEquiv W LJ L (F := F) Y ∘
        homotopyColimitMap W L LJ c := by
  funext f
  dsimp [homotopyColimitObjLeftOpEquiv, homotopyColimitDiagramLeftOpEquiv]
  rw [homotopyLimitMap_leftOp]
  simp only [Iso.homCongr_apply, diagramOpEquiv, Equiv.coe_fn_mk, Iso.app_inv,
    Iso.symm_inv]
  convert (eq_comp_diagramLocalizationLeftOpObjIso_hom W LJ F
    ((homotopyConstLeftOpIso W LJ L).hom.app (Opposite.op Y) ≫
      (homotopyColimitMap W L LJ c f).op)) using 1
  simp [diagramRightOp]

/-- The Hom bijections for a cocone and its left-opposite cone correspond. -/
lemma bijective_homotopyLimitMap_leftOp_iff (L : Cᵒᵖ ⥤ D) [L.IsLocalization W]
    {F : J ⥤ Cᵒᵖ} (c : Cocone F) (Y : D) :
    Function.Bijective (homotopyColimitMap W L LJ c (Y := Y)) ↔
      Function.Bijective (homotopyLimitMap W.unop L.rightOp (diagramLocalizationLeftOp W LJ)
        (coneLeftOpOfCocone c) (Y := Opposite.op Y)) := by
  let e := homotopyColimitObjLeftOpEquiv L (X := c.pt) Y
  let eJ := homotopyColimitDiagramLeftOpEquiv W LJ L (F := F) Y
  rw [homotopyLimitMap_leftOp_comp W LJ L c Y]
  constructor
  · intro h
    apply (Equiv.bijective_comp e _).mp
    rw [heq]
    exact (Equiv.comp_bijective _ eJ).2 h
  · intro h
    apply (Equiv.comp_bijective _ eJ).mp
    rw [← heq]
    exact (Equiv.bijective_comp e _).2 h

/-- A cocone is a homotopy colimit exactly when its left-opposite cone is a homotopy limit. -/
theorem isHomotopyColimitCocone_leftOp_iff (L : Cᵒᵖ ⥤ D) [L.IsLocalization W]
    {F : J ⥤ Cᵒᵖ} (c : Cocone F) :
    IsHomotopyColimitCocone W L LJ c ↔
      IsHomotopyLimitCone W.unop L.rightOp (diagramLocalizationLeftOp W LJ)
        (coneLeftOpOfCocone c) := by
  constructor
  · intro h Y
    induction Y using Opposite.rec with
    | _ Y => exact (bijective_homotopyLimitMap_leftOp_iff W LJ L c Y).1 (h Y)
  · intro h Y
    exact (bijective_homotopyLimitMap_leftOp_iff W LJ L c Y).2 (h (Opposite.op Y))

end CategoryTheory.Localization
