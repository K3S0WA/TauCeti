/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.Accessible
public import TauCeti.CategoryTheory.MorphismProperty.ClovenLeftAccessible
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.AccessibleLimits
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Strict

/-!
# Accessible left lifting through a strict pullback

For an accessible weak factorization system `(L, R)` on a locally presentable category and a
left adjoint from another locally presentable category, the strict pullback of cloven left maps
along the induced arrow functor is locally presentable. Its first projection is a left-adjoint
isofibration, and its strict image is the inverse image of `L`. Colimits are created by the first
projection: the second leg creates them, the first leg preserves them, and the isofibration makes
the comparison between their images strict.

## References

* R. Garner, M. Kędziorek and E. Riehl, *Lifting accessible model structures*, (2.13) and
  Lemma 2.14 (1).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StrictCategoricalPullback

universe w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]
  {F : A ⥤ B} {G : C ⥤ B}

private abbrev firstDiagram {J : Type u₄} [Category.{v₄} J]
    (D : J ⥤ StrictCategoricalPullback F G) : J ⥤ A where
  obj X := (D.obj X).fst
  map f := (D.map f).fst

private abbrev secondDiagram {J : Type u₄} [Category.{v₄} J]
    (D : J ⥤ StrictCategoricalPullback F G) : J ⥤ C where
  obj X := (D.obj X).snd
  map f := (D.map f).snd

private abbrev firstProject {J : Type u₄} [Category.{v₄} J]
    {D : J ⥤ StrictCategoricalPullback F G} (s : Cocone D) : Cocone (firstDiagram D) where
  pt := s.pt.fst
  ι.app j := (s.ι.app j).fst
  ι.naturality _ _ f := congrArg StrictCategoricalPullback.Hom.fst (s.ι.naturality f)

private abbrev secondProject {J : Type u₄} [Category.{v₄} J]
    {D : J ⥤ StrictCategoricalPullback F G} (s : Cocone D) : Cocone (secondDiagram D) where
  pt := s.pt.snd
  ι.app j := (s.ι.app j).snd
  ι.naturality _ _ f := congrArg StrictCategoricalPullback.Hom.snd (s.ι.naturality f)

private abbrev diagramIso {J : Type u₄} [Category.{v₄} J]
    (D : J ⥤ StrictCategoricalPullback F G) :
    firstDiagram D ⋙ F ≅ secondDiagram D ⋙ G :=
  NatIso.ofComponents (fun j ↦ eqToIso (D.obj j).eq) (fun f ↦ (D.map f).eq)

private lemma diagramIso_inv_app {J : Type u₄} [Category.{v₄} J]
    (D : J ⥤ StrictCategoricalPullback F G) (j : J) :
    (diagramIso D).inv.app j = eqToHom (D.obj j).eq.symm := rfl

private abbrev firstCocone {J : Type u₄} [Category.{v₄} J]
    (D : J ⥤ StrictCategoricalPullback F G) (c : Cocone (firstDiagram D)) :
    Cocone (secondDiagram D ⋙ G) :=
  (Cocone.precompose (diagramIso D).inv).obj (F.mapCocone c)

private lemma firstCocone_ι_app {J : Type u₄} [Category.{v₄} J]
    (D : J ⥤ StrictCategoricalPullback F G) (c : Cocone (firstDiagram D)) (j : J) :
    (firstCocone D c).ι.app j = eqToHom (D.obj j).eq.symm ≫ F.map (c.ι.app j) := by
  simp only [firstCocone, Cocone.precompose_obj_ι, NatTrans.comp_app,
    Functor.mapCocone_ι_app, diagramIso]
  rw [diagramIso_inv_app]

private noncomputable def isColimit_firstCocone {J : Type u₄} [Category.{v₄} J]
    (D : J ⥤ StrictCategoricalPullback F G) {c : Cocone (firstDiagram D)}
    (hc : IsColimit c) [PreservesColimit (firstDiagram D) F] :
    IsColimit (firstCocone D c) :=
  (IsColimit.precomposeInvEquiv (diagramIso D) (F.mapCocone c)).symm
    (isColimitOfPreserves F hc)

private def firstCoconeIso {J : Type u₄} [Category.{v₄} J]
    {D : J ⥤ StrictCategoricalPullback F G} (s : Cocone D) :
    firstCocone D (firstProject s) ≅ G.mapCocone (secondProject s) := by
  refine Cocone.ext (eqToIso s.pt.eq) (fun j ↦ ?_)
  simp only [firstCocone, Cocone.precompose_obj_ι, NatTrans.comp_app,
    Functor.mapCocone_ι_app, diagramIso, eqToIso.hom, Category.assoc]
  rw [diagramIso_inv_app]
  change eqToHom (D.obj j).eq.symm ≫ F.map (s.ι.app j).fst ≫
    eqToHom s.pt.eq = G.map (s.ι.app j).snd
  rw [(s.ι.app j).eq]
  simp

private structure ColimitData {J : Type u₄} [Category.{v₄} J]
    (D : J ⥤ StrictCategoricalPullback F G) (c : Cocone (firstDiagram D)) where
  second : Cocone (secondDiagram D)
  secondIsColimit : IsColimit second
  ptEq : F.obj c.pt = G.obj second.pt
  legEq (j : J) : F.map (c.ι.app j) ≫ eqToHom ptEq =
    eqToHom (D.obj j).eq ≫ G.map (second.ι.app j)

private noncomputable def makeColimitData {J : Type u₄} [Category.{v₄} J]
    (D : J ⥤ StrictCategoricalPullback F G) {c : Cocone (firstDiagram D)}
    (hc : IsColimit c) [PreservesColimit (firstDiagram D) F]
    [CreatesColimit (secondDiagram D) G] [G.IsIsofibration] : ColimitData D c := by
  let b := firstCocone D c
  let hb : IsColimit b := isColimit_firstCocone D hc
  let d : Cocone (secondDiagram D) := liftColimit (K := secondDiagram D) (F := G) hb
  let e : G.mapCocone d ≅ b := liftedColimitMapsToOriginal (K := secondDiagram D) (F := G) hb
  let e₀ : G.obj d.pt ≅ F.obj c.pt := (Cocone.forget _).mapIso e
  let H := Functor.IsIsofibration.exists_iso_lift_dom G (a := d.pt) rfl e₀
  let x := H.choose
  let φ : d.pt ≅ x := H.choose_spec.choose
  let _ := H.choose_spec.choose_spec
  have hx : G.obj x = F.obj c.pt := IsHomLift.codomain_eq G e₀.hom φ.hom
  have hmap : G.map φ.hom = e₀.hom ≫ eqToHom hx.symm := by
    simpa using IsHomLift.fac' G e₀.hom φ.hom
  refine ⟨d.extend φ.hom, IsColimit.ofIsoColimit
    (liftedColimitIsColimit (K := secondDiagram D) (F := G) hb)
    (Cocone.extendIso d φ), hx.symm, fun j ↦ ?_⟩
  dsimp [Cocone.extend]
  have hcomp : G.map (d.ι.app j ≫ φ.hom) = G.map (d.ι.app j) ≫ G.map φ.hom :=
    G.map_comp _ _
  rw [hcomp, hmap]
  have hbj : F.map (c.ι.app j) = eqToHom (D.obj j).eq ≫ b.ι.app j := by
    rw [firstCocone_ι_app]
    simp
  have he : G.map (d.ι.app j) ≫ e₀.hom = b.ι.app j := e.hom.w j
  rw [hbj]
  simp only [Category.assoc]
  rw [← Category.assoc (G.map (d.ι.app j)) e₀.hom (eqToHom hx.symm), he]

private def ColimitData.cocone {J : Type u₄} [Category.{v₄} J]
    {D : J ⥤ StrictCategoricalPullback F G} {c : Cocone (firstDiagram D)}
    (X : ColimitData D c) : Cocone D where
  pt := ⟨c.pt, X.second.pt, X.ptEq⟩
  ι.app j := ⟨c.ι.app j, X.second.ι.app j, X.legEq j⟩
  ι.naturality _ _ f := StrictCategoricalPullback.hom_ext
    (c.ι.naturality f) (X.second.ι.naturality f)

private lemma ColimitData.desc_eq {J : Type u₄} [Category.{v₄} J]
    {D : J ⥤ StrictCategoricalPullback F G} {c : Cocone (firstDiagram D)}
    (X : ColimitData D c) (hc : IsColimit c) [PreservesColimit (firstDiagram D) F]
    (s : Cocone D) :
    F.map (hc.desc (firstProject s)) ≫ eqToHom s.pt.eq =
      eqToHom X.ptEq ≫ G.map (X.secondIsColimit.desc (secondProject s)) := by
  apply (isColimitOfPreserves F hc).hom_ext
  intro j
  simp only [Functor.mapCocone_ι_app]
  rw [← Category.assoc, ← F.map_comp, hc.fac]
  rw [(s.ι.app j).eq]
  have hb : X.second.ι.app j ≫ X.secondIsColimit.desc (secondProject s) =
    (s.ι.app j).snd := X.secondIsColimit.fac (secondProject s) j
  rw [← hb]
  rw [G.map_comp]
  simp only [← Category.assoc]
  rw [← X.legEq]

private noncomputable def ColimitData.isColimit {J : Type u₄} [Category.{v₄} J]
    {D : J ⥤ StrictCategoricalPullback F G} {c : Cocone (firstDiagram D)}
    (X : ColimitData D c) (hc : IsColimit c) [PreservesColimit (firstDiagram D) F] :
    IsColimit X.cocone where
  desc s := ⟨hc.desc (firstProject s),
    X.secondIsColimit.desc (secondProject s), X.desc_eq hc s⟩
  fac _s j := StrictCategoricalPullback.hom_ext (hc.fac _ j) (X.secondIsColimit.fac _ j)
  uniq s m hm := StrictCategoricalPullback.hom_ext
    (hc.uniq (firstProject s) m.fst
      (fun j ↦ congrArg StrictCategoricalPullback.Hom.fst (hm j)))
    (X.secondIsColimit.uniq (secondProject s) m.snd
      (fun j ↦ congrArg StrictCategoricalPullback.Hom.snd (hm j)))

@[instance_reducible]
private noncomputable def createsColimit {J : Type u₄} [Category.{v₄} J]
    (D : J ⥤ StrictCategoricalPullback F G) [PreservesColimit (firstDiagram D) F]
    [CreatesColimit (secondDiagram D) G] [G.IsIsofibration] :
    CreatesColimit D (π₁ F G) where
  lifts c hc := by
    let X := makeColimitData D hc
    exact ⟨X.cocone, Cocone.ext (Iso.refl _)
      (fun _ ↦ Category.comp_id _)⟩
  reflects {s} hs := by
    let hc : IsColimit (firstProject s) := hs
    have hGs : IsColimit (G.mapCocone (secondProject s)) :=
      IsColimit.ofIsoColimit (isColimit_firstCocone D hc) (firstCoconeIso s)
    have hs' : IsColimit (secondProject s) := isColimitOfReflects G hGs
    let X : ColimitData D (firstProject s) :=
      ⟨secondProject s, hs', s.pt.eq, fun j ↦ (s.ι.app j).eq⟩
    exact ⟨X.isColimit hc⟩

@[instance_reducible]
private noncomputable def createsColimitsOfSize [PreservesColimitsOfSize.{w, w} F]
    [CreatesColimitsOfSize.{w, w} G] [G.IsIsofibration] :
    CreatesColimitsOfSize.{w, w} (π₁ F G) where
  CreatesColimitsOfShape {_J} := { CreatesColimit {D} := createsColimit D }

end TauCeti.StrictCategoricalPullback

namespace CategoryTheory.Functor

open CategoryTheory Limits

universe w v₁ v₂ u₁ u₂

variable {K : Type u₁} {M : Type u₂} [Category.{v₁} K] [Category.{v₂} M]

private theorem preservesColimitsOfSize_mapArrow (V : K ⥤ M)
    [HasColimitsOfSize.{w, w} K] [PreservesColimitsOfSize.{w, w} V] :
    PreservesColimitsOfSize.{w, w} V.mapArrow where
  preservesColimitsOfShape {_J} _ :=
    { preservesColimit {_D} :=
      { preserves {c} hc := ⟨by
          apply Comma.fstSndJointlyReflectColimit
          · exact isColimitOfPreserves V (isColimitOfPreserves Arrow.leftFunc hc)
          · exact isColimitOfPreserves V (isColimitOfPreserves Arrow.rightFunc hc)⟩ } }

end CategoryTheory.Functor

namespace CategoryTheory.MorphismProperty

open CategoryTheory Limits TauCeti

universe w v₁ v₂ u₁ u₂

variable {K : Type u₁} {M : Type u₂} [Category.{v₁} K] [Category.{v₂} M]
  {L R : MorphismProperty M} (V : K ⥤ M) (h : IsAccessibleWFS.{w} L R)
  [IsLocallyPresentable.{w} K] [V.IsLeftAdjoint]

omit [IsLocallyPresentable.{w} K] [V.IsLeftAdjoint] in
/-- The strict image of the first projection is the inverse image of the left class. -/
lemma image_clovL_leftLifted_π₁ :
    ObjectProperty.ofObj (StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)).obj =
        (L.inverseImage V).objectPropertyArrow := by
  let _ : IsWeakFactorizationSystem L R := h.isWeakFactorizationSystem
  ext f
  constructor
  · intro hf
    obtain ⟨X, rfl⟩ := (ObjectProperty.ofObj_iff _ _).mp hf
    apply (FunctorialFactorizationData.ClovL.mem_image_iff
      h.functorialFactorizationData (V.mapArrow.obj X.fst)).mp
    rw [X.eq]
    exact ObjectProperty.ofObj_apply _ _
  · intro hf
    have hm : ObjectProperty.ofObj (FunctorialFactorizationData.ClovL.forget
        h.functorialFactorizationData).obj (V.mapArrow.obj f) :=
      (FunctorialFactorizationData.ClovL.mem_image_iff
        h.functorialFactorizationData (V.mapArrow.obj f)).mpr hf
    obtain ⟨A, hA⟩ := (ObjectProperty.ofObj_iff _ _).mp hm
    exact (ObjectProperty.ofObj_iff _ _).mpr ⟨⟨f, A, hA.symm⟩, rfl⟩

/-- The strict pullback is locally presentable when `h` is accessible, `K` is locally
presentable, and `V` is a left adjoint. -/
lemma isLocallyPresentable_clovL_leftLifted :
    IsLocallyPresentable.{w} (StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)) := by
  let _ : IsLocallyPresentable.{w} M := h.isLocallyPresentable
  let _ : h.functorialFactorizationData.Z.IsAccessible.{w} :=
    h.functorialFactorizationData_Z_isAccessible
  let _ : PreservesColimitsOfSize.{w, w} V :=
    (Adjunction.ofIsLeftAdjoint V).leftAdjoint_preservesColimits
  let _ : PreservesColimitsOfSize.{w, w} V.mapArrow :=
    Functor.preservesColimitsOfSize_mapArrow V
  let _ : V.mapArrow.IsAccessible.{w} :=
    V.mapArrow.isAccessible_of_isCardinalAccessible Cardinal.aleph0
  let _ : PreservesColimitsOfSize.{w, w}
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) :=
    (Adjunction.ofIsLeftAdjoint _).leftAdjoint_preservesColimits
  let _ : (FunctorialFactorizationData.ClovL.forget
      h.functorialFactorizationData).IsAccessible.{w} :=
    (FunctorialFactorizationData.ClovL.forget
      h.functorialFactorizationData).isAccessible_of_isCardinalAccessible Cardinal.aleph0
  let _ : CreatesColimitsOfSize.{w, w}
      (StrictCategoricalPullback.π₁ V.mapArrow
        (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)) :=
    StrictCategoricalPullback.createsColimitsOfSize
  let _ : HasColimitsOfSize.{w, w}
      (StrictCategoricalPullback V.mapArrow
        (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)) :=
    hasColimits_of_hasColimits_createsColimits
      (StrictCategoricalPullback.π₁ V.mapArrow
        (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData))
  let _ : IsAccessibleCategory.{w}
      (StrictCategoricalPullback V.mapArrow
        (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)) := by
    let _ : IsAccessibleCategory.{w} (CategoricalPullback V.mapArrow
        (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)) :=
      CategoricalPullbackAccessible.isAccessibleCategory_categoricalPullback _ _
    exact (StrictCategoricalPullback.categoricalPullbackEquivalence _ _).symm.isAccessibleCategory
  obtain ⟨κ, hκ, hP⟩ := IsAccessibleCategory.exists_cardinal.{w}
    (StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData))
  let _ : IsCardinalAccessibleCategory
    (StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)) κ := hP
  exact ⟨κ, hκ, { }⟩

/-- The first projection is a left adjoint under the same accessibility and adjunction
hypotheses. -/
lemma isLeftAdjoint_clovL_leftLifted_π₁ :
    (StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)).IsLeftAdjoint := by
  let _ : IsLocallyPresentable.{w} (StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)) :=
    isLocallyPresentable_clovL_leftLifted V h
  let _ : PreservesColimitsOfSize.{w, w} V :=
    (Adjunction.ofIsLeftAdjoint V).leftAdjoint_preservesColimits
  let _ : PreservesColimitsOfSize.{w, w} V.mapArrow :=
    Functor.preservesColimitsOfSize_mapArrow V
  let _ : CreatesColimitsOfSize.{w, w}
      (StrictCategoricalPullback.π₁ V.mapArrow
        (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)) :=
    StrictCategoricalPullback.createsColimitsOfSize
  let _ : PreservesColimitsOfSize.{w, w}
      (StrictCategoricalPullback.π₁ V.mapArrow
        (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)) := inferInstance
  exact Functor.isLeftAdjoint_of_preservesColimits _

omit [IsLocallyPresentable.{w} K] [V.IsLeftAdjoint] in
/-- The first projection is an isofibration. -/
lemma isIsofibration_clovL_leftLifted_π₁ :
    (StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)).IsIsofibration :=
  StrictCategoricalPullback.isIsofibration_π₁ _ _

/-- For an accessible weak factorization system on `M`, a left adjoint `V : K ⥤ M` from a
locally presentable category gives a locally presentable strict pullback of cloven left maps.
Its first projection is a left-adjoint isofibration with strict image `L.inverseImage V`. -/
theorem clovL_leftLifted_package :
    IsLocallyPresentable.{w} (StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)) ∧
    (StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)).IsLeftAdjoint ∧
    (StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)).IsIsofibration ∧
    ObjectProperty.ofObj (StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)).obj =
        (L.inverseImage V).objectPropertyArrow :=
  ⟨isLocallyPresentable_clovL_leftLifted V h, isLeftAdjoint_clovL_leftLifted_π₁ V h,
    isIsofibration_clovL_leftLifted_π₁ V h, image_clovL_leftLifted_π₁ V h⟩

/-- The identity functor on `Type 0` instantiates the full accessible-left-lifting package. -/
theorem clovL_leftLifted_type_zero_package :
    IsLocallyPresentable.{0} (StrictCategoricalPullback (𝟭 (Type 0)).mapArrow
      (FunctorialFactorizationData.ClovL.forget
        (isAccessibleWFS_isomorphisms_top (C := Type 0)).functorialFactorizationData)) ∧
    (StrictCategoricalPullback.π₁ (𝟭 (Type 0)).mapArrow
      (FunctorialFactorizationData.ClovL.forget
        (isAccessibleWFS_isomorphisms_top
          (C := Type 0)).functorialFactorizationData)).IsLeftAdjoint ∧
    (StrictCategoricalPullback.π₁ (𝟭 (Type 0)).mapArrow
      (FunctorialFactorizationData.ClovL.forget
        (isAccessibleWFS_isomorphisms_top
          (C := Type 0)).functorialFactorizationData)).IsIsofibration ∧
    ObjectProperty.ofObj (StrictCategoricalPullback.π₁ (𝟭 (Type 0)).mapArrow
      (FunctorialFactorizationData.ClovL.forget
        (isAccessibleWFS_isomorphisms_top (C := Type 0)).functorialFactorizationData)).obj =
      ((isomorphisms (Type 0)).inverseImage (𝟭 (Type 0))).objectPropertyArrow :=
  clovL_leftLifted_package (𝟭 (Type 0))
    (isAccessibleWFS_isomorphisms_top (C := Type 0))

/-- For the identity adjunction on `Type 0`, membership in the strict image is exactly
being an isomorphism. -/
theorem clovL_leftLifted_type_zero_mem_image_iff (f : Arrow (Type 0)) :
    ObjectProperty.ofObj (StrictCategoricalPullback.π₁ (𝟭 (Type 0)).mapArrow
      (FunctorialFactorizationData.ClovL.forget
        (isAccessibleWFS_isomorphisms_top (C := Type 0)).functorialFactorizationData)).obj f ↔
      IsIso f.hom := by
  rw [image_clovL_leftLifted_π₁ (𝟭 (Type 0))
    (isAccessibleWFS_isomorphisms_top (C := Type 0))]
  rfl

/-- The identity arrow on `Bool` gives an exact strict-image membership witness. -/
theorem clovL_leftLifted_type_zero_id_mem_image :
    ObjectProperty.ofObj (StrictCategoricalPullback.π₁ (𝟭 (Type 0)).mapArrow
      (FunctorialFactorizationData.ClovL.forget
        (isAccessibleWFS_isomorphisms_top (C := Type 0)).functorialFactorizationData)).obj
      (CategoryTheory.Arrow.mk (𝟙 Bool)) :=
  (clovL_leftLifted_type_zero_mem_image_iff _).mpr (by
    simp only [CategoryTheory.Arrow.mk_left, Arrow.mk_right, CategoryTheory.Arrow.mk_hom]
    infer_instance)

end CategoryTheory.MorphismProperty
