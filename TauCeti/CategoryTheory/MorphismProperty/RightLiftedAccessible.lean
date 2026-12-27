/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.Accessible
public import TauCeti.CategoryTheory.MorphismProperty.ClovenRightAccessible
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.AccessibleLimits
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Strict
import Mathlib.CategoryTheory.Limits.Comma

/-!
# Accessible right lifting through a strict pullback

For an accessible weak factorization system `(L, R)` on a locally presentable category and a
right adjoint from another locally presentable category, the strict pullback of cloven right maps
along the induced arrow functor is locally presentable. Its first projection is a right-adjoint
isofibration, and its strict image is the inverse image of `R`. Limits are created by the first
projection: the first leg preserves them, the second leg creates them, and the isofibration makes
the comparison between their images strict.

## References

* R. Garner, M. Kędziorek and E. Riehl, *Lifting accessible model structures*, (2.13) and
  Lemma 2.14 (2).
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
    {D : J ⥤ StrictCategoricalPullback F G} (s : Cone D) : Cone (firstDiagram D) where
  pt := s.pt.fst
  π.app j := (s.π.app j).fst
  π.naturality _ _ f := congrArg StrictCategoricalPullback.Hom.fst (s.π.naturality f)

private abbrev secondProject {J : Type u₄} [Category.{v₄} J]
    {D : J ⥤ StrictCategoricalPullback F G} (s : Cone D) : Cone (secondDiagram D) where
  pt := s.pt.snd
  π.app j := (s.π.app j).snd
  π.naturality _ _ f := congrArg StrictCategoricalPullback.Hom.snd (s.π.naturality f)

private abbrev diagramIso {J : Type u₄} [Category.{v₄} J]
    (D : J ⥤ StrictCategoricalPullback F G) :
    firstDiagram D ⋙ F ≅ secondDiagram D ⋙ G :=
  NatIso.ofComponents (fun j ↦ eqToIso (D.obj j).eq) (fun f ↦ (D.map f).eq)

private abbrev secondCone {J : Type u₄} [Category.{v₄} J]
    (D : J ⥤ StrictCategoricalPullback F G) (c : Cone (firstDiagram D)) :
    Cone (secondDiagram D ⋙ G) :=
  (Cone.postcompose (diagramIso D).hom).obj (F.mapCone c)

private noncomputable def isLimit_secondCone {J : Type u₄} [Category.{v₄} J]
    (D : J ⥤ StrictCategoricalPullback F G) {c : Cone (firstDiagram D)}
    (hc : IsLimit c) [PreservesLimit (firstDiagram D) F] :
    IsLimit (secondCone D c) :=
  (IsLimit.postcomposeHomEquiv (diagramIso D) (F.mapCone c)).symm
    (isLimitOfPreserves F hc)

private def secondConeIso {J : Type u₄} [Category.{v₄} J]
    {D : J ⥤ StrictCategoricalPullback F G} (s : Cone D) :
    secondCone D (firstProject s) ≅ G.mapCone (secondProject s) := by
  refine Cone.ext (eqToIso s.pt.eq) (fun j ↦ ?_)
  simp only [secondCone, Cone.postcompose_obj_π, NatTrans.comp_app,
    Functor.mapCone_π_app, diagramIso, eqToIso.hom]
  exact (s.π.app j).eq

private structure LimitData {J : Type u₄} [Category.{v₄} J]
    (D : J ⥤ StrictCategoricalPullback F G) (c : Cone (firstDiagram D)) where
  second : Cone (secondDiagram D)
  secondIsLimit : IsLimit second
  ptEq : F.obj c.pt = G.obj second.pt
  legEq (j : J) : F.map (c.π.app j) ≫ eqToHom (D.obj j).eq =
    eqToHom ptEq ≫ G.map (second.π.app j)

private noncomputable def makeLimitData {J : Type u₄} [Category.{v₄} J]
    (D : J ⥤ StrictCategoricalPullback F G) {c : Cone (firstDiagram D)}
    (hc : IsLimit c) [PreservesLimit (firstDiagram D) F]
    [CreatesLimit (secondDiagram D) G] [G.IsIsofibration] : LimitData D c := by
  let b := secondCone D c
  let hb : IsLimit b := isLimit_secondCone D hc
  let d : Cone (secondDiagram D) := liftLimit (K := secondDiagram D) (F := G) hb
  let e : G.mapCone d ≅ b := liftedLimitMapsToOriginal (K := secondDiagram D) (F := G) hb
  let e₀ : G.obj d.pt ≅ F.obj c.pt := (Cone.forget _).mapIso e
  let H := Functor.IsIsofibration.exists_iso_lift_dom G (a := d.pt) rfl e₀
  let x := H.choose
  let φ : d.pt ≅ x := H.choose_spec.choose
  let _ := H.choose_spec.choose_spec
  have hx : G.obj x = F.obj c.pt := IsHomLift.codomain_eq G e₀.hom φ.hom
  let _ : G.IsHomLift e₀.inv φ.inv := IsHomLift.inv_lift_inv G e₀ φ
  have hmapInv : G.map φ.inv = eqToHom hx ≫ e₀.inv := by
    simpa using IsHomLift.fac' G e₀.inv φ.inv
  refine ⟨d.extend φ.inv, IsLimit.ofIsoLimit
    (liftedLimitIsLimit (K := secondDiagram D) (F := G) hb)
    (Cone.extendIso d φ), hx.symm, fun j ↦ ?_⟩
  dsimp [Cone.extend]
  change b.π.app j = eqToHom hx.symm ≫ G.map (φ.inv ≫ d.π.app j)
  rw [G.map_comp, hmapInv]
  simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  have he : e₀.hom ≫ b.π.app j = G.map (d.π.app j) := e.hom.w j
  rw [← he]
  simp

private def LimitData.cone {J : Type u₄} [Category.{v₄} J]
    {D : J ⥤ StrictCategoricalPullback F G} {c : Cone (firstDiagram D)}
    (X : LimitData D c) : Cone D where
  pt := ⟨c.pt, X.second.pt, X.ptEq⟩
  π.app j := ⟨c.π.app j, X.second.π.app j, X.legEq j⟩
  π.naturality _ _ f := StrictCategoricalPullback.hom_ext
    (c.π.naturality f) (X.second.π.naturality f)

private lemma LimitData.lift_eq {J : Type u₄} [Category.{v₄} J]
    {D : J ⥤ StrictCategoricalPullback F G} {c : Cone (firstDiagram D)}
    (X : LimitData D c) (hc : IsLimit c) [PreservesLimit (firstDiagram D) F]
    [CreatesLimit (secondDiagram D) G] (s : Cone D) :
    F.map (hc.lift (firstProject s)) ≫ eqToHom X.ptEq =
      eqToHom s.pt.eq ≫ G.map (X.secondIsLimit.lift (secondProject s)) := by
  let hb : IsLimit (secondCone D c) := isLimit_secondCone D hc
  let _ : HasLimit (secondDiagram D ⋙ G) := HasLimit.mk ⟨secondCone D c, hb⟩
  apply (isLimitOfPreserves G X.secondIsLimit).hom_ext
  intro j
  simp only [Functor.mapCone_π_app, Category.assoc]
  rw [← X.legEq]
  rw [← Category.assoc (F.map _) (F.map _) (eqToHom _), ← F.map_comp, hc.fac]
  rw [← G.map_comp, X.secondIsLimit.fac]
  exact (s.π.app j).eq

private noncomputable def LimitData.isLimit {J : Type u₄} [Category.{v₄} J]
    {D : J ⥤ StrictCategoricalPullback F G} {c : Cone (firstDiagram D)}
    (X : LimitData D c) (hc : IsLimit c) [PreservesLimit (firstDiagram D) F]
    [CreatesLimit (secondDiagram D) G] : IsLimit X.cone where
  lift s := ⟨hc.lift (firstProject s),
    X.secondIsLimit.lift (secondProject s), X.lift_eq hc s⟩
  fac _s j := StrictCategoricalPullback.hom_ext (hc.fac _ j) (X.secondIsLimit.fac _ j)
  uniq s m hm := StrictCategoricalPullback.hom_ext
    (hc.uniq (firstProject s) m.fst
      (fun j ↦ congrArg StrictCategoricalPullback.Hom.fst (hm j)))
    (X.secondIsLimit.uniq (secondProject s) m.snd
      (fun j ↦ congrArg StrictCategoricalPullback.Hom.snd (hm j)))

@[instance_reducible]
private noncomputable def createsLimit {J : Type u₄} [Category.{v₄} J]
    (D : J ⥤ StrictCategoricalPullback F G) [PreservesLimit (firstDiagram D) F]
    [CreatesLimit (secondDiagram D) G] [G.IsIsofibration] :
    CreatesLimit D (π₁ F G) where
  lifts c hc := by
    let X := makeLimitData D hc
    exact ⟨X.cone, Cone.ext (Iso.refl _) (fun _ ↦ (Category.id_comp _).symm)⟩
  reflects {s} hs := by
    let hc : IsLimit (firstProject s) := hs
    have hGs : IsLimit (G.mapCone (secondProject s)) :=
      IsLimit.ofIsoLimit (isLimit_secondCone D hc) (secondConeIso s)
    have hs' : IsLimit (secondProject s) := isLimitOfReflects G hGs
    let X : LimitData D (firstProject s) :=
      ⟨secondProject s, hs', s.pt.eq, fun j ↦ (s.π.app j).eq⟩
    exact ⟨X.isLimit hc⟩

@[instance_reducible]
private noncomputable def createsLimitsOfSize [PreservesLimitsOfSize.{w, w} F]
    [CreatesLimitsOfSize.{w, w} G] [G.IsIsofibration] :
    CreatesLimitsOfSize.{w, w} (π₁ F G) where
  CreatesLimitsOfShape {_J} := { CreatesLimit {D} := createsLimit D }

end TauCeti.StrictCategoricalPullback

namespace CategoryTheory.Functor

open CategoryTheory Limits

universe w v₁ v₂ u₁ u₂

variable {C : Type u₁} {M : Type u₂} [Category.{v₁} C] [Category.{v₂} M]

private lemma isCardinalAccessible_mapArrow (U : C ⥤ M) (κ : Cardinal.{w})
    [Fact κ.IsRegular] [IsCardinalAccessibleCategory C κ] [U.IsCardinalAccessible κ] :
    U.mapArrow.IsCardinalAccessible κ := by
  refine ⟨fun J _ _ ↦ ⟨fun {K} ↦ ?_⟩⟩
  have := U.preservesColimitsOfShape_of_isCardinalAccessible κ J
  have := (Arrow.leftFunc : Arrow C ⥤ C).preservesColimitsOfShape_of_isCardinalAccessible κ J
  have := (Arrow.rightFunc : Arrow C ⥤ C).preservesColimitsOfShape_of_isCardinalAccessible κ J
  exact { preserves {c} hc := ⟨by
    apply Comma.fstSndJointlyReflectColimit
    · exact isColimitOfPreserves U (isColimitOfPreserves Arrow.leftFunc hc)
    · exact isColimitOfPreserves U (isColimitOfPreserves Arrow.rightFunc hc)⟩ }

private lemma isAccessible_mapArrow [IsAccessibleCategory.{w} C]
    [IsAccessibleCategory.{w} M] (U : C ⥤ M) [U.IsAccessible.{w}] :
    U.mapArrow.IsAccessible.{w} := by
  obtain ⟨κ, _, hC, _, hU, _⟩ := IsCardinalAccessibleCategory.uniformization U
  let _ : IsCardinalAccessibleCategory C κ := hC
  let _ : U.IsCardinalAccessible κ := hU
  exact ⟨κ, inferInstance, isCardinalAccessible_mapArrow U κ⟩

private theorem preservesLimit_mapArrow (U : C ⥤ M) {J : Type w} [Category.{w} J]
    [HasLimitsOfShape J C] [PreservesLimitsOfShape J U]
    (D : J ⥤ Comma (𝟭 C) (𝟭 C)) : PreservesLimit D U.mapArrow :=
  preservesLimit_of_preserves_limit_cone
    (Comma.coneOfPreservesIsLimit D (limit.isLimit _) (limit.isLimit _))
    (by
      apply Comma.fstSndJointlyReflectLimit
      · exact isLimitOfPreserves U (limit.isLimit _)
      · exact isLimitOfPreserves U (limit.isLimit _))

private theorem preservesLimitsOfSize_mapArrow (U : C ⥤ M)
    [HasLimitsOfSize.{w, w} C] [PreservesLimitsOfSize.{w, w} U] :
    PreservesLimitsOfSize.{w, w} U.mapArrow where
  preservesLimitsOfShape {_J} _ :=
    { preservesLimit {_D} := preservesLimit_mapArrow U _D }

end CategoryTheory.Functor

namespace CategoryTheory.MorphismProperty

open CategoryTheory Limits TauCeti

universe w v₁ v₂ u₁ u₂

variable {C : Type u₁} {M : Type u₂} [Category.{v₁} C] [Category.{v₂} M]
  {L R : MorphismProperty M} (U : C ⥤ M) (h : IsAccessibleWFS.{w} L R)
  [IsLocallyPresentable.{w} C] [U.IsRightAdjoint]

omit [IsLocallyPresentable.{w} C] [U.IsRightAdjoint] in
/-- The strict image of the first projection is the inverse image of the right class. -/
lemma image_clovR_rightLifted_π₁ :
    ObjectProperty.ofObj (StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)).obj =
        (R.inverseImage U).objectPropertyArrow := by
  let _ : IsWeakFactorizationSystem L R := h.isWeakFactorizationSystem
  ext f
  constructor
  · intro hf
    obtain ⟨X, rfl⟩ := (ObjectProperty.ofObj_iff _ _).mp hf
    exact (FunctorialFactorizationData.ClovR.right_iff_exists_forget_obj_eq
      h.functorialFactorizationData (U.mapArrow.obj X.fst)).mpr ⟨X.snd, X.eq.symm⟩
  · intro hf
    obtain ⟨A, hA⟩ := (FunctorialFactorizationData.ClovR.right_iff_exists_forget_obj_eq
      h.functorialFactorizationData (U.mapArrow.obj f)).mp hf
    exact (ObjectProperty.ofObj_iff _ _).mpr ⟨⟨f, A, hA.symm⟩, rfl⟩

private lemma isAccessibleCategory_clovR_rightLifted :
    IsAccessibleCategory.{w} (StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)) := by
  let _ : IsLocallyPresentable.{w} M := h.isLocallyPresentable
  let _ : h.functorialFactorizationData.Z.IsAccessible.{w} :=
    h.functorialFactorizationData_Z_isAccessible
  let _ : U.IsAccessible.{w} := U.isAccessible_of_isRightAdjoint
  let _ : U.mapArrow.IsAccessible.{w} := Functor.isAccessible_mapArrow U
  let _ : (FunctorialFactorizationData.ClovR.forget
      h.functorialFactorizationData).IsAccessible.{w} :=
    (FunctorialFactorizationData.ClovR.forget
      h.functorialFactorizationData).isAccessible_of_isRightAdjoint
  let _ : IsAccessibleCategory.{w} (CategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)) :=
    CategoricalPullbackAccessible.isAccessibleCategory_categoricalPullback _ _
  exact (StrictCategoricalPullback.categoricalPullbackEquivalence _ _).symm.isAccessibleCategory

private lemma isAccessible_clovR_rightLifted_π₁ :
    (StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget
        h.functorialFactorizationData)).IsAccessible.{w} := by
  let _ : IsLocallyPresentable.{w} M := h.isLocallyPresentable
  let _ : h.functorialFactorizationData.Z.IsAccessible.{w} :=
    h.functorialFactorizationData_Z_isAccessible
  let _ : U.IsAccessible.{w} := U.isAccessible_of_isRightAdjoint
  let _ : U.mapArrow.IsAccessible.{w} := Functor.isAccessible_mapArrow U
  let _ : (FunctorialFactorizationData.ClovR.forget
      h.functorialFactorizationData).IsAccessible.{w} :=
    (FunctorialFactorizationData.ClovR.forget
      h.functorialFactorizationData).isAccessible_of_isRightAdjoint
  let _ : IsAccessibleCategory.{w} (CategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)) :=
    CategoricalPullbackAccessible.isAccessibleCategory_categoricalPullback _ _
  let _ : IsAccessibleCategory.{w} (StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)) :=
    isAccessibleCategory_clovR_rightLifted U h
  let E := StrictCategoricalPullback.categoricalPullbackEquivalence U.mapArrow
    (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)
  let _ : (StrictCategoricalPullback.toCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)).IsRightAdjoint :=
    E.symm.isRightAdjoint_inverse
  let _ : (StrictCategoricalPullback.toCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget
      h.functorialFactorizationData)).IsAccessible.{w} :=
    Functor.isAccessible_of_isRightAdjoint
      (StrictCategoricalPullback.toCategoricalPullback U.mapArrow
        (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData))
  let _ : (CategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget
      h.functorialFactorizationData)).IsAccessible.{w} :=
    CategoricalPullbackAccessible.π₁_isAccessible _ _
  have hcomp : (StrictCategoricalPullback.toCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData) ⋙
      CategoricalPullback.π₁ U.mapArrow
        (FunctorialFactorizationData.ClovR.forget
      h.functorialFactorizationData)).IsAccessible.{w} :=
    inferInstance
  rw [StrictCategoricalPullback.toCategoricalPullback_comp_π₁] at hcomp
  exact hcomp

/-- The strict pullback is locally presentable when `h` is accessible, `C` is locally
presentable, and `U` is a right adjoint. -/
lemma isLocallyPresentable_clovR_rightLifted :
    IsLocallyPresentable.{w} (StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)) := by
  let _ : IsLocallyPresentable.{w} M := h.isLocallyPresentable
  let _ : h.functorialFactorizationData.Z.IsAccessible.{w} :=
    h.functorialFactorizationData_Z_isAccessible
  let _ : PreservesLimitsOfSize.{w, w} U :=
    (Adjunction.ofIsRightAdjoint U).rightAdjoint_preservesLimits
  let _ : PreservesLimitsOfSize.{w, w} U.mapArrow :=
    Functor.preservesLimitsOfSize_mapArrow U
  let _ : HasLimitsOfSize.{w, w} (Arrow C) := ⟨fun _ _ ↦ inferInstance⟩
  let _ : CreatesLimitsOfSize.{w, w}
      (StrictCategoricalPullback.π₁ U.mapArrow
        (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)) :=
    StrictCategoricalPullback.createsLimitsOfSize
  let _ : HasLimitsOfSize.{w, w}
      (StrictCategoricalPullback U.mapArrow
        (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)) :=
    hasLimits_of_hasLimits_createsLimits
      (StrictCategoricalPullback.π₁ U.mapArrow
        (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData))
  let _ : IsAccessibleCategory.{w}
      (StrictCategoricalPullback U.mapArrow
        (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)) :=
    isAccessibleCategory_clovR_rightLifted U h
  let _ : HasColimitsOfSize.{w, w}
      (StrictCategoricalPullback U.mapArrow
        (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)) :=
    IsAccessibleCategory.hasColimitsOfSize _
  obtain ⟨κ, hκ, hP⟩ := IsAccessibleCategory.exists_cardinal.{w}
    (StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData))
  let _ : IsCardinalAccessibleCategory
    (StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)) κ := hP
  exact ⟨κ, hκ, { }⟩

/-- The first projection is a right adjoint under the same accessibility and adjunction
hypotheses. -/
lemma isRightAdjoint_clovR_rightLifted_π₁ :
    (StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)).IsRightAdjoint := by
  let _ : IsLocallyPresentable.{w} M := h.isLocallyPresentable
  let _ : IsLocallyPresentable.{w} (StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)) :=
    isLocallyPresentable_clovR_rightLifted U h
  let _ : PreservesLimitsOfSize.{w, w} U :=
    (Adjunction.ofIsRightAdjoint U).rightAdjoint_preservesLimits
  let _ : PreservesLimitsOfSize.{w, w} U.mapArrow :=
    Functor.preservesLimitsOfSize_mapArrow U
  let _ : HasLimitsOfSize.{w, w} (Arrow C) := ⟨fun _ _ ↦ inferInstance⟩
  let _ : CreatesLimitsOfSize.{w, w}
      (StrictCategoricalPullback.π₁ U.mapArrow
        (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)) :=
    StrictCategoricalPullback.createsLimitsOfSize
  let _ : PreservesLimitsOfSize.{w, w}
      (StrictCategoricalPullback.π₁ U.mapArrow
        (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)) := inferInstance
  rw [Functor.isRightAdjoint_iff_isAccessible_and_preservesLimits]
  exact ⟨isAccessible_clovR_rightLifted_π₁ U h, inferInstance⟩

omit [IsLocallyPresentable.{w} C] [U.IsRightAdjoint] in
/-- The first projection is an isofibration. -/
lemma isIsofibration_clovR_rightLifted_π₁ :
    (StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)).IsIsofibration :=
  StrictCategoricalPullback.isIsofibration_π₁ _ _

/-- For an accessible weak factorization system on `M`, a right adjoint `U : C ⥤ M` from a
locally presentable category gives a locally presentable strict pullback of cloven right maps.
Its first projection is a right-adjoint isofibration with strict image `R.inverseImage U`. -/
theorem clovR_rightLifted_package :
    IsLocallyPresentable.{w} (StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)) ∧
    (StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)).IsRightAdjoint ∧
    (StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)).IsIsofibration ∧
    ObjectProperty.ofObj (StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)).obj =
        (R.inverseImage U).objectPropertyArrow :=
  ⟨isLocallyPresentable_clovR_rightLifted U h, isRightAdjoint_clovR_rightLifted_π₁ U h,
    isIsofibration_clovR_rightLifted_π₁ U h, image_clovR_rightLifted_π₁ U h⟩

/-- The identity functor on `Type 0` instantiates the full accessible-right-lifting package. -/
theorem clovR_rightLifted_type_zero_package :
    IsLocallyPresentable.{0} (StrictCategoricalPullback (𝟭 (Type 0)).mapArrow
      (FunctorialFactorizationData.ClovR.forget
        (isAccessibleWFS_isomorphisms_top (C := Type 0)).functorialFactorizationData)) ∧
    (StrictCategoricalPullback.π₁ (𝟭 (Type 0)).mapArrow
      (FunctorialFactorizationData.ClovR.forget
        (isAccessibleWFS_isomorphisms_top
          (C := Type 0)).functorialFactorizationData)).IsRightAdjoint ∧
    (StrictCategoricalPullback.π₁ (𝟭 (Type 0)).mapArrow
      (FunctorialFactorizationData.ClovR.forget
        (isAccessibleWFS_isomorphisms_top
          (C := Type 0)).functorialFactorizationData)).IsIsofibration ∧
    ObjectProperty.ofObj (StrictCategoricalPullback.π₁ (𝟭 (Type 0)).mapArrow
      (FunctorialFactorizationData.ClovR.forget
        (isAccessibleWFS_isomorphisms_top (C := Type 0)).functorialFactorizationData)).obj =
      ((⊤ : MorphismProperty (Type 0)).inverseImage (𝟭 (Type 0))).objectPropertyArrow :=
  clovR_rightLifted_package (𝟭 (Type 0))
    (isAccessibleWFS_isomorphisms_top (C := Type 0))

/-- For the identity adjunction on `Type 0`, every arrow belongs to the strict image. -/
theorem clovR_rightLifted_type_zero_mem_image_iff (f : Arrow (Type 0)) :
    ObjectProperty.ofObj (StrictCategoricalPullback.π₁ (𝟭 (Type 0)).mapArrow
      (FunctorialFactorizationData.ClovR.forget
        (isAccessibleWFS_isomorphisms_top (C := Type 0)).functorialFactorizationData)).obj f ↔
      True := by
  rw [image_clovR_rightLifted_π₁ (𝟭 (Type 0))
    (isAccessibleWFS_isomorphisms_top (C := Type 0))]
  rfl

/-- The identity arrow on `Bool` gives an exact strict-image membership witness. -/
theorem clovR_rightLifted_type_zero_id_mem_image :
    ObjectProperty.ofObj (StrictCategoricalPullback.π₁ (𝟭 (Type 0)).mapArrow
      (FunctorialFactorizationData.ClovR.forget
        (isAccessibleWFS_isomorphisms_top (C := Type 0)).functorialFactorizationData)).obj
      (CategoryTheory.Arrow.mk (𝟙 Bool)) :=
  (clovR_rightLifted_type_zero_mem_image_iff _).mpr trivial

end CategoryTheory.MorphismProperty
