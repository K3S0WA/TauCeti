/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.PrincipalSeg
public import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory

/-!
# Latching maps for diagrams on a well-order

The latching object at `t` is the colimit over the strict initial segment below `t`.
The relative latching map of a natural transformation is the corner map of the
resulting pushout square. We package both its canonical form and arbitrary pushout
presentations, and make the canonical construction functorial so that the relative
classes are stable under retracts.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty

universe w v u

namespace HomotopicalAlgebra.Projective.WellOrder

variable {J : Type w} [LinearOrder J] {C : Type u} [Category.{v} C]

/-- The strict initial segment of a diagram below `t`. -/
abbrev restriction (X : J ⥤ C) (t : J) : Set.Iio t ⥤ C :=
  (Set.principalSegIio t).monotone.functor ⋙ X

/-- The natural transformation induced on strict initial segments. -/
abbrev restrictionMap {S T : J ⥤ C} (φ : S ⟶ T) (t : J) :
    restriction S t ⟶ restriction T t :=
  Functor.whiskerLeft _ φ

/-- The latching object of a diagram at `t`. -/
noncomputable abbrev latchingObj (X : J ⥤ C) (t : J) [HasColimit (restriction X t)] : C :=
  colimit (restriction X t)

/-- The canonical map from the latching object to the value at `t`. -/
noncomputable def latchingMap (X : J ⥤ C) (t : J) [HasColimit (restriction X t)] :
    latchingObj X t ⟶ X.obj t :=
  colimit.desc _ ((Set.principalSegIio t).cocone X)

@[simp, reassoc]
lemma colimit_ι_latchingMap (X : J ⥤ C) (t : J) [HasColimit (restriction X t)]
    (s : Set.Iio t) :
    colimit.ι (restriction X t) s ≫ latchingMap X t = X.map (homOfLE s.property.le) := by
  simp [latchingMap]

/-- Naturality of the ordinary latching maps. -/
lemma latchingMap_naturality {S T : J ⥤ C} (φ : S ⟶ T) (t : J)
    [HasColimit (restriction S t)] [HasColimit (restriction T t)] :
    latchingMap S t ≫ φ.app t = colimMap (restrictionMap φ t) ≫ latchingMap T t := by
  apply colimit.hom_ext
  intro s
  simp only [colimit_ι_latchingMap_assoc, ι_colimMap_assoc, restrictionMap,
    colimit_ι_latchingMap, Functor.whiskerLeft_app]
  exact φ.naturality (homOfLE s.property.le)

/-- The relative latching map of a natural transformation at `t`. -/
noncomputable def relativeLatchingMap {S T : J ⥤ C} (φ : S ⟶ T) (t : J)
    [HasColimit (restriction S t)] [HasColimit (restriction T t)]
    [HasPushout (latchingMap S t) (colimMap (restrictionMap φ t))] :
    pushout (latchingMap S t) (colimMap (restrictionMap φ t)) ⟶ T.obj t :=
  pushout.desc (φ.app t) (latchingMap T t) (latchingMap_naturality φ t)

@[simp, reassoc]
lemma pushout_inl_relativeLatchingMap {S T : J ⥤ C} (φ : S ⟶ T) (t : J)
    [HasColimit (restriction S t)] [HasColimit (restriction T t)]
    [HasPushout (latchingMap S t) (colimMap (restrictionMap φ t))] :
    pushout.inl (latchingMap S t) (colimMap (restrictionMap φ t)) ≫
      relativeLatchingMap φ t = φ.app t := by
  simp [relativeLatchingMap]

@[simp, reassoc]
lemma pushout_inr_relativeLatchingMap {S T : J ⥤ C} (φ : S ⟶ T) (t : J)
    [HasColimit (restriction S t)] [HasColimit (restriction T t)]
    [HasPushout (latchingMap S t) (colimMap (restrictionMap φ t))] :
    pushout.inr (latchingMap S t) (colimMap (restrictionMap φ t)) ≫
      relativeLatchingMap φ t = latchingMap T t := by
  simp [relativeLatchingMap]

/-- An arbitrary pushout presentation of a relative latching map. -/
structure LatchingData {S T : J ⥤ C} (φ : S ⟶ T) (t : J)
    [HasColimit (restriction S t)] [HasColimit (restriction T t)] where
  P : C
  inl : S.obj t ⟶ P
  inr : latchingObj T t ⟶ P
  isPushout : IsPushout (latchingMap S t) (colimMap (restrictionMap φ t)) inl inr
  corner : P ⟶ T.obj t
  inl_corner : inl ≫ corner = φ.app t
  inr_corner : inr ≫ corner = latchingMap T t

/-- The chosen pushout supplies relative latching data. -/
noncomputable def LatchingData.canonical {S T : J ⥤ C} (φ : S ⟶ T) (t : J)
    [HasColimit (restriction S t)] [HasColimit (restriction T t)]
    [HasPushout (latchingMap S t) (colimMap (restrictionMap φ t))] :
    LatchingData φ t where
  P := pushout (latchingMap S t) (colimMap (restrictionMap φ t))
  inl := pushout.inl _ _
  inr := pushout.inr _ _
  isPushout := .of_hasPushout _ _
  corner := relativeLatchingMap φ t
  inl_corner := by simp
  inr_corner := by simp

@[simp]
lemma colimMap_restriction_id (X : J ⥤ C) (t : J) [HasColimit (restriction X t)] :
    colimMap (𝟙 (restriction X t)) = 𝟙 _ := by
  apply colimit.hom_ext
  intro s
  simp

lemma colimMap_restriction_comp {X Y Z : J ⥤ C} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (t : J)
    [HasColimit (restriction X t)] [HasColimit (restriction Y t)]
    [HasColimit (restriction Z t)] :
    colimMap (restrictionMap (φ ≫ ψ) t) =
      colimMap (restrictionMap φ t) ≫ colimMap (restrictionMap ψ t) := by
  apply colimit.hom_ext
  intro s
  simp [restrictionMap]

/-- A natural transformation is relative for `I` when every latching corner is in `I`. -/
def Relative (I : MorphismProperty C) [HasColimitsOfSize.{w, w} C] :
    MorphismProperty (J ⥤ C) :=
  fun _ _ φ ↦ ∀ t, ∃ d : LatchingData φ t, I d.corner

lemma relative_iff (I : MorphismProperty C) [HasColimitsOfSize.{w, w} C]
    [HasPushouts C] [I.RespectsIso] {S T : J ⥤ C} (φ : S ⟶ T) :
    Relative I φ ↔ ∀ t, I (relativeLatchingMap φ t) := by
  constructor
  · intro h t
    obtain ⟨d, hd⟩ := h t
    have eq : d.corner = d.isPushout.isoPushout.hom ≫ relativeLatchingMap φ t := by
      apply d.isPushout.hom_ext
      · rw [← Category.assoc, d.isPushout.inl_isoPushout_hom,
          pushout_inl_relativeLatchingMap, d.inl_corner]
      · rw [← Category.assoc, d.isPushout.inr_isoPushout_hom,
          pushout_inr_relativeLatchingMap, d.inr_corner]
    rw [eq] at hd
    exact (I.cancel_left_of_respectsIso _ _).1 hd
  · intro h t
    exact ⟨LatchingData.canonical φ t, h t⟩

lemma LatchingData.corner_mem_iff (I : MorphismProperty C) [I.RespectsIso]
    {S T : J ⥤ C} {φ : S ⟶ T} {t : J} [HasColimit (restriction S t)]
    [HasColimit (restriction T t)] (d d' : LatchingData φ t) :
    I d.corner ↔ I d'.corner := by
  have eq : d.corner = (d.isPushout.isoIsPushout _ _ d'.isPushout).hom ≫ d'.corner := by
    apply d.isPushout.hom_ext
    · rw [← Category.assoc, d.isPushout.inl_isoIsPushout_hom, d'.inl_corner, d.inl_corner]
    · rw [← Category.assoc, d.isPushout.inr_isoIsPushout_hom, d'.inr_corner, d.inr_corner]
  rw [eq]
  exact I.cancel_left_of_respectsIso _ _

/-- The comparison of two relative latching objects induced by a morphism of arrows. -/
noncomputable def relativeLatchingObjMap {Φ Ψ : Arrow (J ⥤ C)} (τ : Φ ⟶ Ψ) (t : J)
    [HasColimitsOfSize.{w, w} C] [HasPushouts C] :
    pushout (latchingMap Φ.left t) (colimMap (restrictionMap Φ.hom t)) ⟶
      pushout (latchingMap Ψ.left t) (colimMap (restrictionMap Ψ.hom t)) :=
  pushout.desc
    (τ.left.app t ≫ pushout.inl (latchingMap Ψ.left t) (colimMap (restrictionMap Ψ.hom t)))
    (colimMap (restrictionMap τ.right t) ≫
      pushout.inr (latchingMap Ψ.left t) (colimMap (restrictionMap Ψ.hom t))) (by
    rw [← Category.assoc, ← Category.assoc, latchingMap_naturality, Category.assoc,
      pushout.condition, ← Category.assoc, ← colimMap_restriction_comp,
      ← colimMap_restriction_comp]
    congr 2
    exact congrArg (fun q ↦ restrictionMap q t) τ.w)

@[simp, reassoc]
lemma pushout_inl_relativeLatchingObjMap {Φ Ψ : Arrow (J ⥤ C)} (τ : Φ ⟶ Ψ) (t : J)
    [HasColimitsOfSize.{w, w} C] [HasPushouts C] :
    pushout.inl (latchingMap Φ.left t) (colimMap (restrictionMap Φ.hom t)) ≫
      relativeLatchingObjMap τ t = τ.left.app t ≫
        pushout.inl (latchingMap Ψ.left t) (colimMap (restrictionMap Ψ.hom t)) := by
  simp [relativeLatchingObjMap]

@[simp, reassoc]
lemma pushout_inr_relativeLatchingObjMap {Φ Ψ : Arrow (J ⥤ C)} (τ : Φ ⟶ Ψ) (t : J)
    [HasColimitsOfSize.{w, w} C] [HasPushouts C] :
    pushout.inr (latchingMap Φ.left t) (colimMap (restrictionMap Φ.hom t)) ≫
      relativeLatchingObjMap τ t = colimMap (restrictionMap τ.right t) ≫
        pushout.inr (latchingMap Ψ.left t) (colimMap (restrictionMap Ψ.hom t)) := by
  simp [relativeLatchingObjMap]

/-- Relative latching maps are functorial in morphisms of arrows. -/
noncomputable def relativeLatchingFunctor [HasColimitsOfSize.{w, w} C] [HasPushouts C]
    (t : J) : Arrow (J ⥤ C) ⥤ Arrow C where
  obj Φ := Arrow.mk (relativeLatchingMap Φ.hom t)
  map {Φ Ψ} τ := Arrow.homMk (relativeLatchingObjMap τ t) (τ.right.app t) (by
    change relativeLatchingObjMap τ t ≫ relativeLatchingMap Ψ.hom t =
      relativeLatchingMap Φ.hom t ≫ τ.right.app t
    apply pushout.hom_ext
    · simp only [pushout_inl_relativeLatchingObjMap_assoc,
        pushout_inl_relativeLatchingMap, pushout_inl_relativeLatchingMap_assoc]
      exact congrArg (fun q ↦ q.app t) τ.w
    · simp only [pushout_inr_relativeLatchingObjMap_assoc,
        pushout_inr_relativeLatchingMap, pushout_inr_relativeLatchingMap_assoc]
      exact (latchingMap_naturality τ.right t).symm)
  map_id Φ := by
    apply Arrow.hom_ext
    · apply pushout.hom_ext <;> simp
    · rfl
  map_comp τ υ := by
    apply Arrow.hom_ext
    · change relativeLatchingObjMap (τ ≫ υ) t =
        relativeLatchingObjMap τ t ≫ relativeLatchingObjMap υ t
      apply pushout.hom_ext
      · simp only [pushout_inl_relativeLatchingObjMap,
          pushout_inl_relativeLatchingObjMap_assoc, Arrow.comp_left, NatTrans.comp_app,
          Category.assoc]
      · simp only [pushout_inr_relativeLatchingObjMap,
          pushout_inr_relativeLatchingObjMap_assoc, Arrow.comp_right,
          Category.assoc, colimMap_restriction_comp]
    · rfl

instance (I : MorphismProperty C) [HasColimitsOfSize.{w, w} C] [HasPushouts C]
    [I.IsStableUnderRetracts] : (Relative I (J := J)).IsStableUnderRetracts where
  of_retract {S T X Y} {φ ψ} h hψ := by
    rw [relative_iff] at hψ ⊢
    intro t
    apply I.of_retract (g := relativeLatchingMap ψ t) _ (hψ t)
    change Retract (Arrow.mk (relativeLatchingMap φ t))
      (Arrow.mk (relativeLatchingMap ψ t))
    simpa only [relativeLatchingFunctor, Arrow.mk_hom] using
      Retract.map h (relativeLatchingFunctor t)

end HomotopicalAlgebra.Projective.WellOrder
