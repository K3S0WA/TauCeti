/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Projective.WellOrder.FactorizationRecursion
public import Mathlib.CategoryTheory.Limits.Final

/-!
# Reindexing latching data on a well-order

An initial-segment embedding induces order isomorphisms between strict initial intervals.
The resulting colimit comparison transports relative-latching presentations. Together with
transfinite lifting and the colimit-constant adjunction, this gives the left-lifting property
of the induced map between restricted colimits.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty Opposite

universe w v u

namespace HomotopicalAlgebra.Projective.WellOrder

variable {J K : Type w} [LinearOrder J] [LinearOrder K]
  {C : Type u} [Category.{v} C]

/-- The strict-interval isomorphism induced by an initial-segment embedding. -/
noncomputable abbrev initialSegIioIso (f : K ≤i J) (k : K) : Set.Iio k ≃o Set.Iio (f k) where
  toFun a := ⟨f a, f.map_rel_iff.2 a.property⟩
  invFun b := ⟨Classical.choose (f.exists_eq_iff_rel.1 b.property),
    (Classical.choose_spec (f.exists_eq_iff_rel.1 b.property)).2⟩
  left_inv a := Subtype.ext (f.inj.1 (Classical.choose_spec
    (f.exists_eq_iff_rel.1 (show f a < f k from f.map_rel_iff.2 a.property))).1)
  right_inv b := Subtype.ext (Classical.choose_spec
    (f.exists_eq_iff_rel.1 b.property)).1
  map_rel_iff' {_a _b} := f.le_iff_le

@[simp]
lemma restriction_initialSegIioIso_obj (f : K ≤i J) (S : J ⥤ C) (k : K)
    (a : Set.Iio k) :
    (restriction S (f k)).obj ((initialSegIioIso f k).equivalence.functor.obj a) =
      S.obj (f a.val) := rfl

/-- The diagram below an initial-segment embedding is reindexing of the original diagram. -/
noncomputable def restrictionInitialSegIso (f : K ≤i J) (S : J ⥤ C) (k : K) :
    (initialSegIioIso f k).equivalence.functor ⋙ restriction S (f k) ≅
      restriction (f.monotone.functor ⋙ S) k :=
  NatIso.ofComponents (fun a ↦ eqToIso (restriction_initialSegIioIso_obj f S k a)) (by
    intro a b g
    change S.map _ ≫ 𝟙 _ = 𝟙 _ ≫ S.map _
    rw [Category.comp_id, Category.id_comp]
    apply congrArg (fun q ↦ S.map q)
    exact Subsingleton.elim _ _)

@[simp]
lemma restrictionInitialSegIso_inv_app (f : K ≤i J) (S : J ⥤ C) (k : K)
    (a : Set.Iio k) : (restrictionInitialSegIso f S k).inv.app a =
      eqToHom (restriction_initialSegIioIso_obj f S k a).symm := rfl

/-- Comparison of latching objects along an initial-segment embedding. -/
noncomputable def latchingObjInitialSegIso [HasColimitsOfSize.{w, w} C]
    (f : K ≤i J) (S : J ⥤ C) (k : K) :
    latchingObj (f.monotone.functor ⋙ S) k ≅ latchingObj S (f k) :=
  HasColimit.isoOfEquivalence
    (F := restriction (f.monotone.functor ⋙ S) k) (G := restriction S (f k))
    (initialSegIioIso f k).equivalence (restrictionInitialSegIso f S k)

@[simp, reassoc]
lemma latchingObjInitialSegIso_hom_latchingMap [HasColimitsOfSize.{w, w} C]
    (f : K ≤i J) (S : J ⥤ C) (k : K) :
    (latchingObjInitialSegIso f S k).hom ≫ latchingMap S (f k) =
      latchingMap (f.monotone.functor ⋙ S) k := by
  apply colimit.hom_ext
  intro a
  rw [← Category.assoc, latchingObjInitialSegIso, HasColimit.ι_isoOfEquivalence_hom]
  simp only [Functor.comp_obj, Monotone.functor_obj, Set.principalSegIio_apply,
    restrictionInitialSegIso_inv_app, Category.assoc, colimit_ι_latchingMap, Functor.comp_map,
    Monotone.functor_map_homOfLE]
  apply eq_of_heq
  exact eqToHom_comp_heq _ (restriction_initialSegIioIso_obj f S k a).symm

@[simp, reassoc]
lemma latchingObjInitialSegIso_hom_colimMap [HasColimitsOfSize.{w, w} C]
    (f : K ≤i J) {S T : J ⥤ C} (φ : S ⟶ T) (k : K) :
    (latchingObjInitialSegIso f S k).hom ≫ colimMap (restrictionMap φ (f k)) =
      colimMap (restrictionMap (Functor.whiskerLeft f.monotone.functor φ) k) ≫
        (latchingObjInitialSegIso f T k).hom := by
  apply colimit.hom_ext
  intro a
  simp [latchingObjInitialSegIso, restrictionMap]

/-- Transport a latching presentation along an initial-segment embedding. -/
noncomputable def LatchingData.reindexInitialSeg [HasColimitsOfSize.{w, w} C]
    (f : K ≤i J) {S T : J ⥤ C} {φ : S ⟶ T} (k : K) (d : LatchingData φ (f k)) :
    LatchingData (Functor.whiskerLeft f.monotone.functor φ) k where
  P := d.P
  inl := d.inl
  inr := (latchingObjInitialSegIso f T k).hom ≫ d.inr
  isPushout := d.isPushout.of_iso' (latchingObjInitialSegIso f S k) (Iso.refl _)
    (latchingObjInitialSegIso f T k) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
  corner := d.corner
  inl_corner := d.inl_corner
  inr_corner := by
    rw [Category.assoc, d.inr_corner, latchingObjInitialSegIso_hom_latchingMap]

/-- Transport a restricted latching presentation back to the ambient diagram. -/
@[implicit_reducible]
noncomputable def LatchingData.unreindexInitialSeg [HasColimitsOfSize.{w, w} C]
    (f : K ≤i J) {S T : J ⥤ C} {φ : S ⟶ T} (k : K)
    (d : LatchingData (Functor.whiskerLeft f.monotone.functor φ) k) :
    LatchingData φ (f k) where
  P := d.P
  inl := d.inl
  inr := (latchingObjInitialSegIso f T k).inv ≫ d.inr
  isPushout := d.isPushout.of_iso' (latchingObjInitialSegIso f S k).symm (Iso.refl _)
    (latchingObjInitialSegIso f T k).symm (Iso.refl _)
    (by simp [← latchingObjInitialSegIso_hom_latchingMap])
    (by
      rw [← cancel_epi (latchingObjInitialSegIso f S k).hom]
      simp only [Iso.symm_hom, Iso.hom_inv_id_assoc,
        latchingObjInitialSegIso_hom_colimMap_assoc, Iso.hom_inv_id, Category.comp_id])
    (by simp) (by simp)
  corner := d.corner
  inl_corner := d.inl_corner
  inr_corner := by
    rw [Category.assoc, d.inr_corner, ← latchingObjInitialSegIso_hom_latchingMap,
      Iso.inv_hom_id_assoc]

/-- Membership is preserved when a latching presentation is transported back. -/
lemma LatchingData.unreindexInitialSeg_mem [HasColimitsOfSize.{w, w} C]
    (I : MorphismProperty C) (f : K ≤i J) {S T : J ⥤ C} {φ : S ⟶ T} (k : K)
    (d : LatchingData (Functor.whiskerLeft f.monotone.functor φ) k)
    (hd : I d.corner) : I (d.unreindexInitialSeg f k).corner := hd

/-- Relative-latching membership at a stage in the image of an initial segment. -/
lemma relative_at_initialSeg [HasColimitsOfSize.{w, w} C]
    (I : MorphismProperty C) (f : K ≤i J) {S T : J ⥤ C} {φ : S ⟶ T}
    (hφ : Relative I (Functor.whiskerLeft f.monotone.functor φ)) (k : K) :
    ∃ d : LatchingData φ (f k), I d.corner := by
  obtain ⟨d, hd⟩ := hφ k
  exact ⟨d.unreindexInitialSeg f k, hd⟩

/-- Relative-latching membership is preserved by initial-segment reindexing. -/
lemma relative_whisker_initialSeg [HasColimitsOfSize.{w, w} C]
    (I : MorphismProperty C) (f : K ≤i J) {S T : J ⥤ C} {φ : S ⟶ T}
    (hφ : Relative I φ) : Relative I (Functor.whiskerLeft f.monotone.functor φ) := by
  intro k
  obtain ⟨d, hd⟩ := hφ (f k)
  exact ⟨d.reindexInitialSeg f k, hd⟩

/-- The LLP of a relative map against a levelwise class passes to its restricted colimit. -/
lemma colimMap_mem_of_relative [WellFoundedLT K]
    [HasColimitsOfSize.{w, w} C] [HasPushouts C]
    (I K' : MorphismProperty C) {S T : K ⥤ C} (φ : S ⟶ T)
    (hφ : Relative I φ) (hI : I = K'.llp) : I (colimMap φ) := by
  have hlift : ∀ {A B X' Y' : C} (i : A ⟶ B) (p : X' ⟶ Y'),
      I i → K' p → HasLiftingProperty i p := by
    intro A B X' Y' i p hi hp'
    rw [hI] at hi
    exact hi p hp'
  rw [hI]
  intro A B p hp
  rw [colimMap_eq, (colimConstAdj (J := K) (C := C)).hasLiftingProperty_iff]
  exact LiftOn.hasLiftingProperty_of_relative hφ
    hlift (fun _ ↦ hp)

end HomotopicalAlgebra.Projective.WellOrder
