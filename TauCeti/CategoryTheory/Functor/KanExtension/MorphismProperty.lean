/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Kan extensions of morphisms in a morphism property

Components of a natural transformation between pointwise Kan extensions inherit a morphism
property when the property is stable under the indexing colimits or limits. The comparison maps
from a replaced diagram also have explicit formulas through the canonical pointwise Kan
isomorphisms, together with their final and initial reindexing forms. These formulas are used to
compare derived Kan extensions with derived colimits and limits.

## References

* J. Lurie, *Higher topos theory*, Proposition A.2.8.9.
-/

public section

noncomputable section

namespace CategoryTheory.Functor

open CategoryTheory Category Limits

variable {C D M : Type*} [Category* C] [Category* D] [Category* M] (f : C ⥤ D)

/-- A component of a map between left Kan extensions inherits a morphism property when the
property is stable under the colimits computing that component. -/
lemma lan_map_mem [∀ X : C ⥤ M, f.HasLeftKanExtension X]
    (P : MorphismProperty M)
    (hP : ∀ d, P.IsStableUnderColimitsOfShape (CostructuredArrow f d))
    {X Y : C ⥤ M} [f.HasPointwiseLeftKanExtension X] [f.HasPointwiseLeftKanExtension Y]
    (τ : X ⟶ Y) (hτ : ∀ j, P (τ.app j)) (d : D) :
    P ((f.lan.map τ).app d) := by
  let EX := LeftExtension.mk (f.lan.obj X) (f.lanUnit.app X)
  let EY := LeftExtension.mk (f.lan.obj Y) (f.lanUnit.app Y)
  have hX : EX.IsPointwiseLeftKanExtensionAt d :=
    isPointwiseLeftKanExtensionLeftKanExtensionUnit f X d
  have hY : EY.IsPointwiseLeftKanExtensionAt d :=
    isPointwiseLeftKanExtensionLeftKanExtensionUnit f Y d
  exact MorphismProperty.IsStableUnderColimitsOfShape.condition (W := P)
    (CostructuredArrow.proj f d ⋙ X) (CostructuredArrow.proj f d ⋙ Y)
    (EX.coconeAt d) (EY.coconeAt d) hX hY
    (Functor.whiskerLeft (CostructuredArrow.proj f d) τ) (fun j ↦ hτ j.left)
    ((f.lan.map τ).app d) (fun j ↦ by
      dsimp [EX, EY, LeftExtension.coconeAt]
      rw [Category.assoc, (f.lan.map τ).naturality]
      have hu := congr_app (f.lanUnit.naturality τ) j.left
      simp only [Functor.comp_map, NatTrans.comp_app, Functor.id_map,
        Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app] at hu
      rw [← Category.assoc, ← Category.assoc, hu])

/-- A component of a map between right Kan extensions inherits a morphism property when the
property is stable under the limits computing that component. -/
lemma ran_map_mem [∀ X : C ⥤ M, f.HasRightKanExtension X]
    (P : MorphismProperty M)
    (hP : ∀ d, P.IsStableUnderLimitsOfShape (StructuredArrow d f))
    {X Y : C ⥤ M} [f.HasPointwiseRightKanExtension X] [f.HasPointwiseRightKanExtension Y]
    (τ : X ⟶ Y) (hτ : ∀ j, P (τ.app j)) (d : D) :
    P ((f.ran.map τ).app d) := by
  let EX := RightExtension.mk (f.ran.obj X) (f.ranCounit.app X)
  let EY := RightExtension.mk (f.ran.obj Y) (f.ranCounit.app Y)
  have hX : EX.IsPointwiseRightKanExtensionAt d :=
    isPointwiseRightKanExtensionRanCounit f X d
  have hY : EY.IsPointwiseRightKanExtensionAt d :=
    isPointwiseRightKanExtensionRanCounit f Y d
  exact MorphismProperty.IsStableUnderLimitsOfShape.condition (W := P)
    (StructuredArrow.proj d f ⋙ X) (StructuredArrow.proj d f ⋙ Y)
    (EX.coneAt d) (EY.coneAt d) hX hY
    (Functor.whiskerLeft (StructuredArrow.proj d f) τ) (fun j ↦ hτ j.right)
    ((f.ran.map τ).app d) (fun j ↦ by
      dsimp [EX, EY, RightExtension.coneAt]
      rw [← reassoc_of% (f.ran.map τ).naturality j.hom]
      have hu := congr_app (f.ranCounit.naturality τ) j.right
      simp only [NatTrans.comp_app, Functor.id_map, Functor.comp_map,
        Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app] at hu
      simp only [Category.assoc, hu])

variable [∀ X : C ⥤ M, f.HasLeftKanExtension X]

/-- The colimit map induced by replacing the source of a left Kan candidate is the inverse
pointwise-colimit comparison followed by the ordinary Kan comparison. -/
lemma colimit_desc_precompose_coconeAt
    {F F' : C ⥤ M} {G : D ⥤ M} (τ : F' ⟶ F)
    (η : F ⟶ (Functor.whiskeringLeft C D M).obj f |>.obj G)
    (d' : D) [HasColimit (CostructuredArrow.proj f d' ⋙ F')]
    (h : IsColimit ((LeftExtension.mk (f.lan.obj F') (f.lanUnit.app F')).coconeAt d')) :
    colimit.desc _ ((Cocone.precompose
      (Functor.whiskerLeft (CostructuredArrow.proj f d') τ)).obj
        ((LeftExtension.mk G η).coconeAt d')) =
      (IsColimit.coconePointUniqueUpToIso h
        (colimit.isColimit (CostructuredArrow.proj f d' ⋙ F'))).inv ≫
        (f.lan.map τ ≫ ((f.lanAdjunction M).homEquiv F G).symm η).app d' := by
  let q := f.lan.map τ ≫ ((f.lanAdjunction M).homEquiv F G).symm η
  have hq : q = ((f.lanAdjunction M).homEquiv F' G).symm (τ ≫ η) := by
    exact ((f.lanAdjunction M).homEquiv_naturality_left_symm τ η).symm
  apply colimit.hom_ext
  intro j
  rw [colimit.ι_desc]
  dsimp [LeftExtension.coconeAt]
  rw [colimit.comp_coconePointUniqueUpToIso_inv_assoc]
  dsimp only [LeftExtension.mk]
  simp only [Category.assoc]
  rw [(f.lan.map τ).naturality_assoc]
  have hu := congr_app ((f.lanAdjunction M).homEquiv_unit F' G q) j.left
  rw [hq] at hu
  simp only [Equiv.apply_symm_apply] at hu
  rw [(((f.lanAdjunction M).homEquiv F G).symm η).naturality j.hom]
  simpa only [Category.assoc, Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app,
    NatTrans.comp_app, f.lanAdjunction_unit, ← hq, q] using hu =≫ G.map j.hom

omit [∀ X : C ⥤ M, f.HasLeftKanExtension X] in
/-- The limit map induced by replacing the target of a right Kan candidate is the ordinary Kan
comparison followed by the pointwise-limit comparison. -/
lemma limit_lift_comp_limMap_coneAt
    {G : D ⥤ M} {F F' : C ⥤ M} [∀ X : C ⥤ M, f.HasRightKanExtension X]
    (η : ((Functor.whiskeringLeft C D M).obj f).obj G ⟶ F)
    (τ : F ⟶ F') (d' : D) [HasLimit (StructuredArrow.proj d' f ⋙ F)]
    [HasLimit (StructuredArrow.proj d' f ⋙ F')]
    (h : IsLimit ((RightExtension.mk (f.ran.obj F') (f.ranCounit.app F')).coneAt d')) :
    limit.lift _ ((RightExtension.mk G η).coneAt d') ≫
        limMap (Functor.whiskerLeft (StructuredArrow.proj d' f) τ) =
      (((f.ranAdjunction M).homEquiv G F η) ≫ f.ran.map τ).app d' ≫
        (IsLimit.conePointUniqueUpToIso h
          (limit.isLimit (StructuredArrow.proj d' f ⋙ F'))).hom := by
  let q := (f.ranAdjunction M).homEquiv G F η ≫ f.ran.map τ
  apply limit.hom_ext
  intro j
  rw [Category.assoc, limMap_π, ← Category.assoc, limit.lift_π]
  refine Eq.trans ?_ (by
    simpa only [← Category.assoc, limit.cone_π, q] using congrArg (fun k ↦ q.app d' ≫ k)
      (IsLimit.conePointUniqueUpToIso_hom_comp h
        (limit.isLimit (StructuredArrow.proj d' f ⋙ F')) j).symm)
  dsimp only [RightExtension.coneAt]
  dsimp only [RightExtension.mk, CostructuredArrow.mk]
  rw [← q.naturality_assoc]
  simp only [q]
  have hc := congr_app (f.ranCounit.naturality τ) j.right
  simp only [Functor.comp_map, NatTrans.comp_app,
    Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app] at hc
  dsimp only [CostructuredArrow.left, CostructuredArrow.hom] at hc ⊢
  simp only [Functor.id_map] at hc
  simp only [Category.assoc, NatTrans.comp_app, hc]
  have hu := congr_app ((f.ranAdjunction M).homEquiv_counit G F
    ((f.ranAdjunction M).homEquiv G F η)) j.right
  simp only [Equiv.symm_apply_apply] at hu
  simpa only [Category.assoc, NatTrans.comp_app, RightExtension.coneAt_π_app,
    Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app,
    f.ranAdjunction_counit, StructuredArrow.proj_obj] using
    congrArg (fun k ↦ G.map j.hom ≫ k ≫ τ.app j.right) hu


omit [∀ X : C ⥤ M, f.HasLeftKanExtension X] in
/-- The colimit comparison for a replaced left Kan candidate commutes with final reindexing of
its comma category. -/
lemma colimit_desc_precompose_whisker_coconeAt
    {F F' : C ⥤ M} {G : D ⥤ M} (τ : F' ⟶ F)
    (η : F ⟶ (Functor.whiskeringLeft C D M).obj f |>.obj G)
    (d' : D) {K : Type*} [Category* K]
    (e : K ⥤ CostructuredArrow f d') [e.Final]
    [HasColimit (CostructuredArrow.proj f d' ⋙ F')] :
    colimit.desc (e ⋙ CostructuredArrow.proj f d' ⋙ F')
        ((Cocone.precompose (Functor.whiskerLeft e
          (Functor.whiskerLeft (CostructuredArrow.proj f d') τ))).obj
        (((LeftExtension.mk G η).coconeAt d').whisker e)) =
      (Functor.Final.colimitIso e (CostructuredArrow.proj f d' ⋙ F')).hom ≫
        colimit.desc (CostructuredArrow.proj f d' ⋙ F') ((Cocone.precompose
          (Functor.whiskerLeft (CostructuredArrow.proj f d') τ)).obj
          ((LeftExtension.mk G η).coconeAt d')) := by
  apply colimit.hom_ext
  intro j
  rw [colimit.ι_desc, Functor.Final.ι_colimitIso_hom_assoc, colimit.ι_desc]
  -- Both sides are now the same leg of the induced cocone.
  rfl

omit [∀ X : C ⥤ M, f.HasLeftKanExtension X] in
/-- The limit comparison for a replaced right Kan candidate commutes with initial reindexing
of its comma category. -/
lemma limit_lift_comp_limMap_whisker_coneAt
    {G : D ⥤ M} {F F' : C ⥤ M}
    (η : ((Functor.whiskeringLeft C D M).obj f).obj G ⟶ F)
    (τ : F ⟶ F') (d' : D) {K : Type*} [Category* K]
    (e : K ⥤ StructuredArrow d' f) [e.Initial]
    [HasLimit (StructuredArrow.proj d' f ⋙ F)]
    [HasLimit (StructuredArrow.proj d' f ⋙ F')] :
    limit.lift (e ⋙ StructuredArrow.proj d' f ⋙ F)
        (((RightExtension.mk G η).coneAt d').whisker e) ≫
        limMap (Functor.whiskerLeft e
          (Functor.whiskerLeft (StructuredArrow.proj d' f) τ)) =
      (limit.lift (StructuredArrow.proj d' f ⋙ F)
        ((RightExtension.mk G η).coneAt d') ≫
        limMap (Functor.whiskerLeft (StructuredArrow.proj d' f) τ)) ≫
        (Functor.Initial.limitIso e (StructuredArrow.proj d' f ⋙ F')).inv := by
  apply limit.hom_ext
  intro j
  simp [Functor.Initial.limitIso, Category.assoc]


/-- Final reindexing preserves membership of the comparison map in a morphism property that
respects isomorphisms. -/
lemma colimit_desc_precompose_whisker_coconeAt_mem_iff
    (P : MorphismProperty M) [P.RespectsIso]
    {F F' : C ⥤ M} {G : D ⥤ M} (τ : F' ⟶ F)
    (η : F ⟶ (Functor.whiskeringLeft C D M).obj f |>.obj G)
    (d' : D) {K : Type*} [Category* K]
    (e : K ⥤ CostructuredArrow f d') [e.Final]
    [HasColimit (CostructuredArrow.proj f d' ⋙ F')]
    (h : IsColimit ((LeftExtension.mk (f.lan.obj F') (f.lanUnit.app F')).coconeAt d')) :
    P (colimit.desc (e ⋙ CostructuredArrow.proj f d' ⋙ F')
        ((Cocone.precompose (Functor.whiskerLeft e
          (Functor.whiskerLeft (CostructuredArrow.proj f d') τ))).obj
        (((LeftExtension.mk G η).coconeAt d').whisker e))) ↔
      P ((f.lan.map τ ≫ ((f.lanAdjunction M).homEquiv F G).symm η).app d') := by
  rw [colimit_desc_precompose_whisker_coconeAt f τ η d' e,
    colimit_desc_precompose_coconeAt f τ η d' h,
    P.cancel_left_of_respectsIso, P.cancel_left_of_respectsIso]

omit [∀ X : C ⥤ M, f.HasLeftKanExtension X] in
/-- Initial reindexing preserves membership of the comparison map in a morphism property that
respects isomorphisms. -/
lemma limit_lift_comp_limMap_whisker_coneAt_mem_iff
    (P : MorphismProperty M) [P.RespectsIso]
    {G : D ⥤ M} {F F' : C ⥤ M} [∀ X : C ⥤ M, f.HasRightKanExtension X]
    (η : ((Functor.whiskeringLeft C D M).obj f).obj G ⟶ F)
    (τ : F ⟶ F') (d' : D) {K : Type*} [Category* K]
    (e : K ⥤ StructuredArrow d' f) [e.Initial]
    [HasLimit (StructuredArrow.proj d' f ⋙ F)]
    [HasLimit (StructuredArrow.proj d' f ⋙ F')]
    (h : IsLimit ((RightExtension.mk (f.ran.obj F') (f.ranCounit.app F')).coneAt d')) :
    P (limit.lift (e ⋙ StructuredArrow.proj d' f ⋙ F)
        (((RightExtension.mk G η).coneAt d').whisker e) ≫
        limMap (Functor.whiskerLeft e
          (Functor.whiskerLeft (StructuredArrow.proj d' f) τ))) ↔
      P (((f.ranAdjunction M).homEquiv G F η ≫ f.ran.map τ).app d') := by
  rw [limit_lift_comp_limMap_whisker_coneAt f η τ d' e,
    limit_lift_comp_limMap_coneAt f η τ d' h,
    P.cancel_right_of_respectsIso, P.cancel_right_of_respectsIso]

end CategoryTheory.Functor
