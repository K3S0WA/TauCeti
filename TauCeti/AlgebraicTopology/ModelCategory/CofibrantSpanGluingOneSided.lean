/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.CofibrantPushout
public import TauCeti.AlgebraicTopology.ModelCategory.CofibrantSpanGluing

/-!
# One-sided gluing for cofibrant spans

A levelwise weak equivalence of cofibrant spans whose first legs are cofibrations induces a weak
equivalence of their actual pushouts. Standard projective resolutions reduce the statement to the
two-sided gluing theorem. The resolution comparisons are weak equivalences by the one-sided actual
pushout theorem, and the resolution lift is supplied by `CofibrantObject.HoCat.resolutionMap`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization

universe v u

namespace HomotopicalAlgebra.Projective

open CommutativeSquare

variable {C : Type u} [Category.{v} C]

private lemma isHomotopyCocartesian_pushoutSquare_of_fst [ModelCategory C]
    (S : WalkingSpan ⥤ C) (h₀ : IsCofibrant (S.obj WalkingSpan.zero))
    (hᵣ : IsCofibrant (S.obj WalkingSpan.right))
    (hfst : Cofibration (S.map WalkingSpan.Hom.fst)) :
    IsHomotopyCocartesian (weakEquivalences C) (weakEquivalences C).Q
      ((weakEquivalences C).functorCategory WalkingSpan).Q (pushoutSquare S) := by
  let _ : IsCofibrant (S.obj WalkingSpan.zero) := h₀
  let _ : IsCofibrant (S.obj WalkingSpan.right) := hᵣ
  let _ : Cofibration (S.map WalkingSpan.Hom.fst) := hfst
  exact isHomotopyCocartesian_of_isPushout_of_isCofibrant
    (sq :=
      { X₁ := S.obj WalkingSpan.zero
        X₂ := S.obj WalkingSpan.right
        X₃ := S.obj WalkingSpan.left
        X₄ := colimit S
        f₁₂ := S.map WalkingSpan.Hom.snd
        f₁₃ := S.map WalkingSpan.Hom.fst
        f₂₄ := colimit.ι S WalkingSpan.right
        f₃₄ := colimit.ι S WalkingSpan.left
        fac := (IsPushout.of_isColimit_cocone (colimit.isColimit S)).w.symm })
    (weakEquivalences C).Q ((weakEquivalences C).functorCategory WalkingSpan).Q
    (IsPushout.of_isColimit_cocone (colimit.isColimit S)).flip

/-- The standard resolution map to the nonterminal span of the actual pushout square. -/
noncomputable abbrev spanResolutionToPushout (S : WalkingSpan ⥤ C) [ModelCategory C] :
    CofibrantObject.HoCat.resolutionObj S ⟶ span (pushoutSquare S) := by
  -- The explicit span is definitionally the nonterminal span of `pushoutSquare S`.
  with_unfolding_all exact
    CofibrantObject.HoCat.pResolutionObj S ≫ (diagramIsoSpan S).hom

@[simp]
lemma spanResolutionToPushout_app [ModelCategory C] (S : WalkingSpan ⥤ C)
    (j : WalkingSpan) : (spanResolutionToPushout S).app j =
      (CofibrantObject.HoCat.pResolutionObj S).app j ≫ (diagramIsoSpan S).hom.app j := by
  with_unfolding_all rfl

/-- The actual pushout comparison induced by the standard projective resolution of a span. -/
noncomputable abbrev spanResolutionPushoutMap [ModelCategory C] (S : WalkingSpan ⥤ C) :
    colimit (CofibrantObject.HoCat.resolutionObj S) ⟶ colimit S :=
  (pushoutSquareMap (spanResolutionToPushout S)).right.right

/-- The standard resolution is a levelwise weak equivalence onto the pushout span. -/
lemma weakEquivalence_spanResolutionToPushout [ModelCategory C] (S : WalkingSpan ⥤ C) :
    WeakEquivalence (spanResolutionToPushout S) := by
  rw [weakEquivalence_span_iff]
  intro j
  have hp : WeakEquivalence ((CofibrantObject.HoCat.pResolutionObj S).app j) :=
    (weakEquivalence_span_iff _).1 inferInstance j
  have hi : WeakEquivalence ((diagramIsoSpan S).hom.app j) :=
    (weakEquivalence_iff _).2 ((weakEquivalences C).of_isIso _)
  -- Expose the two components of the standard resolution map.
  change WeakEquivalence ((CofibrantObject.HoCat.pResolutionObj S).app j ≫
    (diagramIsoSpan S).hom.app j)
  rw [weakEquivalence_iff] at hp hi ⊢
  exact (weakEquivalences C).comp_mem _ _ hp hi

@[simp]
lemma diagramIsoSpan_hom_cocone [ModelCategory C] (S : WalkingSpan ⥤ C)
    (j : WalkingSpan) : (diagramIsoSpan S).hom.app j ≫
      (cocone (pushoutSquare S)).ι.app j = colimit.ι S j := by
  rcases j with (_ | _ | _)
  · with_unfolding_all
      simp only [cocone_pt, Functor.const_obj_obj, span_zero, diagramIsoSpan_hom_app,
        eqToIso_refl, Iso.refl_hom]
      exact (Category.id_comp (S.map WalkingSpan.Hom.fst ≫
        colimit.ι S WalkingSpan.left)).trans (colimit.w S WalkingSpan.Hom.fst)
  · with_unfolding_all
      simp only [cocone_pt, Functor.const_obj_obj, span_left, diagramIsoSpan_hom_app,
        eqToIso_refl, Iso.refl_hom]
      exact Category.id_comp _
  · with_unfolding_all
      simp only [cocone_pt, Functor.const_obj_obj, span_right, diagramIsoSpan_hom_app,
        eqToIso_refl, Iso.refl_hom]
      exact Category.id_comp _

@[reassoc, simp]
lemma colimitι_spanResolutionPushoutMap [ModelCategory C] (S : WalkingSpan ⥤ C)
    (j : WalkingSpan) : colimit.ι (CofibrantObject.HoCat.resolutionObj S) j ≫
      spanResolutionPushoutMap S =
    (CofibrantObject.HoCat.pResolutionObj S).app j ≫ colimit.ι S j := by
  -- Expose the colimit descriptor in the terminal component of `pushoutSquareMap`.
  with_unfolding_all
    change colimit.ι _ j ≫ colimit.desc _ _ = _
    rw [colimit.ι_desc]
    -- Precomposition acts by composition on each cocone leg.
    change (spanResolutionToPushout S).app j ≫
      (cocone (pushoutSquare S)).ι.app j = _
    rw [spanResolutionToPushout_app]
    exact (Category.assoc _ _ _).trans (congrArg
      (fun k ↦ (CofibrantObject.HoCat.pResolutionObj S).app j ≫ k)
      (diagramIsoSpan_hom_cocone S j))

/-- The standard projective resolution of a cofibrant span with cofibration first leg induces a
weak equivalence of actual pushouts. -/
theorem weakEquivalence_spanResolutionPushoutMap [ModelCategory C]
    (S : WalkingSpan ⥤ C) (h₀ : IsCofibrant (S.obj WalkingSpan.zero))
    (hᵣ : IsCofibrant (S.obj WalkingSpan.right))
    (hfst : Cofibration (S.map WalkingSpan.Hom.fst)) :
    WeakEquivalence (spanResolutionPushoutMap S) :=
  (isHomotopyCocartesian_iff_pushoutSquareMap (weakEquivalences C).Q
    ((weakEquivalences C).functorCategory WalkingSpan).Q inferInstance
    (spanResolutionToPushout S) (weakEquivalence_spanResolutionToPushout S)).1
    (isHomotopyCocartesian_pushoutSquare_of_fst S h₀ hᵣ hfst)

/-- **One-sided gluing lemma for cofibrant spans**, ModelCategories §3.3.5.

If all three objects in each span are cofibrant, the first leg in each span is a cofibration, and
all three components of a map of spans are weak equivalences, then the actual induced pushout
morphism `colim.map` is a weak equivalence. No cofibration condition is imposed on the second
legs. -/
theorem weakEquivalence_colim_map_of_cofibrant_span_fst [ModelCategory C]
    {S T : WalkingSpan ⥤ C} (φ : S ⟶ T)
    (hS₀ : IsCofibrant (S.obj WalkingSpan.zero))
    (hSₗ : IsCofibrant (S.obj WalkingSpan.left))
    (hSᵣ : IsCofibrant (S.obj WalkingSpan.right))
    (hSfst : Cofibration (S.map WalkingSpan.Hom.fst))
    (hT₀ : IsCofibrant (T.obj WalkingSpan.zero))
    (hTₗ : IsCofibrant (T.obj WalkingSpan.left))
    (hTᵣ : IsCofibrant (T.obj WalkingSpan.right))
    (hTfst : Cofibration (T.map WalkingSpan.Hom.fst))
    (hφ₀ : WeakEquivalence (φ.app WalkingSpan.zero))
    (hφₗ : WeakEquivalence (φ.app WalkingSpan.left))
    (hφᵣ : WeakEquivalence (φ.app WalkingSpan.right)) :
    WeakEquivalence (colim.map φ) := by
  have hS : ∀ j, IsCofibrant (S.obj j) := by
    rintro (_ | _ | _)
    exacts [hS₀, hSₗ, hSᵣ]
  have hT : ∀ j, IsCofibrant (T.obj j) := by
    rintro (_ | _ | _)
    exacts [hT₀, hTₗ, hTᵣ]
  let q := CofibrantObject.HoCat.resolutionMap φ
  have hφ : WeakEquivalence φ := (weakEquivalence_span_iff φ).2 (by
    rintro (_ | _ | _)
    exacts [hφ₀, hφₗ, hφᵣ])
  have hq : WeakEquivalence q := (CofibrantObject.HoCat.weakEquivalence_resolutionMap_iff φ).2 hφ
  have hqcolim : WeakEquivalence (colim.map q) := weakEquivalence_colim_map q inferInstance
    inferInstance ((weakEquivalence_span_iff q).1 hq)
  have hrS : WeakEquivalence (spanResolutionPushoutMap S) :=
    weakEquivalence_spanResolutionPushoutMap S (hS _) (hS _) hSfst
  have hrT : WeakEquivalence (spanResolutionPushoutMap T) :=
    weakEquivalence_spanResolutionPushoutMap T (hT _) (hT _) hTfst
  have hcomm : colim.map q ≫ spanResolutionPushoutMap T =
      spanResolutionPushoutMap S ≫ colim.map φ := by
    apply colimit.hom_ext
    intro j
    rw [← colimMap_eq, ι_colimMap_assoc]
    simp only [colimitι_spanResolutionPushoutMap, colimitι_spanResolutionPushoutMap_assoc]
    rw [← colimMap_eq, ι_colimMap]
    rw [← NatTrans.comp_app_assoc, ← NatTrans.comp_app_assoc,
      CofibrantObject.HoCat.resolutionMap_fac]
  rw [weakEquivalence_iff]
  apply (weakEquivalences C).of_precomp (spanResolutionPushoutMap S) (colim.map φ)
    ((weakEquivalence_iff _).1 hrS)
  rw [← hcomm]
  exact (weakEquivalences C).comp_mem _ _ ((weakEquivalence_iff _).1 hqcolim)
    ((weakEquivalence_iff _).1 hrT)

end HomotopicalAlgebra.Projective
