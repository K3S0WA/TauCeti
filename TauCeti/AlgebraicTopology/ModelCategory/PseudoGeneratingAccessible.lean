/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.PseudoGenerating
public import TauCeti.CategoryTheory.MorphismProperty.ClovenLeftAccessible
public import TauCeti.CategoryTheory.MorphismProperty.ClovenRightAccessible
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.AccessibleLimits

/-!
# Accessible recognition of pseudo-generating weak equivalences

This file realizes Simpson's pseudo-generating weak equivalences as the strict image of an
accessible functor. A commutative square is compared with two cloven left maps and one cloven
right map in a categorical pullback. The forgetful functor to the upper arrow is accessible, and
its image is the version of the pseudo-generating class whose horizontal maps range over the
whole left lifting class. This gives the solution-set condition without a filtered presentation
of cell complexes.

## References

* C. Simpson, *Homotopy Theory of Higher Categories*, Section 9.9, condition (PG).
* R. Garner, M. Kędziorek and E. Riehl, *Lifting accessible model structures*, Lemma 2.11.
-/

public section

namespace CategoryTheory.MorphismProperty

open CategoryTheory Limits FunctorialFactorizationData HomotopicalAlgebra

universe w v u v₁ u₁ v₂ u₂

variable {C : Type u} [Category.{v} C]

attribute [local instance] Cardinal.fact_isRegular_aleph0

private lemma isCardinalAccessible_mapArrow_aux {D : Type u₂} [Category.{v₂} D]
    (G : C ⥤ D) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory C κ] [G.IsCardinalAccessible κ] :
    G.mapArrow.IsCardinalAccessible κ := by
  refine ⟨fun J _ _ ↦ ⟨fun {K} ↦ ?_⟩⟩
  have := G.preservesColimitsOfShape_of_isCardinalAccessible κ J
  have := (Arrow.leftFunc : Arrow C ⥤ C).preservesColimitsOfShape_of_isCardinalAccessible κ J
  have := (Arrow.rightFunc : Arrow C ⥤ C).preservesColimitsOfShape_of_isCardinalAccessible κ J
  exact { preserves {c} hc := ⟨by
    apply Comma.fstSndJointlyReflectColimit
    · exact isColimitOfPreserves G (isColimitOfPreserves Arrow.leftFunc hc)
    · exact isColimitOfPreserves G (isColimitOfPreserves Arrow.rightFunc hc)⟩ }

private lemma isAccessible_mapArrow_aux {D : Type u₂} [Category.{v₂} D]
    (G : C ⥤ D) [IsAccessibleCategory.{w} C] [G.IsAccessible.{w}] :
    G.mapArrow.IsAccessible.{w} := by
  obtain ⟨κG, _, hG⟩ := Functor.IsAccessible.exists_cardinal (F := G)
  obtain ⟨κC, _, _⟩ := IsAccessibleCategory.exists_cardinal.{w} C
  obtain ⟨κ, _, hGκ, hCκ⟩ := Cardinal.SharplyLT.exists_of_pair κG κC
  let _ : G.IsCardinalAccessible κG := hG
  let _ := hCκ.isCardinalAccessibleCategory C
  let _ := Functor.isCardinalAccessible_of_le G hGκ.le
  let _ := isCardinalAccessible_mapArrow_aux G κ
  exact G.mapArrow.isAccessible_of_isCardinalAccessible κ

/-- The top horizontal map of a commutative square. -/
private abbrev squareTop (C : Type u) [Category.{v} C] : Arrow (Arrow C) ⥤ Arrow C :=
  Arrow.leftFunc.mapArrow

/-- The bottom horizontal map of a commutative square. -/
private abbrev squareBottom (C : Type u) [Category.{v} C] : Arrow (Arrow C) ⥤ Arrow C :=
  Arrow.rightFunc.mapArrow

/-- The categorical pullback of a square and a cloven structure on its top horizontal map. -/
private abbrev topPair {LΛ RΛ : MorphismProperty C} (FΛ : FunctorialFactorizationData LΛ RΛ) :=
  CategoricalPullback (squareTop C) (ClovL.forget FΛ)

/-- The bottom horizontal map of an object of `topPair`. -/
private abbrev topToBottom {LΛ RΛ : MorphismProperty C}
    (FΛ : FunctorialFactorizationData LΛ RΛ) : topPair FΛ ⥤ Arrow C :=
  CategoricalPullback.π₁ _ _ ⋙ squareBottom C

/-- The second categorical pullback, adding a cloven structure on the bottom horizontal map. -/
private abbrev bottomPair {LΛ RΛ : MorphismProperty C}
    (FΛ : FunctorialFactorizationData LΛ RΛ) :=
  CategoricalPullback (topToBottom FΛ) (ClovL.forget FΛ)

/-- The lower vertical map of an object of `bottomPair`. -/
private abbrev bottomLower {LΛ RΛ : MorphismProperty C}
    (FΛ : FunctorialFactorizationData LΛ RΛ) : bottomPair FΛ ⥤ Arrow C :=
  CategoricalPullback.π₁ _ _ ⋙ CategoricalPullback.π₁ _ _ ⋙ Arrow.rightFunc

/-- The accessible upper-arrow functor after the third pullback on the lower vertical map. -/
private noncomputable abbrev pseudoGeneratingFunctor {LΛ RΛ LI RI : MorphismProperty C}
    (FΛ : FunctorialFactorizationData LΛ RΛ) (FI : FunctorialFactorizationData LI RI) :
    CategoricalPullback (bottomLower FΛ) (ClovR.forget FI) ⥤ Arrow C :=
  CategoricalPullback.π₁ _ _ ⋙ CategoricalPullback.π₁ _ _ ⋙
    CategoricalPullback.π₁ _ _ ⋙ Arrow.leftFunc

private lemma clovenForget_isAccessible {LΛ RΛ : MorphismProperty C}
    (FΛ : FunctorialFactorizationData LΛ RΛ)
    [IsLocallyPresentable.{w} C] [FΛ.Z.IsAccessible.{w}] :
    (ClovL.forget FΛ).IsAccessible.{w} := by
  let _ : PreservesColimitsOfSize.{w, w} (ClovL.forget FΛ) := inferInstance
  exact (ClovL.forget FΛ).isAccessible_of_isCardinalAccessible Cardinal.aleph0

private lemma squareTop_isAccessible [IsLocallyPresentable.{w} C] :
    (squareTop C).IsAccessible.{w} := by
  let _ : IsAccessibleCategory.{w} (Arrow C) := inferInstance
  let _ : (Arrow.leftFunc : Arrow C ⥤ C).IsAccessible.{w} := inferInstance
  exact isAccessible_mapArrow_aux (Arrow.leftFunc : Arrow C ⥤ C)

private lemma squareBottom_isAccessible [IsLocallyPresentable.{w} C] :
    (squareBottom C).IsAccessible.{w} := by
  let _ : IsAccessibleCategory.{w} (Arrow C) := inferInstance
  let _ : (Arrow.rightFunc : Arrow C ⥤ C).IsAccessible.{w} := inferInstance
  exact isAccessible_mapArrow_aux (Arrow.rightFunc : Arrow C ⥤ C)

private lemma topPair_isAccessibleCategory {LΛ RΛ : MorphismProperty C}
    (FΛ : FunctorialFactorizationData LΛ RΛ)
    [IsLocallyPresentable.{w} C] [FΛ.Z.IsAccessible.{w}] :
    IsAccessibleCategory.{w} (topPair FΛ) := by
  let _ : IsAccessibleCategory.{w} (Arrow C) := inferInstance
  let _ : IsAccessibleCategory.{w} (ClovL FΛ) := inferInstance
  let _ : (squareTop C).IsAccessible.{w} := squareTop_isAccessible
  let _ := clovenForget_isAccessible FΛ
  exact CategoricalPullbackAccessible.isAccessibleCategory_categoricalPullback _ _

private lemma topToBottom_isAccessible {LΛ RΛ : MorphismProperty C}
    (FΛ : FunctorialFactorizationData LΛ RΛ)
    [IsLocallyPresentable.{w} C] [FΛ.Z.IsAccessible.{w}] :
    (topToBottom FΛ).IsAccessible.{w} := by
  let _ := topPair_isAccessibleCategory FΛ
  let _ : (squareTop C).IsAccessible.{w} := squareTop_isAccessible
  let _ := clovenForget_isAccessible FΛ
  let _ := CategoricalPullbackAccessible.π₁_isAccessible (squareTop C) (ClovL.forget FΛ)
  let _ : (squareBottom C).IsAccessible.{w} := squareBottom_isAccessible
  -- Expose the composite functor for typeclass synthesis.
  change (CategoricalPullback.π₁ (squareTop C) (ClovL.forget FΛ) ⋙
    squareBottom C).IsAccessible.{w}
  infer_instance

private lemma bottomPair_isAccessibleCategory {LΛ RΛ : MorphismProperty C}
    (FΛ : FunctorialFactorizationData LΛ RΛ)
    [IsLocallyPresentable.{w} C] [FΛ.Z.IsAccessible.{w}] :
    IsAccessibleCategory.{w} (bottomPair FΛ) := by
  let _ := topPair_isAccessibleCategory FΛ
  let _ : IsAccessibleCategory.{w} (Arrow C) := inferInstance
  let _ : IsAccessibleCategory.{w} (ClovL FΛ) := inferInstance
  let _ := topToBottom_isAccessible FΛ
  let _ := clovenForget_isAccessible FΛ
  exact CategoricalPullbackAccessible.isAccessibleCategory_categoricalPullback _ _

private lemma bottomLower_isAccessible {LΛ RΛ : MorphismProperty C}
    (FΛ : FunctorialFactorizationData LΛ RΛ)
    [IsLocallyPresentable.{w} C] [FΛ.Z.IsAccessible.{w}] :
    (bottomLower FΛ).IsAccessible.{w} := by
  let _ := bottomPair_isAccessibleCategory FΛ
  let _ := topPair_isAccessibleCategory FΛ
  let _ := topToBottom_isAccessible FΛ
  let _ := clovenForget_isAccessible FΛ
  let _ := CategoricalPullbackAccessible.π₁_isAccessible (topToBottom FΛ) (ClovL.forget FΛ)
  let _ : (squareTop C).IsAccessible.{w} := squareTop_isAccessible
  let _ := CategoricalPullbackAccessible.π₁_isAccessible
    (squareTop C) (ClovL.forget FΛ)
  -- Expose the composite functor for typeclass synthesis.
  change (CategoricalPullback.π₁ (topToBottom FΛ) (ClovL.forget FΛ) ⋙
    CategoricalPullback.π₁ (squareTop C) (ClovL.forget FΛ) ⋙
    Arrow.rightFunc).IsAccessible.{w}
  infer_instance

private lemma pseudoGeneratingSource_isAccessibleCategory {LΛ RΛ LI RI : MorphismProperty C}
    (FΛ : FunctorialFactorizationData LΛ RΛ) (FI : FunctorialFactorizationData LI RI)
    [IsLocallyPresentable.{w} C] [FΛ.Z.IsAccessible.{w}] [FI.Z.IsAccessible.{w}] :
    IsAccessibleCategory.{w}
      (CategoricalPullback (bottomLower FΛ) (ClovR.forget FI)) := by
    let _ := bottomPair_isAccessibleCategory FΛ
    let _ : IsAccessibleCategory.{w} (Arrow C) := inferInstance
    let _ : IsAccessibleCategory.{w} (ClovR FI) := inferInstance
    let _ := bottomLower_isAccessible FΛ
    let _ : (ClovR.forget FI).IsAccessible.{w} := Functor.isAccessible_of_isRightAdjoint _
    exact CategoricalPullbackAccessible.isAccessibleCategory_categoricalPullback _ _

private lemma pseudoGeneratingFunctor_isAccessible {LΛ RΛ LI RI : MorphismProperty C}
    (FΛ : FunctorialFactorizationData LΛ RΛ) (FI : FunctorialFactorizationData LI RI)
    [IsLocallyPresentable.{w} C] [FΛ.Z.IsAccessible.{w}] [FI.Z.IsAccessible.{w}] :
    (pseudoGeneratingFunctor FΛ FI).IsAccessible.{w} := by
  let _ := pseudoGeneratingSource_isAccessibleCategory FΛ FI
  let _ := bottomLower_isAccessible FΛ
  let _ := bottomPair_isAccessibleCategory FΛ
  let _ : (ClovR.forget FI).IsAccessible.{w} := Functor.isAccessible_of_isRightAdjoint _
  let _ := CategoricalPullbackAccessible.π₁_isAccessible
    (bottomLower FΛ) (ClovR.forget FI)
  let _ := topPair_isAccessibleCategory FΛ
  let _ := topToBottom_isAccessible FΛ
  let _ := clovenForget_isAccessible FΛ
  let _ := CategoricalPullbackAccessible.π₁_isAccessible
    (topToBottom FΛ) (ClovL.forget FΛ)
  let _ : (squareTop C).IsAccessible.{w} := squareTop_isAccessible
  let _ := CategoricalPullbackAccessible.π₁_isAccessible
    (squareTop C) (ClovL.forget FΛ)
  -- Expose the composite functor for typeclass synthesis.
  change (CategoricalPullback.π₁ (bottomLower FΛ) (ClovR.forget FI) ⋙
    CategoricalPullback.π₁ (topToBottom FΛ) (ClovL.forget FΛ) ⋙
    CategoricalPullback.π₁ (squareTop C) (ClovL.forget FΛ) ⋙
    Arrow.leftFunc).IsAccessible.{w}
  infer_instance

private lemma clovenLeft_mem {LΛ RΛ : MorphismProperty C}
    (FΛ : FunctorialFactorizationData LΛ RΛ) [IsWeakFactorizationSystem LΛ RΛ]
    (A : ClovL FΛ) : LΛ A.obj.hom := by
  have h := ClovL.leftRetracts FΛ A
  rw [FΛ.leftRetracts_eq_of_wfs] at h
  exact h

private lemma rlp_arrow_iso (I : MorphismProperty C) {f g : Arrow C} (e : f ≅ g)
    (h : I.rlp g.hom) : I.rlp f.hom := by
  intro A B i hi
  exact (HasLiftingProperty.iff_of_arrow_iso_right i e).2 (h i hi)

private lemma transfiniteCompositions_arrow_iso {K : MorphismProperty C}
    {f g : Arrow C} (e : f ≅ g) (h : transfiniteCompositions.{w} (pushouts K) f.hom) :
    transfiniteCompositions.{w} (pushouts K) g.hom := by
  rw [transfiniteCompositions_iff] at h ⊢
  obtain ⟨J, _, _, _, _, ⟨h⟩⟩ := h
  exact ⟨J, _, _, _, _, ⟨h.ofArrowIso e⟩⟩

/-- The pseudo-generating square underlying an object of the third categorical pullback. -/
private noncomputable def pseudoGeneratingDataOfPullback {K I : MorphismProperty C}
    (FΛ : FunctorialFactorizationData K.rlp.llp K.rlp)
    (FI : FunctorialFactorizationData I.rlp.llp I.rlp)
    [IsWeakFactorizationSystem K.rlp.llp K.rlp] [IsWeakFactorizationSystem I.rlp.llp I.rlp]
    (e : CategoricalPullback (bottomLower FΛ) (ClovR.forget FI)) :
    PseudoGeneratingData.{w} I K.rlp.llp (pseudoGeneratingFunctor FΛ FI |>.obj e).hom where
  target := e.fst.fst.fst.right
  square := e.fst.fst.fst.hom
  target_mem := rlp_arrow_iso I e.iso (ClovR.right_obj e.snd)
  left_mem := by
    have h := (le_transfiniteCompositions (pushouts K.rlp.llp)) _
      (K.rlp.llp.le_pushouts _ (clovenLeft_mem FΛ e.fst.fst.snd))
    exact transfiniteCompositions_arrow_iso (K := K.rlp.llp) e.fst.fst.iso.symm h
  right_mem := by
    have h := (le_transfiniteCompositions (pushouts K.rlp.llp)) _
      (K.rlp.llp.le_pushouts _ (clovenLeft_mem FΛ e.fst.snd))
    exact transfiniteCompositions_arrow_iso (K := K.rlp.llp) e.fst.iso.symm h

/-- Every object of the accessible upper-arrow functor lies in the relaxed
pseudo-generating class. -/
private lemma pseudoGeneratingFunctor_obj_mem {K I : MorphismProperty C}
    (FΛ : FunctorialFactorizationData K.rlp.llp K.rlp)
    (FI : FunctorialFactorizationData I.rlp.llp I.rlp)
    [IsWeakFactorizationSystem K.rlp.llp K.rlp] [IsWeakFactorizationSystem I.rlp.llp I.rlp]
    (e : CategoricalPullback (bottomLower FΛ) (ClovR.forget FI)) :
    pseudoGeneratingWeakEquivalences.{w} I K.rlp.llp
      (pseudoGeneratingFunctor FΛ FI |>.obj e).hom :=
  (pseudoGeneratingDataOfPullback FΛ FI e).mem

/-- Every relaxed pseudo-generating square is the upper arrow of a pullback object. -/
private lemma exists_pseudoGeneratingFunctor_obj {K I : MorphismProperty C}
    (FΛ : FunctorialFactorizationData K.rlp.llp K.rlp)
    (FI : FunctorialFactorizationData I.rlp.llp I.rlp)
    [IsWeakFactorizationSystem K.rlp.llp K.rlp] [IsWeakFactorizationSystem I.rlp.llp I.rlp]
    (hsat : transfiniteCompositions.{w} (pushouts K.rlp.llp) ≤ K.rlp.llp)
    (f : Arrow C) (hf : pseudoGeneratingWeakEquivalences.{w} I K.rlp.llp f.hom) :
    ∃ e : CategoricalPullback (bottomLower FΛ) (ClovR.forget FI),
      (pseudoGeneratingFunctor FΛ FI).obj e = f := by
  obtain ⟨target, square, target_mem, left_mem, right_mem⟩ :=
    PseudoGeneratingData.exists_square hf
  let A := ClovL.ofLeftClass FΛ square.left (hsat _ left_mem)
  let B := ClovL.ofLeftClass FΛ square.right (hsat _ right_mem)
  let R := ClovR.ofRightClass FI target target_mem
  let e₀ : topPair FΛ := {
    fst := square
    snd := A
    iso := Iso.refl _ }
  let e₁ : bottomPair FΛ := {
    fst := e₀
    snd := B
    iso := Iso.refl _ }
  let e : CategoricalPullback (bottomLower FΛ) (ClovR.forget FI) := {
    fst := e₁
    snd := R
    iso := Iso.refl _ }
  refine ⟨e, ?_⟩
  -- The upper arrow is exactly `f`, by `Arrow.mk_eq`.
  change CategoryTheory.Arrow.mk f.hom = f
  exact CategoryTheory.Arrow.mk_eq f

/-- The relaxed pseudo-generating class has the solution-set condition at `I`. Its horizontal
maps range over the whole left class `K.rlp.llp`, and its accessible presentation uses three
categorical pullbacks rather than a filtered presentation of cell complexes. -/
theorem solutionSetConditionAt_pseudoGeneratingWeakEquivalences_llp_rlp
    [IsLocallyPresentable.{w} C] (I K : MorphismProperty C)
    [I.IsSmall.{w}] [K.IsSmall.{w}] :
    SolutionSetConditionAt.{w} (pseudoGeneratingWeakEquivalences.{w} I K.rlp.llp) I := by
  let hK := isAccessibleWFS_of_isSmall K
  let hI := isAccessibleWFS_of_isSmall I
  let FΛ := hK.functorialFactorizationData
  let FI := hI.functorialFactorizationData
  let _ : IsWeakFactorizationSystem K.rlp.llp K.rlp := hK.isWeakFactorizationSystem
  let _ : IsWeakFactorizationSystem I.rlp.llp I.rlp := hI.isWeakFactorizationSystem
  let _ : FΛ.Z.IsAccessible.{w} := hK.functorialFactorizationData_Z_isAccessible
  let _ : FI.Z.IsAccessible.{w} := hI.functorialFactorizationData_Z_isAccessible
  let _ := pseudoGeneratingSource_isAccessibleCategory FΛ FI
  let _ := pseudoGeneratingFunctor_isAccessible FΛ FI
  apply solutionSetConditionAt_of_isAccessible_image (pseudoGeneratingFunctor FΛ FI)
    (pseudoGeneratingWeakEquivalences.{w} I K.rlp.llp) I
  · intro e
    exact pseudoGeneratingDataOfPullback FΛ FI e |>.mem
  · intro f hf
    exact exists_pseudoGeneratingFunctor_obj FΛ FI
      (llp_rlp_transfiniteCompositions_pushouts_le K) f hf

/-- The whole left lifting closure of `K` is contained in Simpson's pseudo-generating class.
The proof uses only `K ≤ I.rlp.llp`, the two elementary inclusions and the stated saturation of
`I.rlp.llp ⊓ W`; no cofibrant-source hypothesis is needed. -/
theorem llp_rlp_le_pseudoGeneratingWeakEquivalences
    [IsLocallyPresentable.{w} C] (I K : MorphismProperty C)
    [I.IsSmall.{w}] [K.IsSmall.{w}] (hK : K ≤ I.rlp.llp)
    [(pseudoGeneratingWeakEquivalences.{w} I K).HasTwoOutOfThreeProperty]
    [(pseudoGeneratingWeakEquivalences.{w} I K).IsStableUnderRetracts]
    [(I.rlp.llp ⊓ pseudoGeneratingWeakEquivalences.{w} I K).IsStableUnderCobaseChange]
    [(I.rlp.llp ⊓
      pseudoGeneratingWeakEquivalences.{w} I K).IsStableUnderTransfiniteComposition.{w}] :
    K.rlp.llp ≤ pseudoGeneratingWeakEquivalences.{w} I K := by
  let _ : HasSmallObjectArgument.{w} K := hasSmallObjectArgument_of_isLocallyPresentable K
  let _ : IsStableUnderCoproducts.{w} (I.rlp.llp ⊓ pseudoGeneratingWeakEquivalences.{w} I K) :=
    isStableUnderCoproducts_of_isStableUnderTransfiniteComposition _
  exact (llp_rlp_le_of_le_of_isStable K (I.rlp.llp ⊓ pseudoGeneratingWeakEquivalences.{w} I K)
    (le_inf hK (cell_le_pseudoGeneratingWeakEquivalences I K))).trans inf_le_right

/-- Cellular horizontals may be replaced by the whole left lifting closure, provided that closure
is already contained in the pseudo-generating class. The reverse inclusion uses two out of three
and the equality `u ≫ f' = f ≫ v` of the pseudo-generating square. -/
theorem pseudoGeneratingWeakEquivalences_eq_llp_rlp (I K : MorphismProperty C)
    [(pseudoGeneratingWeakEquivalences.{w} I K).HasTwoOutOfThreeProperty]
    (hK : K.rlp.llp ≤ pseudoGeneratingWeakEquivalences.{w} I K) :
    pseudoGeneratingWeakEquivalences.{w} I K =
      pseudoGeneratingWeakEquivalences.{w} I K.rlp.llp := by
  ext X Y f
  constructor
  · intro hf
    obtain ⟨target, square, target_mem, left_mem, right_mem⟩ :=
      PseudoGeneratingData.exists_square hf
    exact ({
      target := target
      square := square
      target_mem := target_mem
      left_mem := (le_transfiniteCompositions (pushouts K.rlp.llp)) _
        (K.rlp.llp.le_pushouts _ (transfiniteCompositions_pushouts_le_llp_rlp K _ left_mem))
      right_mem := (le_transfiniteCompositions (pushouts K.rlp.llp)) _
        (K.rlp.llp.le_pushouts _ (transfiniteCompositions_pushouts_le_llp_rlp K _ right_mem)) :
        PseudoGeneratingData.{w} I K.rlp.llp f }).mem
  · intro hf
    obtain ⟨target, square, target_mem, left_mem, right_mem⟩ :=
      PseudoGeneratingData.exists_square hf
    have hl : pseudoGeneratingWeakEquivalences.{w} I K square.left :=
      hK _ (llp_rlp_transfiniteCompositions_pushouts_le K _ left_mem)
    have hr : pseudoGeneratingWeakEquivalences.{w} I K square.right :=
      hK _ (llp_rlp_transfiniteCompositions_pushouts_le K _ right_mem)
    have ht : pseudoGeneratingWeakEquivalences.{w} I K target.hom :=
      rlp_le_pseudoGeneratingWeakEquivalences I K _ target_mem
    have hcomp : pseudoGeneratingWeakEquivalences.{w} I K
        ((CategoryTheory.Arrow.mk f).hom ≫ square.right) := by
      rw [← square.w]
      exact (pseudoGeneratingWeakEquivalences.{w} I K).comp_mem _ _ hl ht
    exact (pseudoGeneratingWeakEquivalences.{w} I K).of_postcomp _ _ hr hcomp

/-- Simpson's pseudo-generating form of Smith's theorem. Let `C` be locally presentable and let
`I` and `K ≤ I.rlp.llp` be small classes. A map is pseudo-generating when it has a square to a map
of `I.rlp` whose horizontal maps are transfinite composites of pushouts of maps of `K`. If this
class has two out of three and is stable under retracts, and its intersection with `I.rlp.llp` is
stable under pushouts and transfinite composition, then it is the weak-equivalence class of a
combinatorial model structure with cofibrations `I.rlp.llp` and trivial fibrations `I.rlp`.
The proof uses accessibility of cloven map categories, not cofibrancy of the sources of `I` or `K`.
-/
theorem exists_modelCategory_of_pseudoGenerating
    [IsLocallyPresentable.{w} C] (I K : MorphismProperty C)
    [I.IsSmall.{w}] [K.IsSmall.{w}] (hK : K ≤ I.rlp.llp)
    [(pseudoGeneratingWeakEquivalences.{w} I K).HasTwoOutOfThreeProperty]
    [(pseudoGeneratingWeakEquivalences.{w} I K).IsStableUnderRetracts]
    [(I.rlp.llp ⊓ pseudoGeneratingWeakEquivalences.{w} I K).IsStableUnderCobaseChange]
    [(I.rlp.llp ⊓
      pseudoGeneratingWeakEquivalences.{w} I K).IsStableUnderTransfiniteComposition.{w}] :
    ∃ M : ModelCategory C,
      @weakEquivalences _ _ M.categoryWithWeakEquivalences =
          pseudoGeneratingWeakEquivalences.{w} I K ∧
        @cofibrations _ _ M.categoryWithCofibrations = I.rlp.llp ∧
        @trivialFibrations _ _ M.categoryWithFibrations M.categoryWithWeakEquivalences = I.rlp ∧
        ∃ (J : MorphismProperty C) (hJ : J.IsSmall.{w}),
          @IsCombinatorialModel.{w} C _ M I J inferInstance hJ := by
  have hKW := llp_rlp_le_pseudoGeneratingWeakEquivalences I K hK
  have hEq := pseudoGeneratingWeakEquivalences_eq_llp_rlp I K hKW
  have hW : SolutionSetConditionAt.{w} (pseudoGeneratingWeakEquivalences.{w} I K) I := by
    rw [hEq]
    exact solutionSetConditionAt_pseudoGeneratingWeakEquivalences_llp_rlp I K
  have hI : I.rlp ≤ pseudoGeneratingWeakEquivalences.{w} I K :=
    rlp_le_pseudoGeneratingWeakEquivalences I K
  obtain ⟨J, hJsmall, hJ, hd⟩ := exists_isSmall_isDenseBetween
    (pseudoGeneratingWeakEquivalences.{w} I K) I hI hW
  let _ : J.IsSmall.{w} := hJsmall
  let M := smithModelCategory (pseudoGeneratingWeakEquivalences.{w} I K) I J hI hJ hd
  refine ⟨M, weakEquivalences_smithModelCategory _ _ _ hI hJ hd,
    cofibrations_smithModelCategory _ _ _ hI hJ hd,
    trivialFibrations_smithModelCategory _ _ _ hI hJ hd, J, hJsmall, ?_⟩
  let _ : ModelCategory C := M
  exact {
    isLocallyPresentable := inferInstance
    isCofibrantlyGenerated := {
      hasSmallObjectArgument_I := hasSmallObjectArgument_of_isLocallyPresentable I
      hasSmallObjectArgument_J := hasSmallObjectArgument_of_isLocallyPresentable J
      cofibrations_eq := cofibrations_smithModelCategory _ _ _ hI hJ hd
      trivialCofibrations_eq := (trivialCofibrations_smithModelCategory _ _ _ hI hJ hd).trans
        (llp_rlp_eq_inf_of_isDenseBetween _ _ _ hJ hd).symm } }

end CategoryTheory.MorphismProperty
