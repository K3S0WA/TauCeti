/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Retract
public import TauCeti.CategoryTheory.Limits.Shapes.Preorder.TransfiniteCompositionOfShape
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Retract
public import TauCeti.CategoryTheory.MorphismProperty.CoproductSaturation

/-!
# Morphisms along which cobase change preserves a class

The one-square stabilizer of `W` consists of the maps `f` such that the right vertical map
of every pushout square with top map `f` and left vertical map in `W` is again in `W`.
The strong stabilizer asks for this property after every cobase change of `f`. Equivalently,
it is the condition on a vertical composite of two pushout squares used in Smith's left
proper recognition theorem.

We prove the saturation properties of the strong stabilizer. The transfinite argument pushes
the whole cell diagram along a weak equivalence and uses filtered-colimit closure at limit
stages. The retract argument uses retracts of pushout spans.
-/

public section

namespace CategoryTheory.MorphismProperty

open CategoryTheory Limits

universe w v u

variable {C : Type u} [Category.{v} C]

/-- The maps along which cobase change of every map in `W` remains in `W`. -/
def cobaseChangeStabilizer (W : MorphismProperty C) : MorphismProperty C :=
  fun _ _ f ↦ W.IsStableUnderCobaseChangeAlong f

/-- Apply a member of the one-square stabilizer to a pushout square. -/
lemma cobaseChangeStabilizer.of_isPushout {W : MorphismProperty C} {X Y : C} {f : X ⟶ Y}
    (hf : cobaseChangeStabilizer W f) {Z T : C} {q : Z ⟶ T} {r : Y ⟶ T} {g : X ⟶ Z}
    (sq : IsPushout f g r q) : W g → W r := by
  let _ : W.IsStableUnderCobaseChangeAlong f := hf
  exact IsStableUnderCobaseChangeAlong.of_isPushout sq

/-- The strong stabilizer of `W`: every bottom map of a pushout of `f` belongs to the
one-square stabilizer of `W`. -/
def verticalPushoutStabilizer (W : MorphismProperty C) : MorphismProperty C :=
  fun _ _ f ↦ ∀ ⦃X' Y' : C⦄ (a : _ ⟶ X') (f' : _ ⟶ Y') (b : X' ⟶ Y'),
    IsPushout f a f' b → cobaseChangeStabilizer W b

lemma mem_verticalPushoutStabilizer_iff {W : MorphismProperty C} {X Y : C} {f : X ⟶ Y} :
    verticalPushoutStabilizer W f ↔
      ∀ ⦃X' Y' : C⦄ (a : X ⟶ X') (f' : Y ⟶ Y') (b : X' ⟶ Y'),
        IsPushout f a f' b →
        ∀ ⦃X'' Y'' : C⦄ (g : X' ⟶ X'') (g' : Y' ⟶ Y'') (b' : X'' ⟶ Y''),
          IsPushout b g g' b' → W g → W g' := by
  constructor
  · intro h X' Y' a f' b sq X'' Y'' g g' b' sq' hg
    exact (h a f' b sq).of_isPushout sq' hg
  · intro h X' Y' a f' b sq
    exact ⟨fun sq' hg ↦ h a f' b sq _ _ _ sq' hg⟩

/-- The strong stabilizer is contained in the one-square stabilizer. -/
lemma verticalPushoutStabilizer_le_cobaseChangeStabilizer (W : MorphismProperty C) :
    verticalPushoutStabilizer W ≤ cobaseChangeStabilizer W := by
  intro X Y f hf
  exact hf (𝟙 X) (𝟙 Y) f (IsPushout.id_vert f)

/-- Isomorphisms belong to the one-square stabilizer when `W` contains them and has two
out of three. -/
lemma isomorphisms_le_cobaseChangeStabilizer {W : MorphismProperty C}
    [W.HasTwoOutOfThreeProperty] (hW : isomorphisms C ≤ W) :
    isomorphisms C ≤ cobaseChangeStabilizer W := by
  intro X Y f hf
  let _ : IsIso f := hf
  constructor
  intro Z T q r g sq hg
  have hq : IsIso q := sq.isIso_inr_of_isIso
  have hcomp : W (f ≫ r) := by
    rw [sq.w]
    exact W.comp_mem _ _ hg (hW _ hq)
  exact W.of_precomp _ _ (hW _ hf) hcomp

/-- The one-square stabilizer respects arrow isomorphisms. -/
lemma cobaseChangeStabilizer_respectsIso {W : MorphismProperty C}
    [W.HasTwoOutOfThreeProperty] (hW : isomorphisms C ≤ W) :
    (cobaseChangeStabilizer W).RespectsIso := by
  apply RespectsIso.of_respects_arrow_iso
  intro f g e hf
  constructor
  intro Z T q r a sq ha
  have hsq : IsPushout f.hom (e.hom.left ≫ a) (e.hom.right ≫ r) q := by
    apply sq.of_iso (asIso e.hom.left).symm (asIso e.hom.right).symm
      (Iso.refl _) (Iso.refl _)
    · rw [← cancel_mono e.hom.right]
      simp only [Iso.symm_hom, asIso_inv, Category.assoc, IsIso.inv_hom_id,
        Category.comp_id]
      exact (Arrow.inv_left_hom_right e.hom).symm
    · simp
    · simp
    · simp
  have hleft : W (e.hom.left ≫ a) :=
    W.comp_mem _ _ (hW _ (isomorphisms.infer_property _)) ha
  have hr := hf.of_isPushout hsq hleft
  exact W.of_precomp _ _ (hW _ (isomorphisms.infer_property _)) hr

namespace TransfiniteCompositionOfShape

open CategoryTheory.TransfiniteCompositionOfShape

variable {W : MorphismProperty C} [W.HasTwoOutOfThreeProperty]
  [W.IsStableUnderFilteredColimits.{w, w}]
  {J : Type w} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
  {X Y : C} {f : X ⟶ Y}

/-- Cobase change along a map in the one-square stabilizer preserves `W` throughout a
transfinite composition. -/
lemma mem_cobaseChangeStabilizer [HasPushouts C] (hW : isomorphisms C ≤ W)
    (h : (cobaseChangeStabilizer W).TransfiniteCompositionOfShape J f) :
    cobaseChangeStabilizer W f := by
  let _ : W.RespectsIso := respectsIso_of_isStableUnderComposition hW
  constructor
  intro Z T q r g sq hg
  let H := h.toTransfiniteCompositionOfShape.pushout g
  let τ : h.F ⟶ H.F :=
    { app j := pushout.inl (h.toStage j) g
      naturality _ _ φ := (h.inl_pushoutStageMap g φ).symm }
  have hτ (j : J) : W (τ.app j) := by
    induction j using SuccOrder.limitRecOn with
    | isMin j hj =>
      obtain rfl := hj.eq_bot
      have hi : IsIso (h.toStage (⊥ : J)) := by
        rw [h.toStage_bot]
        infer_instance
      exact (isomorphisms_le_cobaseChangeStabilizer hW _ hi).of_isPushout
        (IsPushout.of_hasPushout (h.toStage (⊥ : J)) g) hg
    | succ j hj ih =>
      exact (h.map_mem j hj).of_isPushout
        (h.isPushout_pushoutStageMap g (homOfLE (Order.le_succ j))) ih
    | isSuccLimit j hj ih =>
      let _ : Nonempty (Set.Iio j) := ⟨⟨⊥, hj.bot_lt⟩⟩
      let ι := (Set.principalSegIio j).monotone.functor
      exact IsStableUnderColimitsOfShape.condition
        (ι ⋙ h.F) (ι ⋙ H.F) _ _
        (h.F.isColimitOfIsWellOrderContinuous j hj)
        (H.F.isColimitOfIsWellOrderContinuous j hj)
        (Functor.whiskerLeft ι τ) (fun k ↦ ih k.val k.property) (τ.app j)
        (fun k ↦ τ.naturality (homOfLE k.property.le))
  have hfinal : W (pushout.inl f g) :=
    IsStableUnderColimitsOfShape.condition h.F H.F _ _ h.isColimit H.isColimit τ hτ
      (pushout.inl f g) (fun j ↦ (h.inl_pushoutStageIncl g j).symm)
  rw [← W.cancel_right_of_respectsIso _ sq.isoPushout.hom, sq.inl_isoPushout_hom]
  exact hfinal

/-- Cobase change of a transfinite composition of strong stabilizer maps remains in the
one-square stabilizer. -/
lemma mem_verticalPushoutStabilizer [HasPushouts C] (hW : isomorphisms C ≤ W)
    (h : (verticalPushoutStabilizer W).TransfiniteCompositionOfShape J f) :
    verticalPushoutStabilizer W f := by
  intro X' Y' a f' b sq
  let H := h.toTransfiniteCompositionOfShape.pushout a
  have hmem : (cobaseChangeStabilizer W).TransfiniteCompositionOfShape J
      (pushout.inr f a) :=
    .mk H (fun j hj ↦ h.map_mem j hj _ _ _
      (h.isPushout_pushoutStageMap a (homOfLE (Order.le_succ j))))
  have hb : cobaseChangeStabilizer W (pushout.inr f a) :=
    mem_cobaseChangeStabilizer hW hmem
  let e : Arrow.mk b ≅ Arrow.mk (pushout.inr f a) :=
    Arrow.isoMk (Iso.refl _) sq.isoPushout (by simp)
  let _ := cobaseChangeStabilizer_respectsIso hW
  exact ((cobaseChangeStabilizer W).arrow_mk_iso_iff e).2 hb

end TransfiniteCompositionOfShape

/-- The strong stabilizer is stable under pushouts. -/
lemma verticalPushoutStabilizer_isStableUnderCobaseChange (W : MorphismProperty C) :
    (verticalPushoutStabilizer W).IsStableUnderCobaseChange := by
  constructor
  intro A A' B B' f a f' b sq hf X' Y' c r b' sq'
  exact hf (a ≫ c) (b ≫ r) b' (sq.flip.paste_vert sq')

/-- The strong stabilizer is stable under retracts when `W` is. -/
lemma verticalPushoutStabilizer_isStableUnderRetracts
    {W : MorphismProperty C} [W.IsStableUnderRetracts] [HasPushouts C] :
    (verticalPushoutStabilizer W).IsStableUnderRetracts := by
  constructor
  intro X Y A B f k r hk
  rw [mem_verticalPushoutStabilizer_iff] at hk ⊢
  intro X' Y' a f' b sq X'' Y'' g g' b' sq' hg
  let big := IsPushout.of_hasPushout k (r.r.left ≫ a)
  let rb : RetractArrow b (pushout.inr k (r.r.left ≫ a)) :=
    sq.retractArrowOfRetract (iP := r.i.left) (rP := r.r.left)
      (iQ := r.i.right) (rQ := r.r.right) (iP' := 𝟙 X') (rP' := 𝟙 X')
      big r.retract_right (by simp) r.i_w.symm r.r_w.symm
      (by simp) (by simp)
  let big' := IsPushout.of_hasPushout (pushout.inr k (r.r.left ≫ a)) g
  have hbig : W (pushout.inl (pushout.inr k (r.r.left ≫ a)) g) :=
    hk _ _ _ big _ _ _ big' hg
  have ei : rb.i.left = 𝟙 X' := by simp [rb]
  have er : rb.r.left = 𝟙 X' := by simp [rb]
  let rr : RetractArrow g' (pushout.inl (pushout.inr k (r.r.left ≫ a)) g) :=
    sq'.flip.retractArrowOfRetract (iP := rb.i.left) (rP := rb.r.left)
      (iQ := 𝟙 X'') (rQ := 𝟙 X'') (iP' := rb.i.right) (rP' := rb.r.right)
      big'.flip (by simp) rb.retract_right
      (by simp only [ei, Category.comp_id]; exact (Category.id_comp g).symm)
      (by simp only [er, Category.comp_id]; exact (Category.id_comp g).symm) rb.i_w.symm rb.r_w.symm
  exact W.of_retract rr hbig

/-- The strong stabilizer is stable under transfinite composition. -/
lemma verticalPushoutStabilizer_isStableUnderTransfiniteComposition
    {W : MorphismProperty C} [W.HasTwoOutOfThreeProperty]
    [W.IsStableUnderFilteredColimits.{w, w}] [HasPushouts C]
    (hW : isomorphisms C ≤ W) :
    (verticalPushoutStabilizer W).IsStableUnderTransfiniteComposition.{w} where
  isStableUnderTransfiniteCompositionOfShape _ _ _ _ _ :=
    ⟨fun _ _ _ ⟨h⟩ ↦ TransfiniteCompositionOfShape.mem_verticalPushoutStabilizer hW h⟩

/-- The strong stabilizer has small coproduct closure when `W` is filtered-colimit closed. -/
lemma verticalPushoutStabilizer_isStableUnderCoproducts
    {W : MorphismProperty C} [W.HasTwoOutOfThreeProperty]
    [W.IsStableUnderFilteredColimits.{w, w}] [HasPushouts C] [HasCoproducts.{w} C]
    (hW : isomorphisms C ≤ W) :
    IsStableUnderCoproducts.{w} (verticalPushoutStabilizer W) := by
  let _ := verticalPushoutStabilizer_isStableUnderCobaseChange W
  let _ := verticalPushoutStabilizer_isStableUnderTransfiniteComposition hW
  exact isStableUnderCoproducts_of_isStableUnderTransfiniteComposition _

end CategoryTheory.MorphismProperty
