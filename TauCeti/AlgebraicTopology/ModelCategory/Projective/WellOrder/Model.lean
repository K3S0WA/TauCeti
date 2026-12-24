/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Projective.WellOrder.GlobalFactorization
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
public import Mathlib.AlgebraicTopology.ModelCategory.Instances

/-!
# The projective model structure on a well-ordered diagram category

Fibrations and weak equivalences are levelwise. Cofibrations and trivial cofibrations are the
maps whose actual relative latching maps have the corresponding property. The two recursive
factorizations and transfinite lifting give both weak factorization systems. `ModelCategory.mk'`
then supplies the projective model structure, retaining the roadmap's nonempty hypothesis.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty Opposite

universe w v u

namespace HomotopicalAlgebra.Projective.WellOrder

open SmallObject SuccStruct FactorizationOn

noncomputable section

variable {J : Type w} [LinearOrder J] {C : Type u} [Category.{v} C]

/-- The levelwise fibration structure on a well-ordered diagram category. -/
instance categoryWithFibrations [ModelCategory C] : CategoryWithFibrations (J ⥤ C) where
  fibrations := (fibrations C).functorCategory J

/-- The levelwise weak-equivalence structure on a well-ordered diagram category. -/
instance categoryWithWeakEquivalences [ModelCategory C] : CategoryWithWeakEquivalences (J ⥤ C) where
  weakEquivalences := (weakEquivalences C).functorCategory J

/-- The relative-latching cofibration structure on a well-ordered diagram category. -/
instance categoryWithCofibrations [ModelCategory C] [HasColimitsOfSize.{w, w} C] :
    CategoryWithCofibrations (J ⥤ C) where
  cofibrations := Relative (cofibrations C)

lemma fibrations_wellOrder_def [ModelCategory C] :
    fibrations (J ⥤ C) = (fibrations C).functorCategory J := rfl

lemma weakEquivalences_wellOrder_def [ModelCategory C] :
    weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J := rfl

lemma cofibrations_wellOrder_def [ModelCategory C] [HasColimitsOfSize.{w, w} C] :
    cofibrations (J ⥤ C) = Relative (cofibrations C) := rfl

lemma trivialFibrations_wellOrder_eq [ModelCategory C] :
    trivialFibrations (J ⥤ C) = (trivialFibrations C).functorCategory J := by
  ext S T φ
  constructor
  · rintro ⟨hf, hw⟩ j
    exact ⟨hf j, hw j⟩
  · intro h
    exact ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩

/-- A map is a projective weak equivalence exactly when every component is one. -/
lemma weakEquivalence_wellOrder_iff [ModelCategory C] {S T : J ⥤ C} (φ : S ⟶ T) :
    WeakEquivalence φ ↔ ∀ j, WeakEquivalence (φ.app j) := by
  simp only [weakEquivalence_iff, weakEquivalences_wellOrder_def]
  exact Iff.rfl

/-- A map is a projective fibration exactly when every component is one. -/
lemma fibration_wellOrder_iff [ModelCategory C] {S T : J ⥤ C} (φ : S ⟶ T) :
    Fibration φ ↔ ∀ j, Fibration (φ.app j) := by
  simp only [fibration_iff, fibrations_wellOrder_def]
  exact Iff.rfl

/-- A projective cofibration is equivalently a map whose actual relative latching maps are
cofibrations. -/
lemma cofibration_wellOrder_iff [ModelCategory C] [HasColimitsOfSize.{w, w} C]
    [HasPushouts C] {S T : J ⥤ C} (φ : S ⟶ T) :
    Cofibration φ ↔ ∀ t, Cofibration (relativeLatchingMap φ t) := by
  simp only [cofibration_iff, cofibrations_wellOrder_def, relative_iff]

/-- The recursive construction gives the cofibration/trivial-fibration factorization. -/
instance hasFactorization_cofibrations [ModelCategory C] [HasColimitsOfSize.{w, w} C]
    [HasPushouts C] [WellFoundedLT J] :
    HasFactorization (Relative (cofibrations C) (J := J))
      ((trivialFibrations C).functorCategory J) where
  nonempty_mapFactorizationData φ :=
    ⟨recursiveFactorizationData φ (I := cofibrations C) (J' := trivialFibrations C)⟩

/-- The recursive construction gives the trivial-cofibration/fibration factorization. -/
instance hasFactorization_trivialCofibrations [ModelCategory C] [HasColimitsOfSize.{w, w} C]
    [HasPushouts C] [WellFoundedLT J] :
    HasFactorization (Relative (trivialCofibrations C) (J := J))
      ((fibrations C).functorCategory J) where
  nonempty_mapFactorizationData φ :=
    ⟨recursiveFactorizationData φ (I := trivialCofibrations C) (J' := fibrations C)⟩

/-- The trivial projective cofibrations are exactly the maps whose actual relative latching maps
are trivial cofibrations. -/
lemma trivialCofibrations_wellOrder_eq_relative [ModelCategory C]
    [HasColimitsOfSize.{w, w} C] [HasPushouts C] [WellFoundedLT J] :
    trivialCofibrations (J ⥤ C) = Relative (trivialCofibrations C) := by
  ext S T φ
  constructor
  · intro hφ
    change Relative (cofibrations C) φ ∧ (weakEquivalences C).functorCategory J φ at hφ
    rw [relative_iff] at hφ ⊢
    intro t
    induction t using WellFoundedLT.induction with
    | ind t ih =>
      have hprev : Relative (trivialCofibrations C)
          (Functor.whiskerLeft (Set.principalSegIio t).monotone.functor φ) := by
        intro s
        exact ⟨(LatchingData.canonical φ s.val).reindexInitialSeg
          (Set.principalSegIio t : Set.Iio t ≤i J) s, ih s.val s.property⟩
      have hL : trivialCofibrations C (colimMap (restrictionMap φ t)) :=
        colimMap_mem_of_relative (trivialCofibrations C) (fibrations C) _ hprev
          (fibrations_llp C).symm
      have hpush : trivialCofibrations C
          (pushout.inl (latchingMap S t) (colimMap (restrictionMap φ t))) :=
        MorphismProperty.of_isPushout (.of_hasPushout _ _) hL
      have hweak : weakEquivalences C
          (pushout.inl (latchingMap S t) (colimMap (restrictionMap φ t)) ≫
            relativeLatchingMap φ t) := by
        rw [pushout_inl_relativeLatchingMap]
        exact hφ.2 t
      exact ⟨hφ.1 t, (weakEquivalences C).of_precomp _ _ hpush.2 hweak⟩
  · intro hφ
    rw [relative_iff] at hφ
    change Relative (cofibrations C) φ ∧ (weakEquivalences C).functorCategory J φ
    constructor
    · rw [relative_iff]
      exact fun t ↦ (hφ t).1
    · intro t
      have hprev : Relative (trivialCofibrations C)
          (Functor.whiskerLeft (Set.principalSegIio t).monotone.functor φ) := by
        intro s
        exact ⟨(LatchingData.canonical φ s.val).reindexInitialSeg
          (Set.principalSegIio t : Set.Iio t ≤i J) s, hφ s.val⟩
      have hL : trivialCofibrations C (colimMap (restrictionMap φ t)) :=
        colimMap_mem_of_relative (trivialCofibrations C) (fibrations C) _ hprev
          (fibrations_llp C).symm
      have hpush : trivialCofibrations C
          (pushout.inl (latchingMap S t) (colimMap (restrictionMap φ t))) :=
        MorphismProperty.of_isPushout (.of_hasPushout _ _) hL
      rw [← pushout_inl_relativeLatchingMap]
      exact (weakEquivalences C).comp_mem _ _ hpush.2 (hφ t).2

instance isWeakFactorizationSystem_cofibrations [ModelCategory C]
    [HasColimitsOfSize.{w, w} C] [HasPushouts C] [WellFoundedLT J] :
    IsWeakFactorizationSystem (cofibrations (J ⥤ C)) (trivialFibrations (J ⥤ C)) := by
  rw [cofibrations_wellOrder_def, trivialFibrations_wellOrder_eq]
  apply IsWeakFactorizationSystem.mk'
  intro S T X Y φ π hφ hπ
  exact LiftOn.hasLiftingProperty_of_relative hφ
    (fun i p hi hp ↦ hasLiftingProperty_of_wfs i p hi hp) hπ

instance isWeakFactorizationSystem_trivialCofibrations [ModelCategory C]
    [HasColimitsOfSize.{w, w} C] [HasPushouts C] [WellFoundedLT J] :
    IsWeakFactorizationSystem (trivialCofibrations (J ⥤ C)) (fibrations (J ⥤ C)) := by
  rw [trivialCofibrations_wellOrder_eq_relative, fibrations_wellOrder_def]
  apply IsWeakFactorizationSystem.mk'
  intro S T X Y φ π hφ hπ
  exact LiftOn.hasLiftingProperty_of_relative hφ
    (fun i p hi hp ↦ hasLiftingProperty_of_wfs i p hi hp) hπ

instance weakEquivalences_wellOrder_hasTwoOutOfThreeProperty [ModelCategory C] :
    (weakEquivalences (J ⥤ C)).HasTwoOutOfThreeProperty := by
  rw [weakEquivalences_wellOrder_def]
  exact
    { comp_mem := fun f g hf hg j ↦ (weakEquivalences C).comp_mem _ _ (hf j) (hg j)
      of_postcomp := fun f g hg hfg j ↦ (weakEquivalences C).of_postcomp _ _ (hg j) (hfg j)
      of_precomp := fun f g hf hfg j ↦ (weakEquivalences C).of_precomp _ _ (hf j) (hfg j) }

/-- The named projective model structure on diagrams indexed by a nonempty well order. -/
@[instance_reducible]
def projectiveModelCategory [ModelCategory C] [HasColimitsOfSize.{w, w} C]
    [HasPushouts C] [Nonempty J] [WellFoundedLT J] : ModelCategory (J ⥤ C) := by
  let _ := WellFoundedLT.toOrderBot J
  exact ModelCategory.mk' (J ⥤ C)

/-- The projective model structure on diagrams indexed by a nonempty well order. -/
@[instance_reducible]
instance ModelCategory.wellOrder [ModelCategory C] [HasColimitsOfSize.{w, w} C]
    [HasPushouts C] [Nonempty J] [WellFoundedLT J] : ModelCategory (J ⥤ C) :=
  projectiveModelCategory (J := J) (C := C)

end

end HomotopicalAlgebra.Projective.WellOrder
