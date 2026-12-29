/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Brown
public import TauCeti.AlgebraicTopology.ModelCategory.Projective.Span
public import TauCeti.AlgebraicTopology.ModelCategory.Projective.WellOrder.FactorizationAssembly

/-!
# The projective model structure on a nonempty well order

Weak equivalences and fibrations are levelwise, while cofibrations are detected by the actual
relative-latching maps. Recursive factorization and lifting provide both weak factorization
systems. The colimit-constant adjunction is Quillen, so Brown's lemma proves colimit invariance
between cofibrant diagrams.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Functor

universe w v u

namespace HomotopicalAlgebra.Projective.WellOrder

variable {J : Type w} [LinearOrder J] [WellFoundedLT J] [Nonempty J]
  {C : Type u} [Category.{v} C] [ModelCategory C] [HasColimitsOfSize.{w, w} C]

/-- The least element of a nonempty well order. -/
local instance orderBotWellFoundedLT : OrderBot J := WellFoundedLT.toOrderBot J

/-- The successor structure determined by a well order. -/
local instance succOrderLinearWellFoundedLT : SuccOrder J := SuccOrder.ofLinearWellFoundedLT J

/-- Levelwise weak equivalences on a nonempty well order. -/
instance categoryWithWeakEquivalencesWellOrder : CategoryWithWeakEquivalences (J ⥤ C) where
  weakEquivalences := (weakEquivalences C).functorCategory J

/-- Levelwise fibrations on a nonempty well order. -/
instance categoryWithFibrationsWellOrder : CategoryWithFibrations (J ⥤ C) where
  fibrations := (fibrations C).functorCategory J

/-- Relative-latching cofibrations on a nonempty well order. -/
instance categoryWithCofibrationsWellOrder : CategoryWithCofibrations (J ⥤ C) where
  cofibrations := Relative (cofibrations C)

omit [WellFoundedLT J] [Nonempty J] [HasColimitsOfSize.{w, w} C] in
lemma weakEquivalences_wellOrder_def : weakEquivalences (J ⥤ C) =
    (weakEquivalences C).functorCategory J := rfl

omit [WellFoundedLT J] [Nonempty J] [HasColimitsOfSize.{w, w} C] in
lemma fibrations_wellOrder_def : fibrations (J ⥤ C) =
    (fibrations C).functorCategory J := rfl

omit [WellFoundedLT J] [Nonempty J] in
lemma cofibrations_wellOrder_def : cofibrations (J ⥤ C) = Relative (cofibrations C) := rfl

omit [WellFoundedLT J] [Nonempty J] [HasColimitsOfSize.{w, w} C] in
lemma trivialFibrations_wellOrder_eq : trivialFibrations (J ⥤ C) =
    (trivialFibrations C).functorCategory J := by
  ext S T φ
  constructor
  · rintro ⟨hf, hw⟩ j
    exact ⟨hf j, hw j⟩
  · intro h
    exact ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩

instance : IsWeakFactorizationSystem (cofibrations (J ⥤ C))
    (trivialFibrations (J ⥤ C)) := by
  rw [cofibrations_wellOrder_def, trivialFibrations_wellOrder_eq]
  apply IsWeakFactorizationSystem.mk'
  intro S T X Y φ π hφ hπ
  exact LiftOn.hasLiftingProperty_of_relative hφ
    (fun i p hi hp ↦ hasLiftingProperty_of_wfs i p hi hp) hπ

omit [Nonempty J] in
lemma trivialCofibrations_wellOrder_eq : trivialCofibrations (J ⥤ C) =
    Relative (trivialCofibrations C) := by
  ext S T φ
  change Relative (cofibrations C) φ ∧ (weakEquivalences C).functorCategory J φ ↔ _
  exact (relative_trivialCofibration_iff φ).symm

instance : IsWeakFactorizationSystem (trivialCofibrations (J ⥤ C))
    (fibrations (J ⥤ C)) := by
  rw [trivialCofibrations_wellOrder_eq, fibrations_wellOrder_def]
  apply IsWeakFactorizationSystem.mk'
  intro S T X Y φ π hφ hπ
  exact LiftOn.hasLiftingProperty_of_relative hφ
    (fun i p hi hp ↦ hasLiftingProperty_of_wfs i p hi hp) hπ

instance : (weakEquivalences (J ⥤ C)).HasTwoOutOfThreeProperty := by
  rw [weakEquivalences_wellOrder_def]
  infer_instance

/-- The projective model structure on diagrams indexed by a nonempty well order. -/
instance ModelCategory.wellOrder : ModelCategory (J ⥤ C) :=
  ModelCategory.mk' (J ⥤ C)

omit [WellFoundedLT J] [Nonempty J] [HasColimitsOfSize.{w, w} C] in
lemma weakEquivalence_wellOrder_iff {S T : J ⥤ C} (φ : S ⟶ T) :
    WeakEquivalence φ ↔ ∀ j, WeakEquivalence (φ.app j) := by
  simp only [weakEquivalence_iff, weakEquivalences_wellOrder_def]
  exact Iff.rfl

omit [WellFoundedLT J] [Nonempty J] [HasColimitsOfSize.{w, w} C] in
lemma fibration_wellOrder_iff {S T : J ⥤ C} (φ : S ⟶ T) :
    Fibration φ ↔ ∀ j, Fibration (φ.app j) := by
  simp only [fibration_iff, fibrations_wellOrder_def]
  exact Iff.rfl

omit [WellFoundedLT J] [Nonempty J] in
/-- A map is a projective cofibration exactly when all its actual relative-latching maps are
cofibrations. -/
lemma cofibration_wellOrder_iff {S T : J ⥤ C} (φ : S ⟶ T) :
    Cofibration φ ↔ ∀ t, Cofibration (relativeLatchingMap φ t) := by
  simp only [cofibration_iff, cofibrations_wellOrder_def, relative_iff]

/-- The constant functor is right Quillen and the colimit functor is left Quillen. -/
lemma colimConstAdj_wellOrder_isQuillen :
    (colimConstAdj (J := J) (C := C)).IsQuillen := by
  let _ : IsRightQuillen (Functor.const J : C ⥤ (J ⥤ C)) := by
    refine { fibrations_le := ?_, trivialFibrations_le := ?_ }
    · intro X Y f hf
      change fibrations (J ⥤ C) _
      rw [fibrations_wellOrder_def]
      exact fun _ ↦ hf
    · intro X Y f hf
      change trivialFibrations (J ⥤ C) _
      rw [trivialFibrations_wellOrder_eq]
      exact fun _ ↦ hf
  rw [Adjunction.isQuillen_iff_isRightQuillen]
  infer_instance

/-- The colimit functor preserves levelwise weak equivalences between projectively cofibrant
diagrams on a nonempty well order. -/
theorem weakEquivalence_colimMap_of_isCofibrant {S T : J ⥤ C} (φ : S ⟶ T)
    (hS : IsCofibrant S) (hT : IsCofibrant T)
    (hφ : ∀ j, WeakEquivalence (φ.app j)) : WeakEquivalence (colim.map φ) := by
  let _ := colimConstAdj_wellOrder_isQuillen (J := J) (C := C)
  let _ : IsLeftQuillen (colim : (J ⥤ C) ⥤ C) :=
    Adjunction.IsQuillen.isLeftQuillen (colimConstAdj (J := J) (C := C))
  let _ : IsCofibrant S := hS
  let _ : IsCofibrant T := hT
  let _ : WeakEquivalence φ := (weakEquivalence_wellOrder_iff φ).2 hφ
  exact IsLeftQuillen.map_weakEquivalence_of_isCofibrant (colim : (J ⥤ C) ⥤ C) φ

end HomotopicalAlgebra.Projective.WellOrder
