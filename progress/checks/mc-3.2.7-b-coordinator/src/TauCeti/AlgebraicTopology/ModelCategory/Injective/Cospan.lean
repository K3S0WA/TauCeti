/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Projective.Span
public import TauCeti.CategoryTheory.Localization.HomotopyColimitsOpposite
public import Mathlib.AlgebraicTopology.ModelCategory.Transport

/-!
# The injective model structure on cospans

The model structure is transported along the explicit equivalence between cospans in a category
and opposites of spans in its opposite category. Its weak equivalences are levelwise. A cospan is
fibrant when its three objects are fibrant and its two legs are fibrations.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization

universe v u

namespace HomotopicalAlgebra.Injective

variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- The equivalence from cospans to opposites of spans in the opposite category. -/
def cospanEquivalence : (WalkingSpanᵒᵖ ⥤ C) ≌ (WalkingSpan ⥤ Cᵒᵖ)ᵒᵖ :=
  (functorLeftOpEquivalence (J := WalkingSpan) (C := C)).symm

instance categoryWithCofibrationsCospan : CategoryWithCofibrations (WalkingSpanᵒᵖ ⥤ C) where
  cofibrations :=
    (cofibrations ((WalkingSpan ⥤ Cᵒᵖ)ᵒᵖ)).inverseImage cospanEquivalence.functor

instance categoryWithFibrationsCospan : CategoryWithFibrations (WalkingSpanᵒᵖ ⥤ C) where
  fibrations :=
    (fibrations ((WalkingSpan ⥤ Cᵒᵖ)ᵒᵖ)).inverseImage cospanEquivalence.functor

instance categoryWithWeakEquivalencesCospan :
    CategoryWithWeakEquivalences (WalkingSpanᵒᵖ ⥤ C) where
  weakEquivalences :=
    (weakEquivalences ((WalkingSpan ⥤ Cᵒᵖ)ᵒᵖ)).inverseImage cospanEquivalence.functor

/-- The transported injective model structure on cospans. -/
@[instance_reducible]
def ModelCategory.cospan : ModelCategory (WalkingSpanᵒᵖ ⥤ C) :=
  ModelCategory.transport cospanEquivalence rfl rfl rfl

attribute [local instance] ModelCategory.cospan

lemma weakEquivalences_cospan_def :
    weakEquivalences (WalkingSpanᵒᵖ ⥤ C) =
      (weakEquivalences C).functorCategory WalkingSpanᵒᵖ := by
  ext F G φ
  change (weakEquivalences (WalkingSpan ⥤ Cᵒᵖ)).op
    (cospanEquivalence.functor.map φ) ↔ _
  rw [Projective.weakEquivalences_span_def]
  constructor
  · intro h j
    apply (weakEquivalence_iff _).1
    have hj := (weakEquivalence_iff _).2 (h j.unop)
    have hj' := (weakEquivalences_unop_iff _).2 hj
    simpa [cospanEquivalence, functorLeftOpEquivalence, diagramRightOp] using hj'
  · intro h j
    apply (weakEquivalence_iff _).1
    have hj := (weakEquivalence_iff _).2 (h (Opposite.op j))
    have hj' : WeakEquivalence (φ.app (Opposite.op j)).op := inferInstance
    simpa [cospanEquivalence, functorLeftOpEquivalence, diagramRightOp] using hj'

/-- Fibrancy of a cospan is projective cofibrancy of its associated opposite span. -/
lemma isFibrant_cospan_iff_rightOp (F : WalkingSpanᵒᵖ ⥤ C) :
    IsFibrant F ↔ IsCofibrant F.rightOp := by
  let hT : IsTerminal (cospanEquivalence.functor.obj (⊤_ (WalkingSpanᵒᵖ ⥤ C))) :=
    terminalIsTerminal.isTerminalObj cospanEquivalence.functor _
  let hI : IsInitial (cospanEquivalence.functor.obj (⊤_ (WalkingSpanᵒᵖ ⥤ C))).unop :=
    initialUnopOfTerminal hT
  have he : (cospanEquivalence.functor.obj F).unop = F.rightOp := rfl
  rw [isFibrant_iff, ← he]
  rw [fibration_iff]
  -- Transport detects fibrations after applying the equivalence.
  change fibrations ((WalkingSpan ⥤ Cᵒᵖ)ᵒᵖ)
    (cospanEquivalence.functor.map (terminal.from F)) ↔ _
  rw [← fibration_iff, ← cofibration_unop_iff]
  exact (isCofibrant_iff_of_isInitial
    (cospanEquivalence.functor.map (terminal.from F)).unop hI).symm

/-- Cofibrancy in an opposite model category is fibrancy of the unopposed object. -/
lemma isCofibrant_op_iff_isFibrant_unop {X : Cᵒᵖ} :
    IsCofibrant X ↔ IsFibrant X.unop := by
  rw [isCofibrant_iff_of_isInitial (terminal.from X.unop).op
    (initialOpOfTerminal terminalIsTerminal), isFibrant_iff, cofibration_op_iff]

/-- A cospan is fibrant exactly when its objects are fibrant and its legs are fibrations. -/
lemma isFibrant_cospan_iff (F : WalkingSpanᵒᵖ ⥤ C) :
    IsFibrant F ↔
      (IsFibrant (F.obj (Opposite.op WalkingSpan.zero)) ∧
        IsFibrant (F.obj (Opposite.op WalkingSpan.left)) ∧
        IsFibrant (F.obj (Opposite.op WalkingSpan.right))) ∧
      Fibration (F.map (Quiver.Hom.op WalkingSpan.Hom.fst)) ∧
      Fibration (F.map (Quiver.Hom.op WalkingSpan.Hom.snd)) := by
  rw [isFibrant_cospan_iff_rightOp, Projective.isCofibrant_span_iff]
  constructor
  · rintro ⟨⟨h0, hL, hR⟩, hf, hs⟩
    rw [isCofibrant_op_iff_isFibrant_unop] at h0 hL hR
    refine ⟨⟨h0, hL, hR⟩, ?_, ?_⟩
    · exact (cofibration_op_iff _).1 hf
    · exact (cofibration_op_iff _).1 hs
  · rintro ⟨⟨h0, hL, hR⟩, hf, hs⟩
    refine ⟨⟨?_, ?_, ?_⟩, (cofibration_op_iff _).2 hf, (cofibration_op_iff _).2 hs⟩
    · exact (isCofibrant_op_iff_isFibrant_unop).2 h0
    · exact (isCofibrant_op_iff_isFibrant_unop).2 hL
    · exact (isCofibrant_op_iff_isFibrant_unop).2 hR

/-- Injective cofibrations of cospans are exactly the levelwise cofibrations. -/
lemma cofibration_cospan_iff {F G : WalkingSpanᵒᵖ ⥤ C} (φ : F ⟶ G) :
    Cofibration φ ↔ ∀ j, Cofibration (φ.app j) := by
  rw [cofibration_iff]
  change (fibrations (WalkingSpan ⥤ Cᵒᵖ)).op (cospanEquivalence.functor.map φ) ↔ _
  rw [Projective.fibrations_span_def]
  constructor
  · intro h j
    have hj := (fibration_iff _).2 (h j.unop)
    exact (cofibration_unop_iff (φ.app j).op).2 (by
      simpa [cospanEquivalence, functorLeftOpEquivalence, diagramRightOp] using hj)
  · intro h j
    apply (fibration_iff _).1
    have hj0 : Cofibration ((φ.app (Opposite.op j)).op.unop) := by simpa using h _
    have hj := (cofibration_unop_iff (φ.app (Opposite.op j)).op).1 hj0
    simpa [cospanEquivalence, functorLeftOpEquivalence, diagramRightOp] using hj

/-- The constant-cospan functor is left Quillen for the injective model structure. -/
lemma constIsLeftQuillen :
    IsLeftQuillen (Functor.const WalkingSpanᵒᵖ : C ⥤ (WalkingSpanᵒᵖ ⥤ C)) := by
  apply IsLeftQuillen.of
  · intro X Y f hf
    rw [← cofibration_iff, cofibration_cospan_iff]
    intro j
    exact (cofibration_iff _).2 hf
  · intro X Y f hf
    constructor
    · rw [← cofibration_iff, cofibration_cospan_iff]
      intro j
      exact (cofibration_iff _).2 hf.1
    · rw [weakEquivalences_cospan_def]
      intro _
      exact hf.2

/-- The limit-constant adjunction on cospans is Quillen. -/
lemma limitConstAdjIsQuillen [HasLimitsOfShape WalkingSpanᵒᵖ C] :
    (constLimAdj (J := WalkingSpanᵒᵖ) (C := C)).IsQuillen := by
  rw [Adjunction.isQuillen_iff_isLeftQuillen]
  exact constIsLeftQuillen

end HomotopicalAlgebra.Injective
