/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.CofibrantSpanGluing

/-!
# Consumers of the cofibrant-span gluing lemma

The identity span gives an immediate ordinary-import consumer. A second consumer has initial
central objects and arbitrary weak equivalences between cofibrant outer objects. Its four legs are
the initial-object cofibrations, and its pushout map is the induced map between binary coproducts.
The standard cofibrant resolution supplies explicit, generally non-identity outer maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty

universe v u

namespace HomotopicalAlgebra.CofibrantSpanGluingConsumer

open HomotopicalAlgebra.Projective

variable {C : Type u} [Category.{v} C]

/-- The identity map on the identity span of a cofibrant object satisfies the gluing theorem. -/
theorem weakEquivalence_colim_map_id_span [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (X : C) (hX : IsCofibrant X) :
    WeakEquivalence ((colim : (WalkingSpan ⥤ C) ⥤ C).map
      (𝟙 (span (𝟙 X) (𝟙 X)))) := by
  refine weakEquivalence_colim_map _ hX hX hX hX hX hX ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · change Cofibration (𝟙 X)
    infer_instance
  · change Cofibration (𝟙 X)
    infer_instance
  · change Cofibration (𝟙 X)
    infer_instance
  · change Cofibration (𝟙 X)
    infer_instance
  · change WeakEquivalence (𝟙 X)
    infer_instance
  · change WeakEquivalence (𝟙 X)
    infer_instance
  · change WeakEquivalence (𝟙 X)
    infer_instance

/-- The initial object is cofibrant, giving an explicit non-vacuity witness for all span
examples. -/
theorem initial_isCofibrant [ModelCategory C] : IsCofibrant (⊥_ C) := by
  rw [isCofibrant_iff_of_isInitial (𝟙 (⊥_ C)) initialIsInitial]
  infer_instance

/-- Explicit non-vacuity of the identity-span consumer at the initial object. -/
theorem initial_weakEquivalence_colim_map_id_span [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] :
    WeakEquivalence ((colim : (WalkingSpan ⥤ C) ⥤ C).map
      (𝟙 (span (𝟙 (⊥_ C)) (𝟙 (⊥_ C))))) :=
  weakEquivalence_colim_map_id_span (⊥_ C) initial_isCofibrant

/-- A non-identity pushout consumer: two arbitrary weak equivalences between cofibrant objects
induce a weak equivalence between the coproducts obtained from the initial-centred spans. -/
theorem weakEquivalence_pushout_map_of_initial [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] {B D B' D' : C}
    (l : B ⟶ B') (r : D ⟶ D')
    (hB : IsCofibrant B) (hD : IsCofibrant D)
    (hB' : IsCofibrant B') (hD' : IsCofibrant D')
    (hl : WeakEquivalence l) (hr : WeakEquivalence r) :
    WeakEquivalence (pushout.map (initial.to B) (initial.to D)
      (initial.to B') (initial.to D') l r (𝟙 (⊥_ C)) (by simp) (by simp)) := by
  apply weakEquivalence_pushout_map
  all_goals first
    | exact initial_isCofibrant
    | exact hB
    | exact hD
    | exact hB'
    | exact hD'
    | exact hl
    | exact hr
    | infer_instance

/-- Explicit non-vacuity with genuine resolution maps: the standard cofibrant resolution of any
cofibrant object gives the two outer weak equivalences in the coproduct consumer. -/
theorem weakEquivalence_pushout_map_standardResolution [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] (X : C) (hX : IsCofibrant X) :
    WeakEquivalence (pushout.map
      (initial.to (CofibrantObject.HoCat.resolutionObj X))
      (initial.to (CofibrantObject.HoCat.resolutionObj X))
      (initial.to X) (initial.to X)
      (CofibrantObject.HoCat.pResolutionObj X)
      (CofibrantObject.HoCat.pResolutionObj X) (𝟙 (⊥_ C)) (by simp) (by simp)) := by
  exact weakEquivalence_pushout_map_of_initial _ _ inferInstance inferInstance hX hX
    inferInstance inferInstance

end HomotopicalAlgebra.CofibrantSpanGluingConsumer
