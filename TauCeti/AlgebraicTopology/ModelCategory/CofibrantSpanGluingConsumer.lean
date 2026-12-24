/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.CofibrantSpanGluing

/-!
# Consumers of the cofibrant-span gluing lemma

The first consumer applies the fully explicit theorem to the identity map of an identity span.
The second uses the spans formed by the two initial maps into `X` and `Y`. Their pushouts are
binary coproducts, and `initialLegSpanMap f` has the two outer components `f`; no identity or
isomorphism assumption on `f` is made. Thus this is a nontrivial pushout-map consumer, with the
leg cofibrations supplied precisely by cofibrancy of `X` and `Y`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty

universe v u

namespace HomotopicalAlgebra.Projective.CofibrantSpanGluingConsumer

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  [HasColimitsOfShape WalkingSpan C]

/-- The identity map of the identity span on a cofibrant object satisfies gluing. -/
theorem weakEquivalence_colim_map_identity_span (X : C) [IsCofibrant X] :
    WeakEquivalence (colim.map (𝟙 (span (𝟙 X) (𝟙 X)))) := by
  apply weakEquivalence_colim_map_of_cofibrant_span
  all_goals dsimp [span]
  all_goals infer_instance

/-- The span with centre the initial object and both outer objects `X`. -/
abbrev initialLegSpan (X : C) : WalkingSpan ⥤ C :=
  span (initial.to X) (initial.to X)

/-- A morphism induces a map between the spans with two initial legs. Its outer components are
exactly the given morphism, while its central component is the identity on the initial object. -/
def initialLegSpanMap {X Y : C} (f : X ⟶ Y) : initialLegSpan X ⟶ initialLegSpan Y :=
  spanHomMk (𝟙 _) f f (by apply initialIsInitial.hom_ext) (by apply initialIsInitial.hom_ext)

omit [HasColimitsOfShape WalkingSpan C] in
/-- The span with two initial legs into a cofibrant object is projectively cofibrant. -/
lemma isCofibrant_initialLegSpan (X : C) [IsCofibrant X] :
    IsCofibrant (initialLegSpan X) := by
  have hbot : IsCofibrant (⊥_ C) := by
    change Cofibration (initial.to (⊥_ C))
    rw [Subsingleton.elim (initial.to (⊥_ C)) (𝟙 _)]
    infer_instance
  rw [isCofibrant_span_iff]
  refine ⟨⟨hbot, show IsCofibrant X from inferInstance,
    show IsCofibrant X from inferInstance⟩, ?_, ?_⟩ <;>
    change Cofibration (initial.to X) <;> infer_instance

/-- One-sided gluing applies to the induced comparison of binary coproducts associated to an
arbitrary weak equivalence between cofibrant objects. Only the first leg proof is supplied. -/
theorem weakEquivalence_colim_map_initialLegSpanMap {X Y : C} (f : X ⟶ Y)
    [IsCofibrant X] [IsCofibrant Y] [WeakEquivalence f] :
    WeakEquivalence (colim.map (initialLegSpanMap f)) := by
  have hS := (isCofibrant_span_iff _).1 (isCofibrant_initialLegSpan X)
  have hT := (isCofibrant_span_iff _).1 (isCofibrant_initialLegSpan Y)
  refine weakEquivalence_colim_map_of_cofibrant_span (initialLegSpanMap f)
    hS.1.1 hS.1.2.1 hS.1.2.2 hS.2.1 hT.1.1 hT.1.2.1 hT.1.2.2 hT.2.1 ?_ ?_ ?_
  · change WeakEquivalence (𝟙 (⊥_ C))
    infer_instance
  · change WeakEquivalence f
    infer_instance
  · change WeakEquivalence f
    infer_instance

end HomotopicalAlgebra.Projective.CofibrantSpanGluingConsumer
