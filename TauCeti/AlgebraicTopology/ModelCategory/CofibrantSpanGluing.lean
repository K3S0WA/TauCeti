/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.BrownLemma
public import TauCeti.AlgebraicTopology.ModelCategory.Projective.Span
public import TauCeti.AlgebraicTopology.ModelCategory.Quillen.Basic

/-!
# Gluing weak equivalences along cofibrant spans

This file proves ModelCategories §3.2.5. Both legs of each span are cofibrations and all three
objects of each span are cofibrant. Thus both spans are cofibrant in the projective model
structure, and the left Quillen colimit functor preserves a levelwise weak equivalence between
them by Brown's lemma. The conclusion concerns the actual induced morphism `colim.map`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty

universe v u

namespace HomotopicalAlgebra.Projective

open scoped HomotopicalAlgebra.Projective

variable {C : Type u} [Category.{v} C]

private theorem colimConstAdj_span_isQuillen [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] :
    (colimConstAdj (J := WalkingSpan) (C := C)).IsQuillen := by
  let _ : CategoryTheory.Functor.IsRightQuillen
      (Functor.const WalkingSpan : C ⥤ (WalkingSpan ⥤ C)) := by
    constructor
    · intro X Y f hf
      change fibrations (WalkingSpan ⥤ C) _
      rw [fibrations_functor_def]
      exact fun _ ↦ hf
    · intro X Y f hf
      change trivialFibrations (WalkingSpan ⥤ C) _
      rw [trivialFibrations_functor_eq]
      exact fun _ ↦ hf
  rw [Adjunction.isQuillen_iff_isRightQuillen]
  infer_instance

/-- The colimit functor preserves weak equivalences between projectively cofibrant spans. -/
theorem weakEquivalence_colim_map [ModelCategory C] [HasColimitsOfShape WalkingSpan C]
    {S T : WalkingSpan ⥤ C} (φ : S ⟶ T) (hS : IsCofibrant S) (hT : IsCofibrant T)
    (hφ : ∀ j, WeakEquivalence (φ.app j)) : WeakEquivalence (colim.map φ) := by
  let _ := colimConstAdj_span_isQuillen (C := C)
  let _ : CategoryTheory.Functor.IsLeftQuillen (colim : (WalkingSpan ⥤ C) ⥤ C) :=
    CategoryTheory.Adjunction.IsQuillen.isLeftQuillen
      (colimConstAdj (J := WalkingSpan) (C := C))
  let _ : IsCofibrant S := hS
  let _ : IsCofibrant T := hT
  let _ : WeakEquivalence φ := (weakEquivalence_functor_iff φ).2 hφ
  rw [weakEquivalence_iff]
  apply CategoryTheory.Functor.map_mem_of_isCofibrant
    (colim : (WalkingSpan ⥤ C) ⥤ C) (weakEquivalences C) ?_ φ
  intro X Y f hX hY hf hWE
  let _ : IsCofibrant X := hX
  let _ : IsCofibrant Y := hY
  let _ : Cofibration f := hf
  let _ : WeakEquivalence f := hWE
  exact (weakEquivalence_iff _).1
    (CategoryTheory.Functor.IsLeftQuillen.map_weakEquivalence_of_cofibration
      (colim : (WalkingSpan ⥤ C) ⥤ C) f)

/-- **Gluing lemma for cofibrant spans**, ModelCategories §3.2.5.

If all three objects in each span are cofibrant, both legs in each span are cofibrations, and
all three components of a map of spans are weak equivalences, then its induced pushout morphism
is a weak equivalence. No one-sided leg hypothesis is omitted. -/
theorem weakEquivalence_colim_map_of_cofibrant_span [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] {S T : WalkingSpan ⥤ C} (φ : S ⟶ T)
    (hS₀ : IsCofibrant (S.obj WalkingSpan.zero))
    (hSₗ : IsCofibrant (S.obj WalkingSpan.left))
    (hSᵣ : IsCofibrant (S.obj WalkingSpan.right))
    (hSfst : Cofibration (S.map WalkingSpan.Hom.fst))
    (hSsnd : Cofibration (S.map WalkingSpan.Hom.snd))
    (hT₀ : IsCofibrant (T.obj WalkingSpan.zero))
    (hTₗ : IsCofibrant (T.obj WalkingSpan.left))
    (hTᵣ : IsCofibrant (T.obj WalkingSpan.right))
    (hTfst : Cofibration (T.map WalkingSpan.Hom.fst))
    (hTsnd : Cofibration (T.map WalkingSpan.Hom.snd))
    (hφ₀ : WeakEquivalence (φ.app WalkingSpan.zero))
    (hφₗ : WeakEquivalence (φ.app WalkingSpan.left))
    (hφᵣ : WeakEquivalence (φ.app WalkingSpan.right)) :
    WeakEquivalence (colim.map φ) := by
  refine weakEquivalence_colim_map φ
    ((isCofibrant_span_iff S).2 ⟨⟨hS₀, hSₗ, hSᵣ⟩, hSfst, hSsnd⟩)
    ((isCofibrant_span_iff T).2 ⟨⟨hT₀, hTₗ, hTᵣ⟩, hTfst, hTsnd⟩) ?_
  rintro (_ | _ | _)
  exacts [hφ₀, hφₗ, hφᵣ]

end HomotopicalAlgebra.Projective
