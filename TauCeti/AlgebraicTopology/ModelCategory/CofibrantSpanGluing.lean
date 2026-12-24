/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Brown
public import TauCeti.AlgebraicTopology.ModelCategory.CofibrantPushout
public import TauCeti.AlgebraicTopology.ModelCategory.Projective.Span

/-!
# Gluing weak equivalences along cofibrant spans

The projective form assumes that both legs are cofibrations and uses Brown's lemma. The
one-sided gluing theorem assumes only that the legs toward `WalkingSpan.left` are cofibrations.
Its two actual pushout squares are homotopy cocartesian, and their actual comparison is identified
with the canonical isomorphism between homotopy colimits. All conclusions concern `colim.map`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization

universe v u

namespace HomotopicalAlgebra.Projective

open CommutativeSquare

variable {C : Type u} [Category.{v} C]

private theorem colimConstAdj_span_isQuillen [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] :
    (colimConstAdj (J := WalkingSpan) (C := C)).IsQuillen := by
  let _ : IsRightQuillen (Functor.const WalkingSpan : C ⥤ (WalkingSpan ⥤ C)) := by
    apply IsRightQuillen.of
    · intro X Y f hf
      change fibrations (WalkingSpan ⥤ C) _
      rw [fibrations_span_def]
      exact fun _ ↦ hf
    · intro X Y f hf
      change trivialFibrations (WalkingSpan ⥤ C) _
      rw [trivialFibrations_span_eq]
      exact fun _ ↦ hf
  rw [Adjunction.isQuillen_iff_isRightQuillen]
  infer_instance

/-- The colimit functor preserves weak equivalences between projectively cofibrant spans. -/
theorem weakEquivalence_colim_map [ModelCategory C] [HasColimitsOfShape WalkingSpan C]
    {S T : WalkingSpan ⥤ C} (φ : S ⟶ T) (hS : IsCofibrant S) (hT : IsCofibrant T)
    (hφ : ∀ j, WeakEquivalence (φ.app j)) : WeakEquivalence (colim.map φ) := by
  let _ := colimConstAdj_span_isQuillen (C := C)
  let _ : IsLeftQuillen (colim : (WalkingSpan ⥤ C) ⥤ C) :=
    (colimConstAdj (J := WalkingSpan) (C := C)).isLeftQuillen
  let _ : IsCofibrant S := hS
  let _ : IsCofibrant T := hT
  let _ : WeakEquivalence φ := (weakEquivalence_span_iff φ).2 hφ
  exact IsLeftQuillen.map_weakEquivalence_of_isCofibrant
    (colim : (WalkingSpan ⥤ C) ⥤ C) φ

/-- **One-sided gluing lemma for cofibrant spans.**

Suppose that all three objects in each span are cofibrant, the legs toward `WalkingSpan.left` are
cofibrations, and all three components of `φ` are weak equivalences. Then the actual induced
pushout morphism `colim.map φ` is a weak equivalence. No cofibration condition is imposed on the
legs toward `WalkingSpan.right`. -/
theorem weakEquivalence_colim_map_of_cofibrant_span [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] {S T : WalkingSpan ⥤ C} (φ : S ⟶ T)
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
  let L := (weakEquivalences C).Q
  let LJ := ((weakEquivalences C).functorCategory WalkingSpan).Q
  let _ : IsCofibrant (S.obj WalkingSpan.zero) := hS₀
  let _ : IsCofibrant (S.obj WalkingSpan.left) := hSₗ
  let _ : IsCofibrant (S.obj WalkingSpan.right) := hSᵣ
  let _ : Cofibration (S.map WalkingSpan.Hom.fst) := hSfst
  let _ : IsCofibrant (T.obj WalkingSpan.zero) := hT₀
  let _ : IsCofibrant (T.obj WalkingSpan.left) := hTₗ
  let _ : IsCofibrant (T.obj WalkingSpan.right) := hTᵣ
  let _ : Cofibration (T.map WalkingSpan.Hom.fst) := hTfst
  have hcS : IsHomotopyCocartesian (weakEquivalences C) L LJ (pushoutSquare S) := by
    apply isHomotopyCocartesian_of_isPushout_of_isCofibrant L LJ
    exact (IsPushout.of_isColimit_cocone (colimit.isColimit S)).flip
  have hcT : IsHomotopyCocartesian (weakEquivalences C) L LJ (pushoutSquare T) := by
    apply isHomotopyCocartesian_of_isPushout_of_isCofibrant L LJ
    exact (IsPushout.of_isColimit_cocone (colimit.isColimit T)).flip
  have hΦ : ∀ j, weakEquivalences C ((spanMap (pushoutSquareNatMap φ)).app j) := by
    rintro (_ | _ | _)
    · exact (weakEquivalence_iff _).1 hφ₀
    · exact (weakEquivalence_iff _).1 hφₗ
    · exact (weakEquivalence_iff _).1 hφᵣ
  rw [← pushoutSquareNatMap_right_right φ]
  apply (weakEquivalence_iff_isIso_map L _).2
  exact IsHomotopyColimitCocone.isIso_map_precompose (weakEquivalences C) L LJ
    (spanMap (pushoutSquareNatMap φ)) hΦ (cocone (pushoutSquare T)) hcT
    (cocone (pushoutSquare S)) hcS _ (cocone_precompose_spanMap _)

end HomotopicalAlgebra.Projective
