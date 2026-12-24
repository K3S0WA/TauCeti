/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Brown
public import TauCeti.AlgebraicTopology.ModelCategory.Projective.Span

/-!
# Gluing weak equivalences of cofibrant spans

A levelwise weak equivalence between projectively cofibrant spans induces a weak equivalence
between their colimits. The proof uses an explicit Brown factorization of the map of spans. The
colimit functor sends its two cofibration arrows to weak equivalences; two out of three and the
section in the factorization then give the conclusion. No one-sided gluing or pasting theorem is
used.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty

universe v u

namespace HomotopicalAlgebra.Projective

variable {C : Type u} [Category.{v} C]

private lemma weakEquivalence_colim_map_of_isCofibrant [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] {S T : WalkingSpan ⥤ C} (φ : S ⟶ T)
    (hS : IsCofibrant S) (hT : IsCofibrant T) (hφ : WeakEquivalence φ) :
    WeakEquivalence ((colim : (WalkingSpan ⥤ C) ⥤ C).map φ) := by
  let _ := hS
  let _ := hT
  let _ := hφ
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
  let _ : IsLeftQuillen (colim : (WalkingSpan ⥤ C) ⥤ C) :=
    (colimConstAdj (J := WalkingSpan) (C := C)).isLeftQuillen_iff_isRightQuillen.2
      inferInstance
  let h : CofibrantBrownFactorization φ := Classical.arbitrary _
  let _ : Cofibration h.i := ⟨h.hi⟩
  have : WeakEquivalence ((colim : (WalkingSpan ⥤ C) ⥤ C).map h.i) :=
    IsLeftQuillen.map_weakEquivalence _ _
  have : WeakEquivalence ((colim : (WalkingSpan ⥤ C) ⥤ C).map h.s) :=
    IsLeftQuillen.map_weakEquivalence _ _
  have : WeakEquivalence ((colim : (WalkingSpan ⥤ C) ⥤ C).map h.s ≫
      (colim : (WalkingSpan ⥤ C) ⥤ C).map h.p) := by
    rw [← Functor.map_comp, h.s_p]
    rw [(colim : (WalkingSpan ⥤ C) ⥤ C).map_id]
    infer_instance
  have : WeakEquivalence ((colim : (WalkingSpan ⥤ C) ⥤ C).map h.p) :=
    weakEquivalence_of_precomp ((colim : (WalkingSpan ⥤ C) ⥤ C).map h.s)
      ((colim : (WalkingSpan ⥤ C) ⥤ C).map h.p)
  rw [← h.fac, Functor.map_comp]
  infer_instance

/-- **Gluing lemma for cofibrant spans.** If all six objects are cofibrant, all four legs are
cofibrations, and all three components of a map of spans are weak equivalences, then its induced
colimit map is a weak equivalence. -/
theorem weakEquivalence_colim_map [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] {S T : WalkingSpan ⥤ C} (φ : S ⟶ T)
    (hS₀ : IsCofibrant (S.obj WalkingSpan.zero))
    (hSL : IsCofibrant (S.obj WalkingSpan.left))
    (hSR : IsCofibrant (S.obj WalkingSpan.right))
    (hT₀ : IsCofibrant (T.obj WalkingSpan.zero))
    (hTL : IsCofibrant (T.obj WalkingSpan.left))
    (hTR : IsCofibrant (T.obj WalkingSpan.right))
    (hSf : Cofibration (S.map WalkingSpan.Hom.fst))
    (hSg : Cofibration (S.map WalkingSpan.Hom.snd))
    (hTf : Cofibration (T.map WalkingSpan.Hom.fst))
    (hTg : Cofibration (T.map WalkingSpan.Hom.snd))
    (hφ₀ : WeakEquivalence (φ.app WalkingSpan.zero))
    (hφL : WeakEquivalence (φ.app WalkingSpan.left))
    (hφR : WeakEquivalence (φ.app WalkingSpan.right)) :
    WeakEquivalence ((colim : (WalkingSpan ⥤ C) ⥤ C).map φ) := by
  apply weakEquivalence_colim_map_of_isCofibrant φ
    ((isCofibrant_span_iff S).2 ⟨⟨hS₀, hSL, hSR⟩, hSf, hSg⟩)
    ((isCofibrant_span_iff T).2 ⟨⟨hT₀, hTL, hTR⟩, hTf, hTg⟩)
  rw [weakEquivalence_span_iff]
  rintro (_ | _ | _)
  exacts [hφ₀, hφL, hφR]

/-- The gluing lemma expressed with the canonical map between two chosen pushouts. -/
theorem weakEquivalence_pushout_map [ModelCategory C]
    [HasColimitsOfShape WalkingSpan C] {A B D A' B' D' : C}
    (f : A ⟶ B) (g : A ⟶ D) (f' : A' ⟶ B') (g' : A' ⟶ D')
    (l : B ⟶ B') (r : D ⟶ D') (z : A ⟶ A')
    (hl : z ≫ f' = f ≫ l) (hr : z ≫ g' = g ≫ r)
    (hA : IsCofibrant A) (hB : IsCofibrant B) (hD : IsCofibrant D)
    (hA' : IsCofibrant A') (hB' : IsCofibrant B') (hD' : IsCofibrant D')
    (hf : Cofibration f) (hg : Cofibration g)
    (hf' : Cofibration f') (hg' : Cofibration g')
    (hz : WeakEquivalence z) (hl' : WeakEquivalence l) (hr' : WeakEquivalence r) :
    WeakEquivalence (pushout.map f g f' g' l r z hl hr) := by
  let φ : span f g ⟶ span f' g' := spanHomMk z l r hl.symm hr.symm
  have hmap : (colim : (WalkingSpan ⥤ C) ⥤ C).map φ =
      pushout.map f g f' g' l r z hl hr := by
    apply pushout.hom_ext <;> simp [φ]
  rw [← hmap]
  exact weakEquivalence_colim_map φ hA hB hD hA' hB' hD' hf hg hf' hg' hz hl' hr'

end HomotopicalAlgebra.Projective
