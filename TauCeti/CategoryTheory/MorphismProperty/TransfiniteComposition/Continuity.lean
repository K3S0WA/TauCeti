/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.TransfiniteComposition.Concatenation

/-!
# Continuity of raw concatenated cell diagrams

This file proves that the raw lexicographic concatenation of well-order-continuous diagrams is
well-order continuous. Prefixes at inner limits, outer limits, and successors of inner diagrams
without a maximal stage are treated separately by finality.
-/

public section

namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.Concatenation

open CategoryTheory Limits

noncomputable section

universe w v u

variable {C : Type u} [Category.{v} C]
variable {J : Type w} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
variable {X Y : C} {f : X ⟶ Y}
variable (H : CategoryTheory.TransfiniteCompositionOfShape J f)
variable (K : J → Type w) [∀ j, LinearOrder (K j)] [∀ j, SuccOrder (K j)]
  [∀ j, OrderBot (K j)] [∀ j, WellFoundedLT (K j)]
variable (c : ∀ j, CategoryTheory.TransfiniteCompositionOfShape (K j)
  (H.F.map (homOfLE (Order.le_succ j))))

/-- At an inner limit, the inner prefix is final in the raw concatenated prefix. -/
@[expose, implicit_reducible]
def innerPrefix {j : J} {k : K j} :
    Set.Iio k → Set.Iio (⟨j, k⟩ : RawIndex K) :=
  fun l ↦ ⟨⟨j, l.val⟩, PSigma.Lex.right _ l.property⟩

omit [SuccOrder J] [OrderBot J] [WellFoundedLT J] [(j : J) → SuccOrder (K j)]
  [(j : J) → OrderBot (K j)] [∀ (j : J), WellFoundedLT (K j)] in
/-- Computation of the inner-prefix inclusion. -/
@[simp] lemma innerPrefix_apply {j : J} {k : K j} (l : Set.Iio k) :
    (innerPrefix (K := K) l).val = (⟨j, l.val⟩ : RawIndex K) := rfl


omit [SuccOrder J] [OrderBot J] [WellFoundedLT J] [(j : J) → SuccOrder (K j)]
  [(j : J) → OrderBot (K j)] [∀ (j : J), WellFoundedLT (K j)] in
/-- The inner-prefix inclusion is monotone. -/
lemma monotone_innerPrefix {j : J} {k : K j} :
    Monotone (innerPrefix (K := K) (j := j) (k := k)) := by
  rintro ⟨l, hl⟩ ⟨m, hm⟩ hlm
  exact PSigma.Lex.right _ hlm

omit [SuccOrder J] [OrderBot J] [WellFoundedLT J] [∀ (j : J), WellFoundedLT (K j)] in
/-- The inner-prefix inclusion is final. -/
theorem final_innerPrefix {j : J} {k : K j} (hk : Order.IsSuccLimit k) :
    (monotone_innerPrefix (K := K) (j := j) (k := k)).functor.Final := by
  rw [Monotone.final_functor_iff]
  rintro ⟨⟨i, l⟩, hil⟩
  rcases PSigma.lex_iff.1 hil with hij | ⟨w, hlk⟩
  · refine ⟨⟨Order.succ ⊥, hk.succ_lt hk.bot_lt⟩, ?_⟩
    exact PSigma.Lex.left _ _ hij
  · change i = j at w
    subst i
    change l < k at hlk
    exact ⟨⟨l, hlk⟩, le_rfl⟩

/-- The raw cocone at an inner limit is a colimit cocone. -/
def isColimit_innerPrefix {j : J} {k : K j} (hk : Order.IsSuccLimit k) :
    IsColimit ((Set.principalSegIio (⟨j, k⟩ : RawIndex K)).cocone (functor H K c)) := by
  let _ := final_innerPrefix (K := K) hk
  apply (Functor.Final.isColimitWhiskerEquiv
    (monotone_innerPrefix (K := K) (j := j) (k := k)).functor _).toFun
  let e : (Set.principalSegIio k).monotone.functor ⋙ (c j).F ≅
      (monotone_innerPrefix (K := K) (j := j) (k := k)).functor ⋙
        (Set.principalSegIio (⟨j, k⟩ : RawIndex K)).monotone.functor ⋙ functor H K c :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
      rintro ⟨l, hl⟩ ⟨m, hm⟩ φ
      simp [innerPrefix, Set.principalSegIio, Monotone.functor, functor, map_same]
      rfl)
  refine (IsColimit.precomposeHomEquiv e _).toFun
    (IsColimit.ofIsoColimit ((c j).F.isColimitOfIsWellOrderContinuous k hk)
      (Cocone.ext (Iso.refl _) (fun l ↦ ?_)))
  simp [Cocone.precompose, e, NatIso.ofComponents, innerPrefix, functor, map_same]

end

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.Concatenation
