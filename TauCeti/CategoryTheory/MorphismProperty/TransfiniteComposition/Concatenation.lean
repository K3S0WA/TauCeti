/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.TransfiniteComposition
public import Mathlib.Order.PSigma

/-!
# Concatenation of transfinite cell presentations

This file constructs an explicit lexicographic concatenation of compatible transfinite cell
presentations. The raw index contains every stage of every inner presentation. Its successor
steps between blocks are isomorphisms. The final construction removes precisely those redundant
initial stages, using invariance of the cell class under isomorphisms.

No stability of the cell class under transfinite composition is assumed.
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

/-- The raw lexicographic index of a compatible family of presentations. -/
abbrev RawIndex := PSigma K

/-- The lexicographic linear order on the raw index. -/
noncomputable instance rawIndexLinearOrder : LinearOrder (RawIndex K) :=
  inferInstanceAs (LinearOrder (Σₗ' j, K j))

/-- The bottom of the raw lexicographic index. -/
noncomputable instance rawIndexOrderBot : OrderBot (RawIndex K) where
  bot := ⟨⊥, ⊥⟩
  bot_le := by
    rintro ⟨i, k⟩
    obtain rfl | hi := eq_bot_or_bot_lt i
    · exact PSigma.Lex.right _ bot_le
    · exact PSigma.Lex.left _ _ hi

/-- Well-foundedness of the raw lexicographic index. -/
noncomputable instance rawIndexWellFoundedLT : WellFoundedLT (RawIndex K) :=
  WellFounded.psigma_lex wellFounded_lt (fun _ ↦ wellFounded_lt)

omit [SuccOrder J] [WellFoundedLT J] [(j : J) → SuccOrder (K j)]
  [∀ (j : J), WellFoundedLT (K j)] in
/-- The raw bottom is the pair of inner and outer bottoms. -/
lemma rawIndex_bot : (⊥ : RawIndex K) = ⟨⊥, ⊥⟩ := rfl

/-- The canonical successor structure on the raw well-ordered index. -/
noncomputable instance rawIndexSuccOrder : SuccOrder (RawIndex K) :=
  SuccOrder.ofLinearWellFoundedLT _

variable (c : ∀ j, CategoryTheory.TransfiniteCompositionOfShape (K j)
  (H.F.map (homOfLE (Order.le_succ j))))

/-- The object of the raw concatenated diagram at an inner stage. -/
@[expose]
def obj : RawIndex K → C
  | ⟨j, k⟩ => (c j).F.obj k

/-- The map of the raw concatenated diagram between two stages. -/
@[expose]
def map {p q : RawIndex K} (φ : p ⟶ q) : obj H K c p ⟶ obj H K c q := by
  rcases p with ⟨i, k⟩
  rcases q with ⟨j, l⟩
  by_cases e : i = j
  · subst j
    have hkl : k ≤ l := by
      rcases PSigma.lex_iff.1 (leOfHom φ) with h | ⟨_, h⟩
      · exact (lt_irrefl _ h).elim
      · exact h
    exact (c i).F.map (homOfLE hkl)
  · have hij : i < j := by
      rcases PSigma.lex_iff.1 (leOfHom φ) with h | ⟨e', _⟩
      · exact h
      · exact (e e').elim
    exact (c i).incl.app k ≫ H.F.map (homOfLE (Order.succ_le_of_lt hij)) ≫
      (c j).isoBot.inv ≫ (c j).F.map (homOfLE bot_le)

/-- Within one block, concatenation computes to the inner diagram map. -/
lemma map_same {i : J} {k l : K i} (φ : (⟨i, k⟩ : RawIndex K) ⟶ ⟨i, l⟩) :
    map H K c φ = (c i).F.map (homOfLE (by
      rcases PSigma.lex_iff.1 (leOfHom φ) with h | ⟨_, h⟩
      · exact (lt_irrefl _ h).elim
      · exact h : k ≤ l)) := by
  simp [map]
  congr 1

/-- Across two blocks, concatenation passes through the outer diagram and the target bottom
isomorphism of the second block. -/
lemma map_of_lt {i j : J} (hij : i < j) {k : K i} {l : K j}
    (φ : (⟨i, k⟩ : RawIndex K) ⟶ ⟨j, l⟩) :
    map H K c φ = (c i).incl.app k ≫ H.F.map (homOfLE (Order.succ_le_of_lt hij)) ≫
      (c j).isoBot.inv ≫ (c j).F.map (homOfLE bot_le) := by
  simp [map, ne_of_lt hij]
  congr 1

/-- The raw concatenated functor on the full lexicographic index. -/
@[expose]
def functor : RawIndex K ⥤ C where
  obj := obj H K c
  map := map H K c
  map_id := by
    rintro ⟨i, k⟩
    simp [map, obj]
  map_comp := by
    rintro ⟨i, k⟩ ⟨j, l⟩ ⟨m, n⟩ φ ψ
    by_cases eij : i = j
    · subst j
      by_cases eim : i = m
      · subst m
        simp [map, obj, ← Functor.map_comp]
      · have him : i < m := by
          rcases PSigma.lex_iff.1 (leOfHom ψ) with h | ⟨e, _⟩
          · exact h
          · exact (eim e).elim
        simp [map, obj, ne_of_lt him]
    · have hij : i < j := by
        rcases PSigma.lex_iff.1 (leOfHom φ) with h | ⟨e, _⟩
        · exact h
        · exact (eij e).elim
      by_cases ejm : j = m
      · subst m
        simp [map, obj, ne_of_lt hij, Category.assoc, ← (c j).F.map_comp]
      · have hjm : j < m := by
          rcases PSigma.lex_iff.1 (leOfHom ψ) with h | ⟨e, _⟩
          · exact h
          · exact (ejm e).elim
        have him : i < m := hij.trans hjm
        have hmap : H.F.map (homOfLE (Order.succ_le_of_lt him) :
            (Order.succ i : J) ⟶ m) =
            H.F.map (homOfLE (Order.succ_le_of_lt hij) : (Order.succ i : J) ⟶ j) ≫
              H.F.map (homOfLE (Order.le_succ j) : j ⟶ Order.succ j) ≫
              H.F.map (homOfLE (Order.succ_le_of_lt hjm) : (Order.succ j : J) ⟶ m) := by
          rw [← H.F.map_comp, ← H.F.map_comp]
          congr 1
        simp [map, obj, ne_of_lt hij, ne_of_lt hjm, ne_of_lt him, Category.assoc, hmap]

/-- The cocone inclusion of the raw concatenation into the outer target. -/
@[expose]
def incl : functor H K c ⟶ (Functor.const (RawIndex K)).obj Y where
  app
    | ⟨j, k⟩ => (c j).incl.app k ≫ H.incl.app (Order.succ j)
  naturality := by
    rintro ⟨i, k⟩ ⟨j, l⟩ φ
    by_cases e : i = j
    · subst j
      simp [functor, map, obj, Functor.const_obj_map, Category.comp_id]
    · have hij : i < j := by
        rcases PSigma.lex_iff.1 (leOfHom φ) with h | ⟨e', _⟩
        · exact h
        · exact (e e').elim
      simp [functor, map, obj, ne_of_lt hij, Functor.const_obj_map, Category.comp_id]

/-- The bottom isomorphism of the raw concatenation. -/
@[expose]
def isoBot : (functor H K c).obj ⊥ ≅ X :=
  (c ⊥).isoBot ≪≫ H.isoBot

/-- The raw cocone inclusion is compatible with the bottom isomorphisms and the outer arrow. -/
lemma fac : (isoBot H K c).inv ≫ (incl H K c).app ⊥ = f := by
  simp only [isoBot, incl, functor, obj, rawIndex_bot K, Iso.trans]
  simp only [Category.assoc]
  rw [← Category.assoc (c ⊥).isoBot.inv ((c ⊥).incl.app ⊥)
    (H.incl.app (Order.succ ⊥))]
  rw [(c ⊥).fac]
  rw [H.incl.naturality]
  simp

end

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.Concatenation
