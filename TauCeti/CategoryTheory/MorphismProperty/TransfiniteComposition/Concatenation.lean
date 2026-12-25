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
@[expose, implicit_reducible]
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

/-- Across two blocks, concatenation passes through the outer diagram and the target bottom
isomorphism of the second block. -/
lemma map_of_lt {i j : J} (hij : i < j) {k : K i} {l : K j}
    (φ : (⟨i, k⟩ : RawIndex K) ⟶ ⟨j, l⟩) :
    map H K c φ = (c i).incl.app k ≫ H.F.map (homOfLE (Order.succ_le_of_lt hij)) ≫
      (c j).isoBot.inv ≫ (c j).F.map (homOfLE bot_le) := by
  simp [map, ne_of_lt hij]

/-- The raw concatenated functor on the full lexicographic index. -/
@[expose, implicit_reducible]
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


/-- The outer successor functor used to assemble the inner colimits. -/
@[implicit_reducible]
def successorFunctor : J ⥤ J := Order.succ_mono.functor

/-- The successor functor on a well-order is final. -/
instance successorFunctor_final : (successorFunctor (J := J)).Final := by
  change (Order.succ_mono.functor).Final
  rw [Monotone.final_functor_iff Order.succ_mono]
  exact fun j ↦ ⟨j, Order.le_succ j⟩

/-- The successor-reindexed outer cocone is a colimit cocone. -/
@[implicit_reducible]
def outerIsColimit : IsColimit (Cocone.mk Y
    (Functor.whiskerLeft (successorFunctor (J := J)) H.incl)) :=
  (Functor.Final.isColimitWhiskerEquiv (successorFunctor (J := J))
    (Cocone.mk Y H.incl)).invFun H.isColimit

/-- The cocone induced on one inner presentation by a cocone on the raw concatenation. -/
@[implicit_reducible]
def fiberCocone (s : Cocone (functor H K c)) (j : J) : Cocone (c j).F where
  pt := s.pt
  ι :=
    { app k := s.ι.app ⟨j, k⟩
      naturality k l φ := by
        rw [Subsingleton.elim φ (homOfLE (leOfHom φ))]
        simpa [functor, obj, map, Functor.const_obj_map, Category.comp_id] using
          s.ι.naturality (homOfLE (show (⟨j, k⟩ : RawIndex K) ≤ ⟨j, l⟩ from
            PSigma.Lex.right _ (leOfHom φ))) }

/-- The cocone on successor stages formed by descending through all inner colimits. -/
@[implicit_reducible]
def outerCocone (s : Cocone (functor H K c)) :
    Cocone (successorFunctor (J := J) ⋙ H.F) where
  pt := s.pt
  ι :=
    { app j := (c j).isColimit.desc (fiberCocone H K c s j)
      naturality i j u := by
        apply (c i).isColimit.hom_ext
        intro k
        by_cases e : i = j
        · subst j
          rw [Subsingleton.elim u (𝟙 i)]
          simp [fiberCocone, successorFunctor]
        · have hij : i < j := lt_of_le_of_ne (leOfHom u) e
          have hs := s.ι.naturality (homOfLE (show (⟨i, k⟩ : RawIndex K) ≤ ⟨j, ⊥⟩ from
            PSigma.Lex.left _ _ hij))
          have hi : (c i).incl.app k ≫ (c i).isColimit.desc (fiberCocone H K c s i) =
              s.ι.app ⟨i, k⟩ := (c i).isColimit.fac (fiberCocone H K c s i) k
          have hj : (c j).incl.app ⊥ ≫ (c j).isColimit.desc (fiberCocone H K c s j) =
              s.ι.app ⟨j, ⊥⟩ := (c j).isColimit.fac (fiberCocone H K c s j) ⊥
          simp only [Functor.const_obj_map] at hs
          rw [← hi, ← hj] at hs
          have hmap : (successorFunctor (J := J) ⋙ H.F).map u =
              H.F.map (homOfLE (Order.succ_le_of_lt hij) : (Order.succ i : J) ⟶ j) ≫
                H.F.map (homOfLE (Order.le_succ j) : j ⟶ Order.succ j) := by
            simp only [Functor.comp_map, successorFunctor]
            rw [← H.F.map_comp]
            congr 1
          rw [hmap]
          rw [Functor.const_obj_map]
          simp [functor, obj, map, ne_of_lt hij, Category.assoc,
            (c j).fac_assoc] at hs
          rw [Category.assoc (H.F.map (homOfLE (Order.succ_le_of_lt hij) :
              (Order.succ i : J) ⟶ j)) (H.F.map (homOfLE (Order.le_succ j) :
              j ⟶ Order.succ j)) ((c j).isColimit.desc (fiberCocone H K c s j))]
          simpa using hs }

/-- The raw concatenated cocone is a colimit, computed first by the inner colimits and then
by the successor-reindexed outer colimit. -/
def isColimit : IsColimit (Cocone.mk Y (incl H K c)) where
  desc s := (outerIsColimit H).desc (outerCocone H K c s)
  fac s := by
    rintro ⟨j, k⟩
    have ho : H.incl.app (Order.succ j) ≫ (outerIsColimit H).desc (outerCocone H K c s) =
        (c j).isColimit.desc (fiberCocone H K c s j) :=
      (outerIsColimit H).fac (outerCocone H K c s) j
    simp only [incl]
    rw [Category.assoc, ho]
    exact (c j).isColimit.fac (fiberCocone H K c s j) k
  uniq s m hm := by
    apply (outerIsColimit H).hom_ext
    intro j
    apply (c j).isColimit.hom_ext
    intro k
    have ho : H.incl.app (Order.succ j) ≫ (outerIsColimit H).desc (outerCocone H K c s) =
        (c j).isColimit.desc (fiberCocone H K c s j) :=
      (outerIsColimit H).fac (outerCocone H K c s) j
    have hi : (c j).incl.app k ≫ (c j).isColimit.desc (fiberCocone H K c s j) =
        s.ι.app ⟨j, k⟩ := (c j).isColimit.fac (fiberCocone H K c s j) k
    change (c j).incl.app k ≫ H.incl.app (Order.succ j) ≫ m =
      (c j).incl.app k ≫ H.incl.app (Order.succ j) ≫
        (outerIsColimit H).desc (outerCocone H K c s)
    rw [ho, hi]
    simpa only [incl, Category.assoc] using hm ⟨j, k⟩


/-- A stage is retained unless it is a bottom immediately after an inner maximal stage. -/
def Retain (p : RawIndex K) : Prop :=
  p.2 ≠ ⊥ ∨ p.1 = ⊥ ∨ ¬∃ (i : J) (_ : ¬IsMax i) (_ : Order.succ i = p.1)
    (m : K i), IsMax m

omit [WellFoundedLT J] [(j : J) → SuccOrder (K j)] [∀ (j : J), WellFoundedLT (K j)] in
/-- Characterization of the redundant bottoms removed by pruning. -/
lemma not_retain_iff {p : RawIndex K} :
    ¬Retain K p ↔ p.2 = ⊥ ∧ p.1 ≠ ⊥ ∧ ∃ (i : J) (_ : ¬IsMax i)
      (_ : Order.succ i = p.1) (m : K i), IsMax m := by
  simp only [Retain, not_or, not_not]

/-- Every omitted bottom is covered by a preceding inner maximal stage, and the raw map from
that stage to the bottom is an isomorphism. -/
lemma exists_covBy_of_not_retain {p : RawIndex K} (hp : ¬Retain K p) :
    ∃ (q : RawIndex K) (h : q ⋖ p), IsIso ((functor H K c).map (homOfLE h.le)) := by
  rcases p with ⟨j, k⟩
  obtain ⟨hk, hj, i, hi, hsucc, m, hm⟩ := (not_retain_iff K).1 hp
  change k = ⊥ at hk
  change j ≠ ⊥ at hj
  change Order.succ i = j at hsucc
  have hij : i < j := by
    rw [← hsucc]
    exact Order.lt_succ_of_not_isMax hi
  have hcov : (⟨i, m⟩ : RawIndex K) ⋖ ⟨j, k⟩ := by
    constructor
    · exact PSigma.Lex.left _ _ hij
    · rintro ⟨l, n⟩ hql hlp
      rcases PSigma.lex_iff.1 hlp with hlj | ⟨w, hn⟩
      · rcases PSigma.lex_iff.1 hql with hil | ⟨e, hmn⟩
        · exact (not_lt_of_ge (hsucc ▸ Order.succ_le_of_lt hil)) hlj
        · change i = l at e
          subst l
          change m < n at hmn
          exact (not_lt_of_ge (hm (le_of_lt hmn))) hmn
      · change l = j at w
        subst l
        change n < k at hn
        rw [hk] at hn
        exact (not_lt_bot hn).elim
  refine ⟨⟨i, m⟩, hcov, ?_⟩
  let hterm : IsTerminal m := IsTerminal.ofUniqueHom
    (fun X ↦ homOfLE (le_total m X |>.elim (fun h ↦ hm h) (fun h ↦ h)))
    (fun _ _ ↦ Subsingleton.elim _ _)
  let _ : IsIso ((c i).incl.app m) :=
    (c i).isColimit.isIso_ι_app_of_isTerminal m hterm
  change IsIso (map H K c (homOfLE hcov.le))
  rw [map_of_lt H K c hij]
  subst j
  subst k
  simp only [Functor.const_obj_obj, homOfLE_refl, Functor.map_id, Category.comp_id,
    Category.id_comp, isIso_comp_left_iff]
  infer_instance

end

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.Concatenation
