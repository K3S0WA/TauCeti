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


/-- The outer-prefix inclusion at a block bottom. -/
@[expose, implicit_reducible]
def outerPrefix {j : J} : Set.Iio j → Set.Iio (⟨j, ⊥⟩ : RawIndex K) :=
  fun i ↦ ⟨⟨i.val, ⊥⟩, PSigma.Lex.left _ _ i.property⟩

omit [SuccOrder J] [OrderBot J] [WellFoundedLT J] [(j : J) → SuccOrder (K j)]
  [∀ (j : J), WellFoundedLT (K j)] in
/-- Computation of the outer-prefix inclusion. -/
@[simp] lemma outerPrefix_apply {j : J} (i : Set.Iio j) :
    (outerPrefix (K := K) i).val = (⟨i.val, ⊥⟩ : RawIndex K) := rfl

omit [SuccOrder J] [OrderBot J] [WellFoundedLT J] [(j : J) → SuccOrder (K j)]
  [∀ (j : J), WellFoundedLT (K j)] in
/-- The outer-prefix inclusion is monotone. -/
lemma monotone_outerPrefix {j : J} : Monotone (outerPrefix (K := K) (j := j)) := by
  rintro ⟨i, hi⟩ ⟨l, hl⟩ hil
  change i ≤ l at hil
  rcases lt_or_eq_of_le hil with h | rfl
  · exact PSigma.Lex.left _ _ h
  · exact PSigma.Lex.right _ le_rfl

omit [OrderBot J] [WellFoundedLT J] [(j : J) → SuccOrder (K j)]
  [∀ (j : J), WellFoundedLT (K j)] in
/-- At an outer limit, the outer-prefix inclusion is final. -/
theorem final_outerPrefix {j : J} (hj : Order.IsSuccLimit j) :
    (monotone_outerPrefix (K := K) (j := j)).functor.Final := by
  rw [Monotone.final_functor_iff]
  rintro ⟨⟨i, k⟩, hik⟩
  rcases PSigma.lex_iff.1 hik with hij | ⟨w, hk⟩
  · exact ⟨⟨Order.succ i, hj.succ_lt hij⟩,
    PSigma.Lex.left _ _ (Order.lt_succ_of_not_isMax hij.not_isMax)⟩
  · change i = j at w
    subst i
    exact (not_lt_bot hk).elim

/-- The outer and raw prefix diagrams at a block bottom are naturally isomorphic. -/
def outerPrefixIso {j : J} :
    (Set.principalSegIio j).monotone.functor ⋙ H.F ≅
      (monotone_outerPrefix (K := K) (j := j)).functor ⋙
        (Set.principalSegIio (⟨j, ⊥⟩ : RawIndex K)).monotone.functor ⋙ functor H K c :=
  NatIso.ofComponents (fun i ↦ (c i.val).isoBot.symm) (by
    rintro ⟨i, hi⟩ ⟨l, hl⟩ φ
    by_cases e : i = l
    · subst l
      simp only [Functor.comp_obj, Set.principalSegIio_apply,
        outerPrefix_apply, Functor.comp_map, Iso.symm_hom, Monotone.functor, functor, map_same,
        homOfLE_refl, Functor.map_id, Category.id_comp]
      change (c i).isoBot.inv = (c i).isoBot.inv ≫ 𝟙 ((c i).F.obj ⊥)
      simp only [Category.comp_id]
    · have hil : i < l := lt_of_le_of_ne (leOfHom φ) e
      have hmap : H.F.map (homOfLE (leOfHom φ) : i ⟶ l) =
          H.F.map (homOfLE (Order.le_succ i) : i ⟶ Order.succ i) ≫
            H.F.map (homOfLE (Order.succ_le_of_lt hil) : (Order.succ i : J) ⟶ l) := by
        rw [← H.F.map_comp]
        congr 1
      simp only [Functor.comp_obj, Set.principalSegIio_apply,
        outerPrefix_apply, Functor.comp_map, Iso.symm_hom, Monotone.functor, functor, map_of_lt H K c hil,
        homOfLE_refl, Functor.map_id, Category.comp_id]
      change _ = (c i).isoBot.inv ≫ (c i).incl.app ⊥ ≫ _
      rw [(c i).fac_assoc, hmap]
      simp only [Category.assoc])

/-- At an outer limit, the raw cocone at the block bottom is a colimit cocone. -/
def isColimit_outerPrefix {j : J} (hj : Order.IsSuccLimit j) :
    IsColimit ((Set.principalSegIio (⟨j, ⊥⟩ : RawIndex K)).cocone (functor H K c)) := by
  let _ := final_outerPrefix (K := K) hj
  apply (Functor.Final.isColimitWhiskerEquiv
    (monotone_outerPrefix (K := K) (j := j)).functor _).toFun
  refine (IsColimit.precomposeHomEquiv (outerPrefixIso H K c) _).toFun
    (IsColimit.ofIsoColimit (H.F.isColimitOfIsWellOrderContinuous j hj)
      (Cocone.ext (c j).isoBot.symm (fun i ↦ ?_)))
  rcases i with ⟨i, hi⟩
  have hmap : H.F.map (homOfLE hi.le : i ⟶ j) =
      H.F.map (homOfLE (Order.le_succ i) : i ⟶ Order.succ i) ≫
        H.F.map (homOfLE (Order.succ_le_of_lt hi) : (Order.succ i : J) ⟶ j) := by
    rw [← H.F.map_comp]
    congr 1
  simp only [Functor.comp_obj, Set.principalSegIio_apply,
    Cocone.precompose_obj_pt, Cocone.whisker_pt, PrincipalSeg.cocone_pt, Set.principalSegIio_top,
    PrincipalSeg.cocone_ι_app, Iso.symm_hom, Cocone.precompose_obj_ι, Cocone.whisker_ι,
    NatTrans.comp_app, outerPrefix_apply, Functor.const_obj_obj, Functor.whiskerLeft_app,
    outerPrefixIso, NatIso.ofComponents, Monotone.functor, functor, map_of_lt H K c hi,
    homOfLE_refl, Functor.map_id, Category.comp_id]
  change _ = (c i).isoBot.inv ≫ (c i).incl.app ⊥ ≫ _
  rw [(c i).fac_assoc, hmap]
  simp only [Category.assoc]


/-- The preceding block is a prefix of the bottom of its successor block. -/
@[expose, implicit_reducible]
def blockPrefix {i : J} (hi : ¬IsMax i) : K i → Set.Iio (⟨Order.succ i, ⊥⟩ : RawIndex K) :=
  fun k ↦ ⟨⟨i, k⟩, PSigma.Lex.left _ _ (Order.lt_succ_of_not_isMax hi)⟩

omit [OrderBot J] [WellFoundedLT J] [(j : J) → SuccOrder (K j)]
  [∀ (j : J), WellFoundedLT (K j)] in
/-- Computation of the preceding-block inclusion. -/
@[simp] lemma blockPrefix_apply {i : J} (hi : ¬IsMax i) (k : K i) :
    (blockPrefix (K := K) hi k).val = (⟨i, k⟩ : RawIndex K) := rfl

omit [OrderBot J] [WellFoundedLT J] [(j : J) → SuccOrder (K j)]
  [∀ (j : J), WellFoundedLT (K j)] in
/-- The preceding-block inclusion is monotone. -/
lemma monotone_blockPrefix {i : J} (hi : ¬IsMax i) :
    Monotone (blockPrefix (K := K) hi) := by
  intro k l hkl
  exact PSigma.Lex.right _ hkl

omit [OrderBot J] [WellFoundedLT J] [(j : J) → SuccOrder (K j)]
  [∀ (j : J), WellFoundedLT (K j)] in
/-- The preceding block is final in the prefix of its successor bottom. -/
theorem final_blockPrefix {i : J} (hi : ¬IsMax i) :
    (monotone_blockPrefix (K := K) hi).functor.Final := by
  rw [Monotone.final_functor_iff]
  rintro ⟨⟨j, k⟩, hjk⟩
  rcases PSigma.lex_iff.1 hjk with hj | ⟨w, hk⟩
  · by_cases e : j = i
    · subst j
      exact ⟨k, le_rfl⟩
    · have hji : j < i := lt_of_le_of_ne (Order.le_of_lt_succ hj) e
      exact ⟨⊥, PSigma.Lex.left _ _ hji⟩
  · change j = Order.succ i at w
    subst j
    exact (not_lt_bot hk).elim

/-- The preceding block and the raw prefix of its successor bottom are naturally isomorphic. -/
def blockPrefixIso {i : J} (hi : ¬IsMax i) :
    (c i).F ≅ (monotone_blockPrefix (K := K) hi).functor ⋙
      (Set.principalSegIio (⟨Order.succ i, ⊥⟩ : RawIndex K)).monotone.functor ⋙
        functor H K c :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro k l φ
    simp [blockPrefix, Set.principalSegIio, Monotone.functor, functor, map_same]
    rfl)

/-- The raw cocone at a successor block bottom is a colimit if the previous block has no maximum. -/
def isColimit_blockPrefix {i : J} (hi : ¬IsMax i) :
    IsColimit ((Set.principalSegIio (⟨Order.succ i, ⊥⟩ : RawIndex K)).cocone
      (functor H K c)) := by
  let _ := final_blockPrefix (K := K) hi
  apply (Functor.Final.isColimitWhiskerEquiv (monotone_blockPrefix (K := K) hi).functor _).toFun
  refine (IsColimit.precomposeHomEquiv (blockPrefixIso H K c hi) _).toFun
    (IsColimit.ofIsoColimit (c i).isColimit
      (Cocone.ext (c (Order.succ i)).isoBot.symm (fun k ↦ ?_)))
  simp only [Cocone.precompose_obj_pt, Cocone.whisker_pt, PrincipalSeg.cocone_pt,
    Set.principalSegIio_top, Iso.symm_hom, Cocone.precompose_obj_ι, Cocone.whisker_ι,
    NatTrans.comp_app, Functor.comp_obj, Set.principalSegIio_apply,
    blockPrefix_apply, Functor.const_obj_obj, Functor.whiskerLeft_app, PrincipalSeg.cocone_ι_app,
    blockPrefixIso, NatIso.ofComponents, Monotone.functor, functor,
    map_of_lt H K c (Order.lt_succ_of_not_isMax hi), homOfLE_refl, Functor.map_id,
    Iso.refl_hom, Category.id_comp, Category.comp_id]


omit [SuccOrder J] [OrderBot J] [WellFoundedLT J] [(j : J) → SuccOrder (K j)]
  [∀ (j : J), WellFoundedLT (K j)] in
/-- A non-bottom inner stage at a raw limit is itself a limit. -/
lemma isSuccLimit_snd_of_raw_limit {j : J} {k : K j} (hk : k ≠ ⊥)
    (hm : Order.IsSuccLimit (⟨j, k⟩ : RawIndex K)) : Order.IsSuccLimit k := by
  refine ⟨fun h ↦ hk h.eq_bot, ?_⟩
  intro l hl
  apply hm.isSuccPrelimit (⟨j, l⟩ : RawIndex K)
  constructor
  · exact PSigma.Lex.right _ hl.lt
  · rintro ⟨i, n⟩ hql hlp
    rcases PSigma.lex_iff.1 hlp with hij | ⟨w, hn⟩
    · rcases PSigma.lex_iff.1 hql with hji | ⟨e, _⟩
      · exact (not_lt_of_ge hji.le) hij
      · change j = i at e
        subst i
        exact (lt_irrefl j hij).elim
    · change i = j at w
      subst i
      change n < k at hn
      rcases PSigma.lex_iff.1 hql with hjj | ⟨_, hln⟩
      · exact (lt_irrefl j hjj).elim
      · change l < n at hln
        exact hl.2 hln hn

/-- The raw concatenation of well-order-continuous diagrams is well-order continuous. -/
noncomputable instance rawIsWellOrderContinuous : (functor H K c).IsWellOrderContinuous where
  nonempty_isColimit := by
    rintro ⟨j, k⟩ hm
    by_cases hk : k = ⊥
    · subst k
      have hj : j ≠ ⊥ := by
        intro hj
        subst j
        apply hm.not_isMin
        change IsMin (⊥ : RawIndex K)
        exact isMin_bot
      by_cases hjlim : Order.IsSuccLimit j
      · exact ⟨isColimit_outerPrefix H K c hjlim⟩
      · have hjpre : ¬Order.IsSuccPrelimit j := by
          rcases Order.not_isSuccLimit_iff.1 hjlim with hmin | h
          · exact (hj hmin.eq_bot).elim
          · exact h
        obtain ⟨i, hi, rfl⟩ := Order.not_isSuccPrelimit_iff_succ_eq.1 hjpre
        by_cases hmax : ∃ m : K i, IsMax m
        · obtain ⟨m, hmax⟩ := hmax
          have hnr : ¬Retain K (⟨Order.succ i, ⊥⟩ : RawIndex K) :=
            (not_retain_iff K).2 ⟨rfl, hj, i, hi, rfl, m, hmax⟩
          obtain ⟨q, hcov, _⟩ := exists_covBy_of_not_retain H K c hnr
          exact (hm.isSuccPrelimit q hcov).elim
        · exact ⟨isColimit_blockPrefix H K c hi⟩
    · exact ⟨isColimit_innerPrefix H K c (isSuccLimit_snd_of_raw_limit (K := K) hk hm)⟩

end

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.Concatenation
