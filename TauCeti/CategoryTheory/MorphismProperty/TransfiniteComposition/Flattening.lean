/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.TransfiniteComposition.Continuity

/-!
# Flattening iterated transfinite compositions

Essential stages remove zero-cell blocks from a raw concatenation without creating isomorphism
successors or discontinuous limit stages.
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

/-- A stage is essential unless it is a non-global bottom without cofinal non-bottom stages. -/
@[expose]
def Essential (p : RawIndex K) : Prop :=
  p.2 ≠ ⊥ ∨ p = ⊥ ∨ ∀ q < p, ∃ r, q < r ∧ r < p ∧ r.2 ≠ ⊥

/-- The well-ordered index of essential stages. -/
abbrev Index := Subtype (Essential K)

omit [SuccOrder J] [WellFoundedLT J] [(j : J) → SuccOrder (K j)]
  [∀ (j : J), WellFoundedLT (K j)] in
/-- The global bottom is essential. -/
lemma essential_bot : Essential K ⊥ := Or.inr (Or.inl rfl)

omit [SuccOrder J] [WellFoundedLT J] [(j : J) → SuccOrder (K j)]
  [∀ (j : J), WellFoundedLT (K j)] in
/-- Non-bottom stages are essential. -/
lemma essential_of_ne_bot {p : RawIndex K} (hp : p.2 ≠ ⊥) : Essential K p := Or.inl hp

omit [SuccOrder J] [WellFoundedLT J] [(j : J) → SuccOrder (K j)]
  [∀ (j : J), WellFoundedLT (K j)] in
/-- A bottom with cofinal non-bottom predecessors is essential. -/
lemma essential_of_cofinal {p : RawIndex K}
    (hp : ∀ q < p, ∃ r, q < r ∧ r < p ∧ r.2 ≠ ⊥) : Essential K p := Or.inr (Or.inr hp)

@[implicit_reducible]
noncomputable instance indexOrderBot : OrderBot (Index K) where
  bot := ⟨⊥, essential_bot K⟩
  bot_le := by
    rintro ⟨p, hp⟩
    change (⊥ : RawIndex K) ≤ p
    exact bot_le

omit [SuccOrder J] [WellFoundedLT J] [(j : J) → SuccOrder (K j)]
  [∀ (j : J), WellFoundedLT (K j)] in
@[simp] lemma index_bot : (⊥ : Index K).val = (⊥ : RawIndex K) := rfl

@[implicit_reducible]
noncomputable instance indexSuccOrder : SuccOrder (Index K) :=
  SuccOrder.ofLinearWellFoundedLT _

variable (c : ∀ j, CategoryTheory.TransfiniteCompositionOfShape (K j)
  (H.F.map (homOfLE (Order.le_succ j))))

/-- The diagram on essential stages. -/
@[expose, implicit_reducible]
def functorIndex : Index K ⥤ C := (Subtype.val_monotone _).functor ⋙ functor H K c

/-- The inclusion from the essential stages to the outer target. -/
@[expose]
def inclIndex : functorIndex H K c ⟶ (Functor.const (Index K)).obj Y :=
  Functor.whiskerLeft (Subtype.val_monotone _).functor (incl H K c)

/-- The bottom isomorphism of the essential diagram. -/
@[expose]
def isoBotIndex : (functorIndex H K c).obj ⊥ ≅ X := isoBot H K c

/-- Computation of the essential bottom arrow. -/
lemma facIndex : (isoBotIndex H K c).inv ≫ (inclIndex H K c).app ⊥ = f := fac H K c

/-- The essential diagram computes through the raw diagram. -/
@[simp] lemma functorIndex_map {p q : Index K} (φ : p ⟶ q) :
    (functorIndex H K c).map φ = (functor H K c).map (homOfLE (leOfHom φ)) := rfl

/-- The essential inclusion computes through the raw inclusion. -/
@[simp] lemma inclIndex_app (p : Index K) :
    (inclIndex H K c).app p = (incl H K c).app p.val := rfl

omit [SuccOrder J] [WellFoundedLT J] [(j : J) → SuccOrder (K j)]
  [∀ (j : J), WellFoundedLT (K j)] in
/-- An essential stage strictly above a raw stage supplies a non-bottom stage between them. -/
lemma exists_nonbot_of_index {q : Index K} {a : RawIndex K} (ha : a < q.val) :
    ∃ n, a < n ∧ n ≤ q.val ∧ n.2 ≠ ⊥ := by
  rcases q.property with hq | hq | hq
  · exact ⟨q.val, ha, le_rfl, hq⟩
  · rw [hq] at ha
    exact (not_lt_bot ha).elim
  · obtain ⟨n, han, hnq, hn⟩ := hq a ha
    exact ⟨n, han, hnq.le, hn⟩

omit [SuccOrder J] [(j : J) → SuccOrder (K j)] in
/-- Below a retained limit, every raw stage has a retained stage above it. -/
theorem exists_index_above {m : Index K} (hm : Order.IsSuccLimit m) {r : RawIndex K}
    (hr : r < m.val) : ∃ q : Index K, r ≤ q.val ∧ q < m := by
  by_contra! h
  induction r using WellFoundedLT.induction with
  | ind r ih =>
    by_cases hre : Essential K r
    · exact (not_le_of_gt hr) (h ⟨r, hre⟩ le_rfl)
    · apply hre
      apply essential_of_cofinal
      intro a har
      by_cases hq : ∃ q : Index K, a ≤ q.val ∧ q < m
      · obtain ⟨q, haq, hqm⟩ := hq
        have hqr : q.val < r := by
          have hle : q.val ≤ r := le_of_not_gt (fun hqr ↦ (not_le_of_gt hqm) (h q hqr.le))
          exact lt_of_le_of_ne hle (fun hqr ↦ hre (hqr ▸ q.property))
        by_cases ha : a = q.val
        · let sq : Index K := Order.succ q
          have hsqm : sq < m := hm.succ_lt hqm
          have hsr : sq.val < r := by
            have hle : sq.val ≤ r := le_of_not_gt (fun hsr ↦ (not_le_of_gt hsqm) (h sq hsr.le))
            exact lt_of_le_of_ne hle (fun hsr ↦ hre (hsr ▸ sq.property))
          obtain ⟨n, hqn, hns, hn⟩ := exists_nonbot_of_index K (q := sq)
            (a := q.val) (Order.lt_succ_of_not_isMax hqm.not_isMax)
          exact ⟨n, ha.symm ▸ hqn, hns.trans_lt hsr, hn⟩
        · obtain ⟨n, han, hnq, hn⟩ := exists_nonbot_of_index K (q := q)
            (lt_of_le_of_ne haq ha)
          exact ⟨n, han, hnq.trans_lt hqr, hn⟩
      · exact (ih a har (har.trans hr) (fun q haq ↦
          le_of_not_gt (fun hqm ↦ hq ⟨q, haq, hqm⟩))).elim

omit [SuccOrder J] [(j : J) → SuccOrder (K j)] in
/-- A limit in the essential index is also a limit in the raw index. -/
lemma isSuccLimit_val_of_index {m : Index K} (hm : Order.IsSuccLimit m) :
    Order.IsSuccLimit m.val := by
  refine ⟨fun hmin ↦ hm.not_isMin (fun q hq ↦ hmin hq), ?_⟩
  intro r hr
  obtain ⟨q, hrq, hqm⟩ := exists_index_above K hm hr.lt
  have hqr : q.val = r := le_antisymm (hr.le_of_lt hqm) hrq
  apply hm.isSuccPrelimit q
  refine ⟨hqm, ?_⟩
  intro t hqt htm
  exact hr.2 (hqr ▸ hqt) htm

/-- The inclusion of an essential prefix into the corresponding raw prefix. -/
@[expose, implicit_reducible]
def indexPrefix (m : Index K) : Set.Iio m → Set.Iio m.val :=
  fun q ↦ ⟨q.val, q.property⟩

omit [SuccOrder J] [WellFoundedLT J] [(j : J) → SuccOrder (K j)]
  [∀ (j : J), WellFoundedLT (K j)] in
/-- Computation of the essential-prefix inclusion. -/
@[simp] lemma indexPrefix_apply {m : Index K} (q : Set.Iio m) :
    (indexPrefix K m q).val = q.val.val := rfl

omit [SuccOrder J] [WellFoundedLT J] [(j : J) → SuccOrder (K j)]
  [∀ (j : J), WellFoundedLT (K j)] in
/-- The essential-prefix inclusion is monotone. -/
lemma monotone_indexPrefix (m : Index K) : Monotone (indexPrefix K m) :=
  fun _ _ h ↦ h

omit [SuccOrder J] [(j : J) → SuccOrder (K j)] in
/-- The essential prefix is final in the raw prefix at a retained limit. -/
theorem final_indexPrefix {m : Index K} (hm : Order.IsSuccLimit m) :
    (monotone_indexPrefix K m).functor.Final := by
  rw [Monotone.final_functor_iff]
  intro r
  obtain ⟨q, hrq, hqm⟩ := exists_index_above K hm r.property
  exact ⟨⟨q, hqm⟩, hrq⟩

/-- The essential prefix cocone at a retained limit is a colimit cocone. -/
def isColimitIndexPrefix {m : Index K} (hm : Order.IsSuccLimit m) :
    IsColimit ((Set.principalSegIio m).cocone (functorIndex H K c)) := by
  let _ := final_indexPrefix K hm
  have hc := (Functor.Final.isColimitWhiskerEquiv (monotone_indexPrefix K m).functor
    ((Set.principalSegIio m.val).cocone (functor H K c))).invFun
      ((functor H K c).isColimitOfIsWellOrderContinuous m.val
        (isSuccLimit_val_of_index K hm))
  let e : (monotone_indexPrefix K m).functor ⋙
      (Set.principalSegIio m.val).monotone.functor ⋙ functor H K c ≅
        (Set.principalSegIio m).monotone.functor ⋙ functorIndex H K c :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
      intro q t φ
      simp [indexPrefix, Set.principalSegIio, Monotone.functor, functorIndex])
  refine (IsColimit.precomposeHomEquiv e _).toFun
    (IsColimit.ofIsoColimit hc (Cocone.ext (Iso.refl _) (fun q ↦ ?_)))
  simp [Cocone.precompose, e, indexPrefix, Set.principalSegIio, Monotone.functor, functorIndex]

/-- The essential diagram is well-order continuous. -/
noncomputable instance functorIndexIsWellOrderContinuous :
    (functorIndex H K c).IsWellOrderContinuous where
  nonempty_isColimit m hm := ⟨isColimitIndexPrefix H K c (m := m) hm⟩

omit [SuccOrder J] [(j : J) → SuccOrder (K j)] in
/-- An unbounded essential index is cofinal in the raw index. -/
theorem exists_index_above_unbounded (hm : ∀ q : Index K, ¬IsMax q) (r : RawIndex K) :
    ∃ q : Index K, r ≤ q.val := by
  by_contra! h
  induction r using WellFoundedLT.induction with
  | ind r ih =>
    by_cases hre : Essential K r
    · exact (lt_irrefl r) (h ⟨r, hre⟩)
    · apply hre
      apply essential_of_cofinal
      intro a har
      by_cases hq : ∃ q : Index K, a ≤ q.val
      · obtain ⟨q, haq⟩ := hq
        have hqr : q.val < r := by
          have hle : q.val ≤ r := (h q).le
          exact lt_of_le_of_ne hle (fun hqr ↦ hre (hqr ▸ q.property))
        by_cases ha : a = q.val
        · let sq : Index K := Order.succ q
          have hsr : sq.val < r := by
            have hle : sq.val ≤ r := (h sq).le
            exact lt_of_le_of_ne hle (fun hsr ↦ hre (hsr ▸ sq.property))
          obtain ⟨n, hqn, hns, hn⟩ := exists_nonbot_of_index K (q := sq)
            (a := q.val) (Order.lt_succ_of_not_isMax (hm q))
          exact ⟨n, ha.symm ▸ hqn, hns.trans_lt hsr, hn⟩
        · obtain ⟨n, han, hnq, hn⟩ := exists_nonbot_of_index K (q := q)
            (lt_of_le_of_ne haq ha)
          exact ⟨n, han, hnq.trans_lt hqr, hn⟩
      · exact (ih a har (fun q ↦ lt_of_not_ge (fun haq ↦ hq ⟨q, haq⟩))).elim

omit [SuccOrder J] [(j : J) → SuccOrder (K j)] in
/-- The essential inclusion is final when the essential index is unbounded. -/
theorem final_indexVal (hm : ∀ q : Index K, ¬IsMax q) :
    (Subtype.val_monotone (Essential K)).functor.Final := by
  rw [Monotone.final_functor_iff]
  exact exists_index_above_unbounded K hm

/-- The outer target is the colimit of an unbounded essential diagram. -/
def isColimitIndex (hm : ∀ q : Index K, ¬IsMax q) :
    IsColimit (Cocone.mk Y (inclIndex H K c)) := by
  let _ := final_indexVal K hm
  change IsColimit (Cocone.whisker (Subtype.val_monotone (Essential K)).functor
    (Cocone.mk Y (incl H K c)))
  exact (Functor.Final.isColimitWhiskerEquiv (Subtype.val_monotone (Essential K)).functor
    (Cocone.mk Y (incl H K c))).invFun (isColimit H K c)

/-- The plain transfinite presentation on an unbounded essential index. -/
def unboundedPlain (hm : ∀ q : Index K, ¬IsMax q) :
    CategoryTheory.TransfiniteCompositionOfShape (Index K) f where
  F := functorIndex H K c
  isoBot := isoBotIndex H K c
  incl := inclIndex H K c
  isColimit := isColimitIndex H K c hm
  fac := facIndex H K c

omit [SuccOrder J] [WellFoundedLT J] [(j : J) → SuccOrder (K j)]
  [∀ (j : J), WellFoundedLT (K j)] in
/-- A maximal essential stage bounds every essential stage. -/
lemma le_of_maxIndex {p : Index K} (hp : IsMax p) (q : Index K) : q ≤ p :=
  (le_total p q).elim (fun h ↦ hp h) (fun h ↦ h)

/-- The cutoff cocone at a greatest essential stage. -/
@[expose]
def cutoffIncl (p : Index K) (hp : IsMax p) :
    functorIndex H K c ⟶ (Functor.const (Index K)).obj ((functor H K c).obj p.val) where
  app q := (functor H K c).map (homOfLE (show q.val ≤ p.val from le_of_maxIndex (K := K) hp q))
  naturality q t φ := by
    simp only [functorIndex_map, Functor.const_obj_map]
    rw [← (functor H K c).map_comp]
    exact (Category.comp_id _).symm

/-- Computation of a cutoff cocone leg. -/
@[simp] lemma cutoffIncl_app (p : Index K) (hp : IsMax p) (q : Index K) :
    (cutoffIncl H K c p hp).app q = (functor H K c).map
      (homOfLE (show q.val ≤ p.val from le_of_maxIndex (K := K) hp q)) := rfl

/-- The arrow of the cutoff at a greatest essential stage. -/
def cutoffArrow (p : Index K) : X ⟶ (functor H K c).obj p.val :=
  (isoBotIndex H K c).inv ≫ (functor H K c).map (homOfLE (bot_le : (⊥ : RawIndex K) ≤ p.val))

/-- The plain transfinite presentation on a bounded essential index. -/
def boundedPlain (p : Index K) (hp : IsMax p) :
    CategoryTheory.TransfiniteCompositionOfShape (Index K) (cutoffArrow H K c p) where
  F := functorIndex H K c
  isoBot := isoBotIndex H K c
  incl := cutoffIncl H K c p hp
  isColimit := colimitOfDiagramTerminal (IsTerminal.ofUniqueHom
    (fun q ↦ homOfLE (le_of_maxIndex (K := K) hp q)) (fun _ _ ↦ Subsingleton.elim _ _))
    (functorIndex H K c)
  fac := by simp [cutoffIncl, cutoffArrow, isoBotIndex]

include c in
/-- A block with only a bottom presents an isomorphism. -/
lemma isIso_of_forall_eq_bot (j : J) (hj : ∀ k : K j, k = ⊥) :
    IsIso (H.F.map (homOfLE (Order.le_succ j))) := by
  let t : (isomorphisms C).TransfiniteCompositionOfShape (K j)
      (H.F.map (homOfLE (Order.le_succ j))) :=
    { toTransfiniteCompositionOfShape := (c j)
      map_mem k hk := (hk (by
        intro b _
        rw [hj b]
        exact bot_le)).elim }
  exact t.isIso

include c in
/-- An outer interval of zero-cell blocks has an isomorphic transition. -/
lemma isIso_outerMap_of_empty {i j : J} (hij : i < j)
    (hempty : ∀ a, Order.succ i ≤ a → a < j → ∀ k : K a, k = ⊥) :
    IsIso (H.F.map (homOfLE (Order.succ_le_of_lt hij) : (Order.succ i : J) ⟶ j)) := by
  let t := (H.iic j).ici ⟨Order.succ i, Order.succ_le_of_lt hij⟩
  let tiso : (isomorphisms C).TransfiniteCompositionOfShape _ _ :=
    { toTransfiniteCompositionOfShape := t
      map_mem := by
        rintro ⟨⟨a, haj⟩, hai⟩ ha
        have hnm : ¬IsMax (⟨a, haj⟩ : Set.Iic j) := Set.not_isMax_coe _ ha
        have hlt : a < j := lt_of_le_of_ne haj (fun e ↦ hnm (e ▸ isMax_top))
        have hi := isIso_of_forall_eq_bot H K c a (hempty a hai hlt)
        change isomorphisms C _ at hi
        rw [← (isomorphisms C).arrow_mk_mem_toSet_iff] at hi ⊢
        have e₁ : Arrow.mk ((Subtype.val_monotone (· ∈ Set.Ici
            (⟨Order.succ i, Order.succ_le_of_lt hij⟩ : Set.Iic j))).functor.map
            (homOfLE (Order.le_succ (⟨⟨a, haj⟩, hai⟩ :
              Set.Ici (⟨Order.succ i, Order.succ_le_of_lt hij⟩ : Set.Iic j))))) =
            Arrow.mk (homOfLE (Order.le_succ ⟨a, haj⟩)) :=
          Arrow.ext rfl (coe_succ_of_mem (hai.trans (Order.le_succ (⟨a, haj⟩ : Set.Iic j)))) rfl
        replace e₁ := congr_arg (H.iic j).F.mapArrow.obj e₁
        have e₂ : Arrow.mk ((Subtype.val_monotone (· ∈ Set.Iic j)).functor.map
            (homOfLE (Order.le_succ ⟨a, haj⟩))) =
            Arrow.mk (homOfLE (Order.le_succ a)) :=
          Arrow.ext rfl (Set.Iic.coe_succ_of_not_isMax hnm) rfl
        replace e₂ := congr_arg H.F.mapArrow.obj e₂
        dsimp [t, CategoryTheory.TransfiniteCompositionOfShape.ici,
          CategoryTheory.TransfiniteCompositionOfShape.iic]
        convert! hi using 1; convert! e₂ using 1 }
  exact tiso.isIso

include c in
/-- The tail of an outer diagram through zero-cell blocks has an isomorphic inclusion. -/
lemma isIso_outerIncl_of_empty {i : J}
    (hempty : ∀ a, Order.succ i ≤ a → ∀ k : K a, k = ⊥) :
    IsIso (H.incl.app (Order.succ i)) := by
  let t := H.ici (Order.succ i)
  let tiso : (isomorphisms C).TransfiniteCompositionOfShape _ _ :=
    { toTransfiniteCompositionOfShape := t
      map_mem := by
        rintro ⟨a, hai⟩ _
        have hi := isIso_of_forall_eq_bot H K c a (hempty a hai)
        change isomorphisms C _ at hi
        rw [← (isomorphisms C).arrow_mk_mem_toSet_iff] at hi ⊢
        have e : Arrow.mk ((Subtype.val_monotone (· ∈ Set.Ici (Order.succ i))).functor.map
            (homOfLE (Order.le_succ (⟨a, hai⟩ : Set.Ici (Order.succ i))))) =
            Arrow.mk (homOfLE (Order.le_succ a)) :=
          Arrow.ext rfl (coe_succ_of_mem (hai.trans (Order.le_succ _))) rfl
        replace e := congr_arg H.F.mapArrow.obj e
        dsimp [t, CategoryTheory.TransfiniteCompositionOfShape.ici]
        convert! hi using 1 }
  exact tiso.isIso

omit [SuccOrder J] [(j : J) → SuccOrder (K j)] in
/-- The second component of an essential successor is not bottom. -/
lemma snd_succ_ne_bot {p : Index K} (hp : ¬IsMax p) : (Order.succ p).val.2 ≠ ⊥ := by
  rcases (Order.succ p).property with hq | hq | hq
  · exact hq
  · exfalso
    have hp' : p.val < (Order.succ p).val := Order.lt_succ_of_not_isMax hp
    rw [hq] at hp'
    exact (not_lt_bot hp')
  · exfalso
    obtain ⟨n, hpn, hnq, hn⟩ := hq p.val (Order.lt_succ_of_not_isMax hp)
    exact (Order.covBy_succ_of_not_isMax hp).2
      (c := (⟨n, essential_of_ne_bot K hn⟩ : Index K)) hpn hnq

omit [SuccOrder J] in
/-- Within one block, an essential successor is the inner successor. -/
lemma eq_succ_same {p : Index K} (hp : ¬IsMax p) {i : J} {k l : K i}
    (hp' : p.val = (⟨i, k⟩ : RawIndex K)) (hq : (Order.succ p).val = ⟨i, l⟩) :
    l = Order.succ k := by
  have hpq : p.val < (Order.succ p).val := Order.lt_succ_of_not_isMax hp
  rw [hp', hq] at hpq
  have hkl : k < l := by
    rcases PSigma.lex_iff.1 hpq with h | ⟨_, h⟩
    · exact (lt_irrefl i h).elim
    · exact h
  have hs : Order.succ k ≤ l := Order.succ_le_of_lt hkl
  have hle : l ≤ Order.succ k := by
    apply le_of_not_gt
    intro hs'
    let r : Index K := ⟨⟨i, Order.succ k⟩, essential_of_ne_bot K
      (ne_of_gt (bot_le.trans_lt (Order.lt_succ_of_not_isMax hkl.not_isMax)))⟩
    have hpr : p < r := by
      change p.val < r.val
      rw [hp']
      exact PSigma.Lex.right _ (Order.lt_succ_of_not_isMax hkl.not_isMax)
    have hrq : r < Order.succ p := by
      change r.val < (Order.succ p).val
      rw [hq]
      exact PSigma.Lex.right _ hs'
    exact (Order.covBy_succ_of_not_isMax hp).2 hpr hrq
  exact le_antisymm hle hs

omit [SuccOrder J] in
/-- Across blocks, an essential successor is the first non-bottom inner stage. -/
lemma eq_succ_bot_cross {p : Index K} (hp : ¬IsMax p) {i j : J} {k : K i} {l : K j}
    (hp' : p.val = (⟨i, k⟩ : RawIndex K)) (hq : (Order.succ p).val = ⟨j, l⟩)
    (hij : i < j) : l = Order.succ ⊥ := by
  have hlbot : ⊥ < l := by
    apply bot_lt_iff_ne_bot.2
    intro hl
    exact (snd_succ_ne_bot K hp) (by rw [hq, hl])
  have hs : Order.succ (⊥ : K j) ≤ l := Order.succ_le_of_lt hlbot
  have hle : l ≤ Order.succ ⊥ := by
    apply le_of_not_gt
    intro hs'
    let r : Index K := ⟨⟨j, Order.succ ⊥⟩, essential_of_ne_bot K
      (ne_of_gt (bot_le.trans_lt (Order.lt_succ_of_not_isMax hlbot.not_isMax)))⟩
    have hpr : p < r := by
      change p.val < r.val
      rw [hp']
      exact PSigma.Lex.left _ _ hij
    have hrq : r < Order.succ p := by
      change r.val < (Order.succ p).val
      rw [hq]
      exact PSigma.Lex.right _ hs'
    exact (Order.covBy_succ_of_not_isMax hp).2 hpr hrq
  exact le_antisymm hle hs

omit [SuccOrder J] in
/-- The source of a cross-block essential successor is maximal in its block. -/
lemma isMax_of_cross {p : Index K} (hp : ¬IsMax p) {i j : J} {k : K i} {l : K j}
    (hp' : p.val = (⟨i, k⟩ : RawIndex K)) (hq : (Order.succ p).val = ⟨j, l⟩)
    (hij : i < j) : IsMax k := by
  by_contra hk
  let r : Index K := ⟨⟨i, Order.succ k⟩, essential_of_ne_bot K
    (ne_of_gt (bot_le.trans_lt (Order.lt_succ_of_not_isMax hk)))⟩
  have hpr : p < r := by
    change p.val < r.val
    rw [hp']
    exact PSigma.Lex.right _ (Order.lt_succ_of_not_isMax hk)
  have hrq : r < Order.succ p := by
    change r.val < (Order.succ p).val
    rw [hq]
    exact PSigma.Lex.left _ _ hij
  exact (Order.covBy_succ_of_not_isMax hp).2 hpr hrq

omit [(j : J) → SuccOrder (K j)] in
/-- All outer blocks skipped by a cross-block essential successor are zero-cell blocks. -/
lemma empty_of_cross {p : Index K} (hp : ¬IsMax p) {i j : J} {k : K i} {l : K j}
    (hp' : p.val = (⟨i, k⟩ : RawIndex K)) (hq : (Order.succ p).val = ⟨j, l⟩)
    (hij : i < j) (a : J) (ha : Order.succ i ≤ a) (haj : a < j) (n : K a) : n = ⊥ := by
  by_contra hn
  let r : Index K := ⟨⟨a, n⟩, essential_of_ne_bot K hn⟩
  have hpr : p < r := by
    change p.val < r.val
    rw [hp']
    exact PSigma.Lex.left _ _ (lt_of_lt_of_le (Order.lt_succ_of_not_isMax hij.not_isMax) ha)
  have hrq : r < Order.succ p := by
    change r.val < (Order.succ p).val
    rw [hq]
    exact PSigma.Lex.left _ _ haj
  exact (Order.covBy_succ_of_not_isMax hp).2 hpr hrq

/-- A cross-block essential successor is an isomorphism followed by the first inner cell. -/
lemma map_mem_cross (P : MorphismProperty C) [P.RespectsIso]
    (hP : ∀ j k (_ : ¬IsMax k), P ((c j).F.map (homOfLE (Order.le_succ k))))
    {p : Index K} (hp : ¬IsMax p) {i j : J} {k : K i} {l : K j}
    (hp' : p.val = (⟨i, k⟩ : RawIndex K)) (hq : (Order.succ p).val = ⟨j, l⟩)
    (hij : i < j) (hpqle : (⟨i, k⟩ : RawIndex K) ≤ ⟨j, l⟩) :
    P (map H K c (homOfLE hpqle)) := by
  have hl := eq_succ_bot_cross K hp hp' hq hij
  subst l
  have hkmax := isMax_of_cross K hp hp' hq hij
  have hempty := empty_of_cross K hp hp' hq hij
  let hterm : IsTerminal k := IsTerminal.ofUniqueHom
    (fun b ↦ homOfLE ((le_total k b).elim (fun h ↦ hkmax h) (fun h ↦ h)))
    (fun _ _ ↦ Subsingleton.elim _ _)
  let _ : IsIso ((c i).incl.app k) :=
    (c i).isColimit.isIso_ι_app_of_isTerminal k hterm
  let _ := isIso_outerMap_of_empty H K c hij hempty
  let φ : (⟨i, k⟩ : RawIndex K) ⟶ ⟨j, ⊥⟩ := homOfLE (PSigma.Lex.left _ _ hij)
  let ψ : (⟨j, ⊥⟩ : RawIndex K) ⟶ ⟨j, Order.succ ⊥⟩ :=
    homOfLE (PSigma.Lex.right _ (Order.le_succ (⊥ : K j)))
  have hφ : IsIso (map H K c φ) := by
    rw [map_of_lt H K c hij]
    simp only [homOfLE_refl, Functor.map_id, Category.comp_id]
    infer_instance
  have hfac : map H K c (homOfLE hpqle) = map H K c φ ≫ map H K c ψ := by
    change (functor H K c).map (homOfLE hpqle) =
      (functor H K c).map φ ≫ (functor H K c).map ψ
    rw [← (functor H K c).map_comp]
    congr 1
  have hstep : map H K c ψ = (c j).F.map (homOfLE (Order.le_succ ⊥)) := map_same H K c ψ
  rw [hfac, hstep]
  have hbot : ¬IsMax (⊥ : K j) := by
    intro hm
    apply snd_succ_ne_bot K hp
    rw [hq, hm.succ_eq]
  exact MorphismProperty.RespectsIso.precomp P (map H K c φ) _ (hP j ⊥ hbot)

/-- Every essential successor step is a cell after pruning zero-cell blocks. -/
lemma map_mem_index (P : MorphismProperty C) [P.RespectsIso]
    (hP : ∀ j k (_ : ¬IsMax k), P ((c j).F.map (homOfLE (Order.le_succ k))))
    (p : Index K) (hp : ¬IsMax p) :
    P ((functorIndex H K c).map (homOfLE (Order.le_succ p))) := by
  rcases p with ⟨⟨i, k⟩, hpi⟩
  let q : Index K := Order.succ (⟨⟨i, k⟩, hpi⟩ : Index K)
  have hq : Order.succ (⟨⟨i, k⟩, hpi⟩ : Index K) = q := rfl
  have hpq : (⟨i, k⟩ : RawIndex K) < q.val := Order.lt_succ_of_not_isMax hp
  have hpqle : (⟨i, k⟩ : RawIndex K) ≤ q.val := hpq.le
  rw [functorIndex_map]
  dsimp only [functor]
  change P (map H K c (homOfLE hpqle))
  rcases q with ⟨⟨j, l⟩, hqi⟩
  by_cases e : i = j
  · subst j
    have hkl : k < l := by
      rcases PSigma.lex_iff.1 hpq with h | ⟨_, h⟩
      · exact (lt_irrefl i h).elim
      · exact h
    have hl := eq_succ_same K hp rfl
      (show (Order.succ (⟨⟨i, k⟩, hpi⟩ : Index K)).val = (⟨i, l⟩ : RawIndex K) from
        congrArg Subtype.val hq)
    subst l
    rw [map_same]
    exact hP i k hkl.not_isMax
  · have hij : i < j := by
      rcases PSigma.lex_iff.1 hpqle with h | ⟨w, _⟩
      · exact h
      · exact (e w).elim
    exact map_mem_cross H K c P hP hp rfl (congrArg Subtype.val hq) hij hpqle

/-- The unbounded concatenated cell presentation. -/
def unboundedCell (P : MorphismProperty C) [P.RespectsIso]
    (hP : ∀ j k (_ : ¬IsMax k), P ((c j).F.map (homOfLE (Order.le_succ k))))
    (hm : ∀ q : Index K, ¬IsMax q) : P.TransfiniteCompositionOfShape (Index K) f where
  toTransfiniteCompositionOfShape := unboundedPlain H K c hm
  map_mem := map_mem_index H K c P hP

/-- The bounded concatenated cell presentation at a greatest essential stage. -/
def boundedCell (P : MorphismProperty C) [P.RespectsIso]
    (hP : ∀ j k (_ : ¬IsMax k), P ((c j).F.map (homOfLE (Order.le_succ k))))
    (p : Index K) (hp : IsMax p) :
    P.TransfiniteCompositionOfShape (Index K) (cutoffArrow H K c p) where
  toTransfiniteCompositionOfShape := boundedPlain H K c p hp
  map_mem := map_mem_index H K c P hP

/-- A maximal outer stage has an isomorphic inclusion into the outer target. -/
lemma isIso_outerIncl_of_isMax {i : J} (hi : IsMax i) : IsIso (H.incl.app i) := by
  let t := H.ici i
  let tiso : (isomorphisms C).TransfiniteCompositionOfShape _ _ :=
    { toTransfiniteCompositionOfShape := t
      map_mem := by
        rintro ⟨a, ha⟩ hna
        have e : a = i := le_antisymm (hi ha) ha
        subst a
        exact (hna (fun b hb ↦ hi hb)).elim }
  exact tiso.isIso

/-- The raw inclusion of a greatest essential stage is an isomorphism. -/
lemma isIso_incl_of_maxIndex (p : Index K) (hp : IsMax p) :
    IsIso ((incl H K c).app p.val) := by
  rcases p with ⟨⟨i, k⟩, hpi⟩
  have hkmax : IsMax k := by
    by_contra hk
    let r : Index K := ⟨⟨i, Order.succ k⟩, essential_of_ne_bot K
      (ne_of_gt (bot_le.trans_lt (Order.lt_succ_of_not_isMax hk)))⟩
    have hpr : (⟨i, k⟩ : RawIndex K) < r.val := PSigma.Lex.right _
      (Order.lt_succ_of_not_isMax hk)
    exact (not_lt_of_ge (le_of_maxIndex (K := K) hp r)) hpr
  let hterm : IsTerminal k := IsTerminal.ofUniqueHom
    (fun b ↦ homOfLE ((le_total k b).elim (fun h ↦ hkmax h) (fun h ↦ h)))
    (fun _ _ ↦ Subsingleton.elim _ _)
  let _ : IsIso ((c i).incl.app k) :=
    (c i).isColimit.isIso_ι_app_of_isTerminal k hterm
  have ht : IsIso (H.incl.app (Order.succ i)) := by
    by_cases hi : IsMax i
    · rw [hi.succ_eq]
      exact isIso_outerIncl_of_isMax H hi
    · apply isIso_outerIncl_of_empty H K c
      intro a ha n
      by_contra hn
      let r : Index K := ⟨⟨a, n⟩, essential_of_ne_bot K hn⟩
      have hpr : (⟨i, k⟩ : RawIndex K) < r.val := PSigma.Lex.left _ _
        (lt_of_lt_of_le (Order.lt_succ_of_not_isMax hi) ha)
      exact (not_lt_of_ge (le_of_maxIndex (K := K) hp r)) hpr
  let _ := ht
  change IsIso ((c i).incl.app k ≫ H.incl.app (Order.succ i))
  infer_instance

/-- The cutoff arrow agrees with the original arrow through the trailing isomorphism. -/
lemma cutoffArrow_comp_incl (p : Index K) :
    cutoffArrow H K c p ≫ (incl H K c).app p.val = f := by
  simp only [cutoffArrow, Category.assoc, isoBotIndex]
  rw [(incl H K c).naturality]
  simp only [Functor.const_obj_map]
  change (isoBot H K c).inv ≫ (incl H K c).app (⊥ : RawIndex K) ≫ 𝟙 Y = f
  have hcomp : ((isoBot H K c).inv ≫ (incl H K c).app (⊥ : RawIndex K)) ≫ 𝟙 Y =
      (isoBot H K c).inv ≫ (incl H K c).app (⊥ : RawIndex K) := Category.comp_id _
  simpa only [Category.assoc] using hcomp.trans (fac H K c)

/-- The bounded concatenation transported along its trailing isomorphism. -/
def boundedCellOfArrowIso (P : MorphismProperty C) [P.RespectsIso]
    (hP : ∀ j k (_ : ¬IsMax k), P ((c j).F.map (homOfLE (Order.le_succ k))))
    (p : Index K) (hp : IsMax p) : P.TransfiniteCompositionOfShape (Index K) f := by
  let _ := isIso_incl_of_maxIndex H K c p hp
  exact (boundedCell H K c P hP p hp).ofArrowIso
    (CategoryTheory.Arrow.isoMk' (cutoffArrow H K c p) f (Iso.refl X)
      (asIso ((incl H K c).app p.val)) (by simpa using (cutoffArrow_comp_incl H K c p).symm))

/-- Concatenation of a compatible family of cell presentations. -/
noncomputable def flattenOfShape (P : MorphismProperty C) [P.RespectsIso]
    (c' : ∀ j, P.TransfiniteCompositionOfShape (K j)
      (H.F.map (homOfLE (Order.le_succ j)))) :
    P.TransfiniteCompositionOfShape (Index K) f := by
  classical
  by_cases hm : ∃ p : Index K, IsMax p
  · let c0 : ∀ j, CategoryTheory.TransfiniteCompositionOfShape (K j)
        (H.F.map (homOfLE (Order.le_succ j))) := fun j ↦ (c' j).toTransfiniteCompositionOfShape
    exact boundedCellOfArrowIso H K c0 P (fun j ↦ (c' j).map_mem)
      (Classical.choose hm) (Classical.choose_spec hm)
  · let c0 : ∀ j, CategoryTheory.TransfiniteCompositionOfShape (K j)
        (H.F.map (homOfLE (Order.le_succ j))) := fun j ↦ (c' j).toTransfiniteCompositionOfShape
    exact unboundedCell H K c0 P (fun j ↦ (c' j).map_mem) (fun q hq ↦ hm ⟨q, hq⟩)

/-- A transfinite composition whose steps are transfinite composites is a transfinite composite. -/
lemma mem_transfiniteCompositions_of_iterated (P : MorphismProperty C) [P.RespectsIso]
    (H : (transfiniteCompositions.{w} P).TransfiniteCompositionOfShape J f) :
    transfiniteCompositions.{w} P f := by
  classical
  have hstep (j : J) : transfiniteCompositions.{w} P (H.F.map (homOfLE (Order.le_succ j))) := by
    by_cases hj : IsMax j
    · apply isomorphisms_le_transfiniteCompositions P
      have heq : (homOfLE (Order.le_succ j) : j ⟶ Order.succ j) =
          eqToHom hj.succ_eq.symm := Subsingleton.elim _ _
      rw [heq]
      infer_instance
    · exact H.map_mem j hj
  have hstep' (j : J) := (transfiniteCompositions_iff P _).1 (hstep j)
  choose K _ _ _ _ hc using hstep'
  exact transfiniteCompositionsOfShape_le_transfiniteCompositions P (Index K) f
    (flattenOfShape (H := H.toTransfiniteCompositionOfShape) (K := K) (P := P)
      (fun j ↦ (hc j).some)).mem

/-- Transfinite composition is idempotent for an isomorphism-invariant morphism property. -/
lemma transfiniteCompositions_idem (P : MorphismProperty C) [P.RespectsIso] :
    transfiniteCompositions.{w} (transfiniteCompositions.{w} P) =
      transfiniteCompositions.{w} P := by
  apply le_antisymm
  · intro X Y f hf
    rw [transfiniteCompositions_iff] at hf
    obtain ⟨J, _, _, _, _, h⟩ := hf
    exact mem_transfiniteCompositions_of_iterated P h.some
  · exact le_transfiniteCompositions _

end

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.Concatenation
