/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas

/-!
# Closed filtered subsets of a directed poset

Given regular cardinals `κ₁` sharply smaller than `κ₂`, a `κ₂`-filtered partial order `J`, and an
inflationary map `t : J → J`, every subset of `J` of cardinality less than `κ₂` is contained in
a `κ₁`-filtered subset of cardinality less than `κ₂` which is closed under `t`. The construction
iterates filtered closure along `κ₁.ord.ToType`. This isolates the combinatorial input to
Simpson's exhaustion argument in Lemma 9.9.1.
-/

public section

open scoped Cardinal

universe w

namespace CategoryTheory

/-- An increasing transfinite sequence of `κ₂`-filtered subsets has a `κ₂`-filtered union. -/
lemma isCardinalFiltered_iUnion_supTransfiniteIterate
    {J : Type w} [PartialOrder J] {κ₂ : Cardinal.{w}} [Fact κ₂.IsRegular]
    (φ : Set J → Set J) (hφ : ∀ B, B ⊆ φ B) (A : Set J)
    (h : ∀ j : κ₂.ord.ToType,
      IsCardinalFiltered (supTransfiniteIterate (I := Set J) φ (Order.succ j) A) κ₂) :
    IsCardinalFiltered (⋃ j : κ₂.ord.ToType, supTransfiniteIterate (I := Set J) φ j A) κ₂ := by
  suffices ∀ ⦃K : Type w⦄ (j : κ₂.ord.ToType)
      (f : K → (supTransfiniteIterate (I := Set J) φ j A : Set J)) (_hK : HasCardinalLT K κ₂),
      ∃ x : (supTransfiniteIterate (I := Set J) φ (Order.succ j) A : Set J),
        ∀ k, (f k).val ≤ x.val by
    refine isCardinalFiltered_preorder _ _ (fun K f hK ↦ ?_)
    rw [← hasCardinalLT_iff_cardinal_mk_lt] at hK
    have (k : K) : ∃ j : κ₂.ord.ToType, (f k).val ∈ supTransfiniteIterate (I := Set J) φ j A := by
      simpa only [Set.mem_iUnion] using (f k).prop
    choose a ha using this
    let j₀ := IsCardinalFiltered.max a hK
    have hk (k : K) : (f k).val ∈ supTransfiniteIterate (I := Set J) φ j₀ A :=
      supTransfiniteIterate_monotone (I := Set J) _ hφ
        (leOfHom (IsCardinalFiltered.toMax a hK k)) (ha k)
    obtain ⟨z, hz⟩ := this j₀ (fun k ↦ ⟨(f k).val, hk k⟩) hK
    exact ⟨⟨z.val, Set.subset_iUnion _ _ z.prop⟩, hz⟩
  intro K j f hK
  let f' : K → (supTransfiniteIterate (I := Set J) φ (Order.succ j) A : Set J) :=
    fun k ↦ ⟨(f k).val, supTransfiniteIterate_monotone (I := Set J) _ hφ
      (Order.le_succ j) (f k).prop⟩
  let z := IsCardinalFiltered.max f' hK
  exact ⟨z, fun k ↦ (IsCardinalFiltered.toMax f' hK k).le⟩

end CategoryTheory

namespace Cardinal.SharplyLT

open CategoryTheory

variable {κ₁ κ₂ : Cardinal.{w}} [Fact κ₁.IsRegular] [Fact κ₂.IsRegular]
variable (h : SharplyLT κ₁ κ₂)
variable {J : Type w} [PartialOrder J] [IsCardinalFiltered J κ₂]

open Classical in
private noncomputable def closure (t : J → J) (B : Set J) : Set J :=
  let _ : IsCardinalFiltered J κ₁ := .of_le J h.le
  if hB : HasCardinalLT B κ₂ then
    (h.exists_isCardinalFiltered_set (B ∪ t '' B)
      (hasCardinalLT_union (Fact.out : κ₂.IsRegular).aleph0_le hB
        (hB.of_surjective _ Set.imageFactorization_surjective))).choose
  else B

private lemma closure_spec (t : J → J) {B : Set J} (hB : HasCardinalLT B κ₂) :
    B ∪ t '' B ⊆ closure h t B ∧ IsCardinalFiltered (closure h t B) κ₁ ∧
      HasCardinalLT (closure h t B) κ₂ := by
  let _ : IsCardinalFiltered J κ₁ := .of_le J h.le
  rw [closure, dite_eq_left hB]
  exact (h.exists_isCardinalFiltered_set (B ∪ t '' B)
    (hasCardinalLT_union (Fact.out : κ₂.IsRegular).aleph0_le hB
      (hB.of_surjective _ Set.imageFactorization_surjective))).choose_spec

private lemma subset_closure (t : J → J) (B : Set J) : B ⊆ closure h t B := by
  by_cases hB : HasCardinalLT B κ₂
  · exact Set.subset_union_left.trans (closure_spec h t hB).1
  · simp [closure, hB]

private lemma image_subset_closure (t : J → J) {B : Set J} (hB : HasCardinalLT B κ₂) :
    t '' B ⊆ closure h t B :=
  Set.subset_union_right.trans (closure_spec h t hB).1

private lemma filtered_closure (t : J → J) {B : Set J} (hB : HasCardinalLT B κ₂) :
    IsCardinalFiltered (closure h t B) κ₁ :=
  (closure_spec h t hB).2.1

private lemma hasCardinalLT_closure (t : J → J) {B : Set J} (hB : HasCardinalLT B κ₂) :
    HasCardinalLT (closure h t B) κ₂ :=
  (closure_spec h t hB).2.2

private lemma hasCardinalLT_closure_iterates (t : J → J) {A : Set J}
    (hA : HasCardinalLT A κ₂) (j : κ₁.ord.ToType) :
    HasCardinalLT (supTransfiniteIterate (I := Set J) (closure h t) j A) κ₂ := by
  induction j using SuccOrder.limitRecOn with
  | isMin j hj =>
      have := Cardinal.nonempty_ord_toType (c := κ₁) (Cardinal.IsRegular.ne_zero Fact.out)
      let := WellFoundedLT.toOrderBot κ₁.ord.ToType
      rw [hj.eq_bot, supTransfiniteIterate_bot]
      exact hA
  | succ j hj hj' =>
      rw [supTransfiniteIterate_succ_of_not_isMax _ _ hj]
      exact hasCardinalLT_closure h t hj'
  | isSuccLimit j hj hj' =>
      rw [supTransfiniteIterate_limit _ _ hj, Set.iSup_eq_iUnion]
      refine hasCardinalLT_iUnion _
        (HasCardinalLT.of_injective (by
          simpa [hasCardinalLT_iff_cardinal_mk_lt] using h.lt)
          (fun x : Set.Iio j ↦ x.val) Subtype.val_injective)
        (fun ⟨k, hk⟩ ↦ hj' k hk)

include h in
/-- Every small subset has a small filtered superset closed under a map. -/
lemma exists_closed_filtered_subset (t : J → J)
    (A : Set J) (hA : HasCardinalLT A κ₂) :
    ∃ B : Set J, A ⊆ B ∧ IsCardinalFiltered B κ₁ ∧ HasCardinalLT B κ₂ ∧
      ∀ x ∈ B, t x ∈ B := by
  let _ : IsCardinalFiltered J κ₁ := .of_le J h.le
  let _ : NoMaxOrder κ₁.ord.ToType := noMaxOrder (Cardinal.IsRegular.aleph0_le Fact.out)
  let B := ⋃ j : κ₁.ord.ToType, supTransfiniteIterate (I := Set J) (closure h t) j A
  have hB : IsCardinalFiltered B κ₁ := isCardinalFiltered_iUnion_supTransfiniteIterate
    (closure h t) (subset_closure h t) A (fun j ↦ by
      rw [supTransfiniteIterate_succ]
      exact filtered_closure h t (hasCardinalLT_closure_iterates h t hA j))
  have hBκ₂ : HasCardinalLT B κ₂ := by
    refine hasCardinalLT_iUnion _ ?_ (fun j ↦ hasCardinalLT_closure_iterates h t hA j)
    simpa [hasCardinalLT_iff_cardinal_mk_lt] using h.lt
  have hAB : A ⊆ B := by
    have := Cardinal.nonempty_ord_toType (c := κ₁) (Cardinal.IsRegular.ne_zero Fact.out)
    let := WellFoundedLT.toOrderBot κ₁.ord.ToType
    exact subset_trans (by simp) (Set.subset_iUnion _ ⊥)
  refine ⟨B, hAB, hB, hBκ₂, fun x hx ↦ ?_⟩
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
  apply Set.mem_iUnion.2 ⟨Order.succ j, ?_⟩
  rw [supTransfiniteIterate_succ]
  exact image_subset_closure h t (hasCardinalLT_closure_iterates h t hA j) ⟨x, hj, rfl⟩

end Cardinal.SharplyLT
