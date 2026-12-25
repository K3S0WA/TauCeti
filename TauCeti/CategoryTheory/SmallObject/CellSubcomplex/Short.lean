/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.SmallObject.CellSubcomplex.Filtered

/-!
# Short cell presentations of selected-cell arrows

Each selected successor receives a one-cell inner presentation and each unselected successor a
zero-cell inner presentation. The accepted flattening construction therefore produces a direct
cell presentation of the selected-cell arrow, without a nested transfinite-composition class.
-/

public section

namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram

open CategoryTheory Limits

universe wJ w v u

variable {C : Type u} [Category.{v} C]
variable {I : MorphismProperty C}
variable {J : Type wJ} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
variable {X Y : C} {f : X ⟶ Y} {h : (pushouts I).TransfiniteCompositionOfShape J f}

/-- An inner presentation with at most one nonbottom stage, which can occur only at a selected
cell. The order data is packaged with the presentation so no transport between index types is
needed when the branches are chosen. -/
structure InnerPresentation (d : SubcellDiagram h) (j : J) where
  /-- The inner well-order. -/
  index : Type wJ
  /-- The inner linear order. -/
  [linearOrder : LinearOrder index]
  /-- The inner successor order. -/
  [succOrder : SuccOrder index]
  /-- The inner bottom stage. -/
  [orderBot : OrderBot index]
  /-- Well-foundedness of the inner order. -/
  [wellFoundedLT : WellFoundedLT index]
  /-- The direct cell presentation. -/
  cell : (pushouts I).TransfiniteCompositionOfShape index
    (d.F.map (homOfLE (Order.le_succ j)))
  /-- Every nonbottom inner stage lies over a selected cell. -/
  selected_of_ne_bot : ∀ k : index, k ≠ ⊥ → j ∈ d.cells
  /-- There is at most one nonbottom inner stage. -/
  nonbot_unique : ∀ k l : index, k ≠ ⊥ → l ≠ ⊥ → k = l

/-- The one-cell or zero-cell inner presentation, with its selection properties by construction. -/
@[expose]
noncomputable def innerPresentation (d : SubcellDiagram h) (j : J) : InnerPresentation d j := by
  classical
  by_cases hm : IsMax j
  · let _ : IsIso (d.F.map (homOfLE (Order.le_succ j))) := by
      have heq : homOfLE (Order.le_succ j) = eqToHom hm.succ_eq.symm := Subsingleton.elim _ _
      rw [heq]
      infer_instance
    let _ : Subsingleton (Shrink.{wJ} (Fin 1)) := (equivShrink.{wJ} (Fin 1)).symm.subsingleton
    exact
      { index := Shrink.{wJ} (Fin 1)
        cell := ofIsIso (pushouts I) _
        selected_of_ne_bot := fun k hk ↦ (hk (Subsingleton.elim _ _)).elim
        nonbot_unique := fun _ _ _ _ ↦ Subsingleton.elim _ _ }
  · by_cases hc : j ∈ d.cells
    · let a := d.attachment j hm hc
      exact
        { index := Shrink.{wJ} (Fin 2)
          cell := (TransfiniteCompositionOfShape.ofMem (W := pushouts I) _
            (I.pushouts_mk a.sub a.generator_mem)).ofOrderIso
              (orderIsoShrink.{wJ} (Fin 2)).symm
          selected_of_ne_bot := fun _ _ ↦ hc
          nonbot_unique := by
            intro k l hk hl
            apply (equivShrink.{wJ} (Fin 2)).symm.injective
            generalize hx : (equivShrink.{wJ} (Fin 2)).symm k = x
            generalize hy : (equivShrink.{wJ} (Fin 2)).symm l = y
            fin_cases x <;> fin_cases y
            · rfl
            · exact (hk (Shrink.ext (Fin.ext (by
                simpa only [equivShrink_symm_bot, bot_eq_zero, Fin.val_zero] using
                  congrArg Fin.val hx)))).elim
            · exact (hl (Shrink.ext (Fin.ext (by
                simpa only [equivShrink_symm_bot, bot_eq_zero, Fin.val_zero] using
                  congrArg Fin.val hy)))).elim
            · rfl }
    · let _ : IsIso (d.F.map (homOfLE (Order.le_succ j))) := d.isIso_of_not_mem j hm hc
      let _ : Subsingleton (Shrink.{wJ} (Fin 1)) := (equivShrink.{wJ} (Fin 1)).symm.subsingleton
      exact
        { index := Shrink.{wJ} (Fin 1)
          cell := ofIsIso (pushouts I) _
          selected_of_ne_bot := fun k hk ↦ (hk (Subsingleton.elim _ _)).elim
          nonbot_unique := fun _ _ _ _ ↦ Subsingleton.elim _ _ }

/-- The packaged linear orders as a dependent family. -/
noncomputable instance innerLinearOrders (d : SubcellDiagram h) :
    ∀ j, LinearOrder ((d.innerPresentation j).index) :=
  fun j ↦ (d.innerPresentation j).linearOrder

/-- The packaged successor orders as a dependent family. -/
noncomputable instance innerSuccOrders (d : SubcellDiagram h) :
    ∀ j, SuccOrder ((d.innerPresentation j).index) :=
  fun j ↦ (d.innerPresentation j).succOrder

/-- The packaged bottom orders as a dependent family. -/
noncomputable instance innerOrderBots (d : SubcellDiagram h) :
    ∀ j, OrderBot ((d.innerPresentation j).index) :=
  fun j ↦ (d.innerPresentation j).orderBot

/-- The packaged well-founded orders as a dependent family. -/
noncomputable instance innerWellFoundedLTs (d : SubcellDiagram h) :
    ∀ j, WellFoundedLT ((d.innerPresentation j).index) :=
  fun j ↦ (d.innerPresentation j).wellFoundedLT

/-- The selected-cell arrow as a direct flattened cell presentation. -/
@[expose]
noncomputable def flattenedCell (d : SubcellDiagram h) :
    (pushouts I).TransfiniteCompositionOfShape
      (Concatenation.Index (fun j ↦ (d.innerPresentation j).index)) d.arrow :=
  Concatenation.flattenOfShape (H := d.cellChain.toTransfiniteCompositionOfShape)
    (K := fun j ↦ (d.innerPresentation j).index) (pushouts I)
      (fun j ↦ (d.innerPresentation j).cell)

/-- Every nonmaximal essential stage has a nonbottom successor. -/
lemma succ_ne_bot_of_not_isMax (d : SubcellDiagram h)
    {p : Concatenation.Index (fun j ↦ (d.innerPresentation j).index)} (hp : ¬IsMax p) :
    (Order.succ p).val.2 ≠ ⊥ := by
  rcases (Order.succ p).property with hnon | hbot | hcof
  · exact hnon
  · have he : Order.succ p = ⊥ := Subtype.ext hbot
    exact (not_lt_bot (he ▸ Order.lt_succ_of_not_isMax hp)).elim
  · obtain ⟨r, hpr, hrs, hr⟩ := hcof p.val (Order.lt_succ_of_not_isMax hp)
    let ri : Concatenation.Index (fun j ↦ (d.innerPresentation j).index) :=
      ⟨r, Concatenation.essential_of_ne_bot _ hr⟩
    change p < ri at hpr
    change ri < Order.succ p at hrs
    exact ((Order.covBy_succ_of_not_isMax hp).2 hpr hrs).elim

/-- The selected cell represented by a nonbottom raw stage. -/
@[expose]
noncomputable def selectedNonbot (d : SubcellDiagram h)
    {p : Concatenation.RawIndex (fun j ↦ (d.innerPresentation j).index)} (hp : p.2 ≠ ⊥) :
    d.cells :=
  ⟨p.1, (d.innerPresentation p.1).selected_of_ne_bot p.2 hp⟩

/-- Computation of the original index of a selected nonbottom stage. -/
@[simp] lemma selectedNonbot_val (d : SubcellDiagram h)
    {p : Concatenation.RawIndex (fun j ↦ (d.innerPresentation j).index)} (hp : p.2 ≠ ⊥) :
    (selectedNonbot d hp).val = p.1 := rfl

/-- The selected cell at the successor of a nonmaximal essential stage. -/
@[expose]
noncomputable def nextSelected (d : SubcellDiagram h)
    (p : Concatenation.Index (fun j ↦ (d.innerPresentation j).index)) (hp : ¬IsMax p) :
    d.cells :=
  selectedNonbot d (succ_ne_bot_of_not_isMax d hp)

/-- Computation of the original index of a successor-selected cell. -/
@[simp] lemma nextSelected_val (d : SubcellDiagram h)
    (p : Concatenation.Index (fun j ↦ (d.innerPresentation j).index)) (hp : ¬IsMax p) :
    (nextSelected d p hp).val = (Order.succ p).val.1 := rfl

/-- Equality of raw stages from equality of their outer indices, when both are nonbottom. -/
lemma raw_eq_of_nonbot (d : SubcellDiagram h)
    {p q : Concatenation.RawIndex (fun j ↦ (d.innerPresentation j).index)}
    (hp : p.2 ≠ ⊥) (hq : q.2 ≠ ⊥) (he : p.1 = q.1) : p = q := by
  cases p with | mk j k =>
  cases q with | mk j' l =>
  dsimp at he
  subst j'
  have e := (d.innerPresentation j).nonbot_unique k l hp hq
  subst l
  rfl

/-- A code for an essential stage. Tag zero denotes a nonbottom stage, tag one a bottom stage
coded by its successor, and the separate point denotes a bottom maximal stage. -/
@[expose]
noncomputable def essentialCode (d : SubcellDiagram h)
    (p : Concatenation.Index (fun j ↦ (d.innerPresentation j).index)) :
    d.cells × Fin 2 ⊕ PUnit.{wJ + 1} := by
  classical
  exact if hp : p.val.2 ≠ ⊥ then Sum.inl (selectedNonbot d hp, 0)
    else if hm : IsMax p then Sum.inr PUnit.unit
    else Sum.inl (nextSelected d p hm, 1)

/-- Computation of the code of a nonbottom stage. -/
lemma essentialCode_of_nonbot (d : SubcellDiagram h)
    {p : Concatenation.Index (fun j ↦ (d.innerPresentation j).index)} (hp : p.val.2 ≠ ⊥) :
    essentialCode d p = Sum.inl (selectedNonbot d hp, 0) := by
  simp [essentialCode, hp]

/-- Computation of the code of a bottom maximal stage. -/
lemma essentialCode_of_isMax (d : SubcellDiagram h)
    {p : Concatenation.Index (fun j ↦ (d.innerPresentation j).index)}
    (hp : ¬p.val.2 ≠ ⊥) (hm : IsMax p) :
    essentialCode d p = Sum.inr PUnit.unit := by
  simp [essentialCode, hp, hm]

/-- Computation of the code of a bottom nonmaximal stage. -/
lemma essentialCode_of_not_isMax (d : SubcellDiagram h)
    {p : Concatenation.Index (fun j ↦ (d.innerPresentation j).index)}
    (hp : ¬p.val.2 ≠ ⊥) (hm : ¬IsMax p) :
    essentialCode d p = Sum.inl (nextSelected d p hm, 1) := by
  simp [essentialCode, hp, hm]

/-- The essential-stage code is injective. -/
lemma essentialCode_injective (d : SubcellDiagram h) :
    Function.Injective (essentialCode d) := by
  intro p q he
  by_cases hp : p.val.2 ≠ ⊥
  · by_cases hq : q.val.2 ≠ ⊥
    · have hs : (Sum.inl (selectedNonbot d hp, (0 : Fin 2)) :
          d.cells × Fin 2 ⊕ PUnit.{wJ + 1}) = Sum.inl (selectedNonbot d hq, 0) := by
        rw [← essentialCode_of_nonbot d hp, ← essentialCode_of_nonbot d hq]
        exact he
      have hc := congrArg (fun z ↦ z.1) (Sum.inl_injective hs)
      exact Subtype.ext (raw_eq_of_nonbot d hp hq (congrArg Subtype.val hc))
    · by_cases hm : IsMax q
      · rw [essentialCode_of_nonbot d hp, essentialCode_of_isMax d hq hm] at he
        simp at he
      · rw [essentialCode_of_nonbot d hp, essentialCode_of_not_isMax d hq hm] at he
        simp at he
  · by_cases hq : q.val.2 ≠ ⊥
    · by_cases hm : IsMax p
      · rw [essentialCode_of_isMax d hp hm, essentialCode_of_nonbot d hq] at he
        simp at he
      · rw [essentialCode_of_not_isMax d hp hm, essentialCode_of_nonbot d hq] at he
        simp at he
    · by_cases hm : IsMax p
      · by_cases hn : IsMax q
        · rcases le_total p q with hpq | hqp
          · exact le_antisymm hpq (hm hpq)
          · exact le_antisymm (hn hqp) hqp
        · rw [essentialCode_of_isMax d hp hm, essentialCode_of_not_isMax d hq hn] at he
          simp at he
      · by_cases hn : IsMax q
        · rw [essentialCode_of_not_isMax d hp hm, essentialCode_of_isMax d hq hn] at he
          simp at he
        · have hs : (Sum.inl (nextSelected d p hm, (1 : Fin 2)) :
              d.cells × Fin 2 ⊕ PUnit.{wJ + 1}) = Sum.inl (nextSelected d q hn, 1) := by
            rw [← essentialCode_of_not_isMax d hp hm, ← essentialCode_of_not_isMax d hq hn]
            exact he
          have hc := congrArg (fun z ↦ z.1) (Sum.inl_injective hs)
          have hsucc : Order.succ p = Order.succ q := by
            apply Subtype.ext
            exact raw_eq_of_nonbot d (succ_ne_bot_of_not_isMax d hm)
              (succ_ne_bot_of_not_isMax d hn) (congrArg Subtype.val hc)
          exact (Order.succ_eq_succ_iff_of_not_isMax hm hn).1 hsucc

/-- The flattened index is short whenever the selected cell set is short. -/
lemma hasCardinalLT_flattenedIndex (d : SubcellDiagram h) (κ : Cardinal.{w})
    [Fact κ.IsRegular] (hd : HasCardinalLT d.cells κ) :
    HasCardinalLT (Concatenation.Index (fun j ↦ (d.innerPresentation j).index)) κ := by
  have hκ : Cardinal.aleph0 ≤ κ := Cardinal.IsRegular.aleph0_le Fact.out
  have hp : HasCardinalLT (d.cells × Fin 2) κ :=
    hasCardinalLT_prod hκ hd (hasCardinalLT_of_finite _ _ hκ)
  have ht : HasCardinalLT (d.cells × Fin 2 ⊕ PUnit.{wJ + 1}) κ :=
    (hasCardinalLT_sum_iff _ _ _ hκ).2 ⟨hp, hasCardinalLT_of_finite _ _ hκ⟩
  exact ht.of_injective _ (essentialCode_injective d)

/-- Every stage of the flattened presentation of a bounded selected-cell arrow is presentable. -/
lemma isCardinalPresentable_flattenedCell_obj (d : SubcellDiagram h) (κ : Cardinal.{wJ})
    [Fact κ.IsRegular] [LocallySmall.{wJ} C] (hd : Bounded κ d)
    (hgen : ∀ {A B : C} (p : A ⟶ B), I p →
      IsCardinalPresentable A κ ∧ IsCardinalPresentable B κ)
    (j : Concatenation.Index (fun j ↦ (d.innerPresentation j).index)) :
    IsCardinalPresentable ((d.flattenedCell).F.obj j) κ :=
  isCardinalPresentable_obj_of_cell d.flattenedCell κ
    (hasCardinalLT_flattenedIndex d κ hd.cells) hgen hd.bottom j

/-- The target of the flattened presentation of a bounded selected-cell arrow is presentable. -/
lemma isCardinalPresentable_flattenedCell_target (d : SubcellDiagram h) (κ : Cardinal.{wJ})
    [Fact κ.IsRegular] [LocallySmall.{wJ} C] (hd : Bounded κ d)
    (hgen : ∀ {A B : C} (p : A ⟶ B), I p →
      IsCardinalPresentable A κ ∧ IsCardinalPresentable B κ) :
    IsCardinalPresentable d.target κ :=
  isCardinalPresentable_target_of_cell d.flattenedCell κ
    (hasCardinalLT_flattenedIndex d κ hd.cells) hgen hd.bottom

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram
