/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.SmallObject.CellSubcomplex.Reindexing
public import Mathlib.Data.Fintype.Shrink

/-!
# Short cell presentations of selected-cell subdiagrams

A selected-cell subdiagram is presented by one-cell blocks at its selected nonmaximal cells and
zero-cell blocks elsewhere. Flattening these blocks removes the zero-cell blocks. The essential
flattened index is bounded by assigning to each nonmaximal essential stage a nonbottom raw stage
strictly above it and at most its essential successor. These intervals are disjoint, so the short
index has cardinality `< κ` whenever the selected cells do.
-/

public section

namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape

open CategoryTheory Limits

universe w v u

namespace SubcellDiagram

variable {C : Type u} [Category.{v} C]
variable {I : MorphismProperty C}
variable {J : Type w} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
variable {X Y : C} {f : X ⟶ Y}
variable {h : (pushouts I).TransfiniteCompositionOfShape J f}

/-- The cells which attach a generator rather than sitting at the maximal stage. -/
@[expose]
def ActiveCells (d : SubcellDiagram h) : Set J := {j | j ∈ d.cells ∧ ¬IsMax j}

/-- Introduction and elimination for active cells. -/
lemma mem_activeCells {d : SubcellDiagram h} {j : J} :
    j ∈ ActiveCells d ↔ j ∈ d.cells ∧ ¬IsMax j := Iff.rfl

/-- The one-cell or zero-cell block used at an ambient stage. -/
@[expose]
noncomputable def BlockIndex (d : SubcellDiagram h) (j : J) : Type w := by
  classical
  exact Shrink.{w} (Fin (if j ∈ ActiveCells d then 2 else 1))

/-- An active block has two stages. -/
lemma blockIndex_of_mem (d : SubcellDiagram h) {j : J} (hj : j ∈ ActiveCells d) :
    BlockIndex d j = Shrink.{w} (Fin 2) := by
  classical
  simp [BlockIndex, hj]

/-- An inactive block has one stage. -/
lemma blockIndex_of_not_mem (d : SubcellDiagram h) {j : J} (hj : j ∉ ActiveCells d) :
    BlockIndex d j = Shrink.{w} (Fin 1) := by
  classical
  simp [BlockIndex, hj]

noncomputable section

noncomputable instance (d : SubcellDiagram h) (j : J) : LinearOrder (BlockIndex d j) := by
  unfold BlockIndex
  infer_instance

noncomputable instance (d : SubcellDiagram h) (j : J) : SuccOrder (BlockIndex d j) := by
  unfold BlockIndex
  infer_instance

noncomputable instance (d : SubcellDiagram h) (j : J) : OrderBot (BlockIndex d j) := by
  unfold BlockIndex
  infer_instance

noncomputable instance (d : SubcellDiagram h) (j : J) : WellFoundedLT (BlockIndex d j) := by
  unfold BlockIndex
  infer_instance

/-- An inactive successor transition is an isomorphism. -/
lemma isIso_of_not_mem_activeCells (d : SubcellDiagram h) (j : J)
    (hj : j ∉ ActiveCells d) : IsIso (d.F.map (homOfLE (Order.le_succ j))) := by
  by_cases hm : IsMax j
  · have heq : (homOfLE (Order.le_succ j) : j ⟶ Order.succ j) =
        eqToHom hm.succ_eq.symm := Subsingleton.elim _ _
    rw [heq]
    infer_instance
  · exact d.isIso_of_not_mem j hm fun hc ↦ hj ⟨hc, hm⟩

/-- The selected one-cell or unselected zero-cell presentation of an ambient successor step. -/
@[expose]
noncomputable def blockCell (d : SubcellDiagram h) (j : J) :
    (pushouts I).TransfiniteCompositionOfShape (BlockIndex d j)
      (d.F.map (homOfLE (Order.le_succ j))) := by
  classical
  by_cases hj : j ∈ ActiveCells d
  · let _e : BlockIndex d j ≃o Fin 2 := by
      unfold BlockIndex
      exact (orderIsoShrink.{w} _).symm.trans (Fin.castOrderIso (by simp [hj]))
    obtain ⟨hc, hm⟩ := hj
    let a := d.attachment j hm hc
    exact (TransfiniteCompositionOfShape.ofMem (W := pushouts I) _
      (I.pushouts_mk a.sub a.generator_mem)).ofOrderIso _e
  · let _ := d.isIso_of_not_mem_activeCells j hj
    let e : BlockIndex d j ≃o Fin 1 := by
      unfold BlockIndex
      exact (orderIsoShrink.{w} _).symm.trans (Fin.castOrderIso (by simp [hj]))
    exact (MorphismProperty.ofIsIso (pushouts I)
      (d.F.map (homOfLE (Order.le_succ j)))).ofOrderIso
        (e.trans (orderIsoShrink.{w} (Fin 1)))

/-- The selected-cell presentation on the essential index of the flattened blocks. -/
@[expose]
noncomputable def shortCell (d : SubcellDiagram h) :
    (pushouts I).TransfiniteCompositionOfShape
      (Concatenation.Index (BlockIndex d)) d.arrow := by
  let H : CategoryTheory.TransfiniteCompositionOfShape J d.arrow :=
    { F := d.F
      isoBot := Iso.refl _
      incl := d.incl
      isColimit := d.isColimit
      fac := Category.id_comp _ }
  exact Concatenation.flattenOfShape (H := H) (BlockIndex d) (pushouts I)
    (fun j ↦ d.blockCell j)

/-- The short presentation is an actual cell presentation of the selected-cell arrow. -/
lemma arrow_shortCell_mem (d : SubcellDiagram h) :
    transfiniteCompositionsOfShape (pushouts I)
      (Concatenation.Index (BlockIndex d)) d.arrow := d.shortCell.mem

end

end SubcellDiagram

namespace Concatenation

variable {J : Type w} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
variable {K : J → Type w} [∀ j, LinearOrder (K j)] [∀ j, SuccOrder (K j)]
  [∀ j, OrderBot (K j)] [∀ j, WellFoundedLT (K j)]

/-- A nonbottom raw stage in the open interval between an essential stage and its successor. -/
@[expose]
noncomputable def nextNonbot (q : Index K) (hq : ¬IsMax q) :
    {p : RawIndex K // p.2 ≠ ⊥} :=
  ⟨Classical.choose (exists_nonbot_of_index K
    (q := Order.succ q) (a := q.val) (Order.lt_succ_of_not_isMax hq)),
    (Classical.choose_spec (exists_nonbot_of_index K
      (q := Order.succ q) (a := q.val) (Order.lt_succ_of_not_isMax hq))).2.2⟩

omit [SuccOrder J] [(j : J) → SuccOrder (K j)] in
/-- The chosen nonbottom stage lies strictly above the essential stage. -/
lemma nextNonbot_gt (q : Index K) (hq : ¬IsMax q) :
    q.val < (nextNonbot q hq).val :=
  (Classical.choose_spec (exists_nonbot_of_index K
    (q := Order.succ q) (a := q.val) (Order.lt_succ_of_not_isMax hq))).1

omit [SuccOrder J] [(j : J) → SuccOrder (K j)] in
/-- The chosen nonbottom stage lies at most the essential successor. -/
lemma nextNonbot_le_succ (q : Index K) (hq : ¬IsMax q) :
    (nextNonbot q hq).val ≤ (Order.succ q).val :=
  (Classical.choose_spec (exists_nonbot_of_index K
    (q := Order.succ q) (a := q.val) (Order.lt_succ_of_not_isMax hq))).2.1

/-- An essential stage is assigned a nonbottom raw stage in its following half-open interval,
with the maximal exceptional stage sent to the optional point. -/
@[expose]
noncomputable def essentialToOptionNonbot (q : Index K) :
    Option {p : RawIndex K // p.2 ≠ ⊥} := by
  classical
  exact if hq : IsMax q then none else some (nextNonbot q hq)

omit [SuccOrder J] [(j : J) → SuccOrder (K j)] in
/-- A nonmaximal essential stage computes to its chosen following nonbottom stage. -/
lemma essentialToOptionNonbot_of_not_isMax (q : Index K) (hq : ¬IsMax q) :
    essentialToOptionNonbot q = some (nextNonbot q hq) := by
  classical
  simp [essentialToOptionNonbot, hq]

omit [SuccOrder J] [(j : J) → SuccOrder (K j)] in
/-- The maximal essential stage computes to the optional point. -/
lemma essentialToOptionNonbot_of_isMax (q : Index K) (hq : IsMax q) :
    essentialToOptionNonbot q = none := by
  classical
  simp [essentialToOptionNonbot, hq]

omit [SuccOrder J] [(j : J) → SuccOrder (K j)] in
/-- The half-open essential successor intervals make `essentialToOptionNonbot` injective. -/
lemma essentialToOptionNonbot_injective :
    Function.Injective (essentialToOptionNonbot (K := K)) := by
  have key {p q : Index K} (hpq : p < q)
      (e : essentialToOptionNonbot p = essentialToOptionNonbot q) : False := by
    have hp : ¬IsMax p := not_isMax_of_lt hpq
    have hq : ¬IsMax q := by
      intro hm
      rw [essentialToOptionNonbot_of_isMax q hm] at e
      rw [essentialToOptionNonbot_of_not_isMax p hp] at e
      simp at e
    rw [essentialToOptionNonbot_of_not_isMax p hp,
      essentialToOptionNonbot_of_not_isMax q hq] at e
    have heq : nextNonbot p hp = nextNonbot q hq := Option.some.inj e
    have hle := nextNonbot_le_succ p hp
    have hgt := nextNonbot_gt q hq
    rw [heq] at hle
    exact (not_lt_of_ge (hle.trans (Order.succ_le_of_lt hpq))) hgt
  intro p q e
  by_contra hne
  rcases lt_or_gt_of_ne hne with hpq | hqp
  · exact key hpq e
  · exact key hqp e.symm

omit [SuccOrder J] [(j : J) → SuccOrder (K j)] in
/-- The flattened essential index is small whenever its nonbottom raw stages are small. -/
lemma hasCardinalLT_index (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (h : HasCardinalLT {p : RawIndex K // p.2 ≠ ⊥} κ) : HasCardinalLT (Index K) κ :=
  ((hasCardinalLT_option_iff _ _ (Cardinal.IsRegular.aleph0_le Fact.out)).2 h).of_injective _
    essentialToOptionNonbot_injective

end Concatenation

namespace SubcellDiagram

variable {C : Type u} [Category.{v} C]
variable {I : MorphismProperty C}
variable {J : Type w} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
variable {X Y : C} {f : X ⟶ Y}
variable {h : (pushouts I).TransfiniteCompositionOfShape J f}

noncomputable section

/-- A nonbottom stage of a block can only occur over an active cell. -/
lemma active_of_nonbot (d : SubcellDiagram h) {j : J} {k : BlockIndex d j} (hk : k ≠ ⊥) :
    j ∈ ActiveCells d := by
  by_contra hj
  let e : BlockIndex d j ≃o Fin 1 := by
    unfold BlockIndex
    exact (orderIsoShrink.{w} _).symm.trans (Fin.castOrderIso (by simp [hj]))
  exact hk (e.injective (Subsingleton.elim _ _))

/-- Nonbottom raw stages of the selected blocks, reassociated by their active outer cell. -/
@[expose]
noncomputable def nonbotEquiv (d : SubcellDiagram h) :
    {p : Concatenation.RawIndex (BlockIndex d) // p.2 ≠ ⊥} ≃
      (Σ j : ActiveCells d, {k : BlockIndex d j.val // k ≠ ⊥}) where
  toFun p := ⟨⟨p.val.1, active_of_nonbot d p.property⟩, ⟨p.val.2, p.property⟩⟩
  invFun p := ⟨⟨p.1.val, p.2.val⟩, p.2.property⟩
  left_inv := by rintro ⟨⟨j, k⟩, hk⟩; rfl
  right_inv := by rintro ⟨⟨j, hj⟩, ⟨k, hk⟩⟩; rfl

/-- Nonbottom raw stages of selected blocks have the same cardinality as their active-cell
indexed finite fibers. -/
lemma hasCardinalLT_nonbot (d : SubcellDiagram h) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (hc : HasCardinalLT (ActiveCells d) κ) :
    HasCardinalLT {p : Concatenation.RawIndex (BlockIndex d) // p.2 ≠ ⊥} κ := by
  let _ (j : ActiveCells d) : Finite {k : BlockIndex d j.val // k ≠ ⊥} := by
    classical
    unfold BlockIndex
    infer_instance
  exact (hasCardinalLT_sigma _ κ hc fun j ↦ hasCardinalLT_of_finite _ _
    (Cardinal.IsRegular.aleph0_le Fact.out)).of_surjective
      (nonbotEquiv d).symm (nonbotEquiv d).symm.surjective

/-- The short presentation has length `< κ` when the selected cells do. -/
lemma hasCardinalLT_shortCell (d : SubcellDiagram h) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (hc : HasCardinalLT d.cells κ) : HasCardinalLT (Concatenation.Index (BlockIndex d)) κ := by
  apply Concatenation.hasCardinalLT_index κ
  apply hasCardinalLT_nonbot d κ
  exact hc.of_injective (fun j : ActiveCells d ↦ (⟨j.val, j.property.1⟩ : d.cells)) (by
    rintro ⟨j, hj⟩ ⟨k, hk⟩ e
    exact Subtype.ext (congrArg (fun x : d.cells ↦ x.val) e))

/-- Every stage of a short selected-cell presentation is `κ`-presentable under the standard
base and generator hypotheses. -/
lemma isCardinalPresentable_shortCell_obj (d : SubcellDiagram h) (κ : Cardinal.{w})
    [Fact κ.IsRegular] [LocallySmall.{w} C] (hc : HasCardinalLT d.cells κ)
    (hgen : ∀ {A B : C} (p : A ⟶ B), I p →
      IsCardinalPresentable A κ ∧ IsCardinalPresentable B κ)
    (hX : IsCardinalPresentable (d.F.obj ⊥) κ) (j : Concatenation.Index (BlockIndex d)) :
    IsCardinalPresentable (d.shortCell.F.obj j) κ :=
  isCardinalPresentable_obj_of_cell d.shortCell κ (hasCardinalLT_shortCell d κ hc) hgen hX j

/-- The target of a short selected-cell presentation is `κ`-presentable under the standard base
and generator hypotheses. -/
lemma isCardinalPresentable_shortCell_target (d : SubcellDiagram h) (κ : Cardinal.{w})
    [Fact κ.IsRegular] [LocallySmall.{w} C] (hc : HasCardinalLT d.cells κ)
    (hgen : ∀ {A B : C} (p : A ⟶ B), I p →
      IsCardinalPresentable A κ ∧ IsCardinalPresentable B κ)
    (hX : IsCardinalPresentable (d.F.obj ⊥) κ) : IsCardinalPresentable d.target κ :=
  isCardinalPresentable_target_of_cell d.shortCell κ (hasCardinalLT_shortCell d κ hc) hgen hX

end

end SubcellDiagram

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape
