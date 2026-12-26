/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.SmallObject.CellSubcomplex.Prefix

/-!
# Bounded generic strict selected-cell objects

This file records the closure properties of boundedness used in the small-subcomplex induction.
Small filtered staged unions are bounded by the union of the selected cell sets and by the small
colimit of the bottom objects.
-/

public section

namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram

open CategoryTheory Limits

universe wα wJ w v u

variable {C : Type u} [Category.{v} C] {I : MorphismProperty C}
variable {J : Type wJ} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
variable {X Y : C} {f : X ⟶ Y} {h : (pushouts I).TransfiniteCompositionOfShape J f}
variable {G : ∀ (j : J) (_hj : ¬IsMax j), Attachment (I := I)
  (SubcellDiagram.total (h := h)).toOriginal (homOfLE (Order.le_succ j))}

namespace StrictObjectG

/-- The empty strict object is bounded when the original bottom is presentable. -/
lemma bounded_empty (κ : Cardinal.{wJ}) [Fact κ.IsRegular]
    (hbot : IsCardinalPresentable (h.F.obj ⊥) κ) :
    Bounded κ (StrictObjectG.empty (h := h) (G := G)).toSubcell where
  cells := by
    change HasCardinalLT (∅ : Set J) κ
    exact hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out)
  bottom := hbot

variable {α : Type wα} [Category.{wα} α] [HasColimitsOfSize.{wα, wα} C]
variable [IsFiltered α]

omit [HasColimitsOfSize.{wα, wα} C] [IsFiltered α] in
/-- The cells of a filtered staged union are the union of the member cells. -/
lemma unionCells_eq_iUnion (D : α ⥤ StrictObjectG h G) :
    unionCells (D ⋙ StrictObjectG.forget) = ⋃ a, (D.obj a).toSubcell.cells := by
  ext j
  change (∃ a, j ∈ (D.obj a).toSubcell.cells) ↔ _
  simp only [Set.mem_iUnion]

/-- A small filtered staged union of bounded strict objects is bounded. -/
lemma bounded_union (κ : Cardinal.{wα}) [Fact κ.IsRegular]
    [LocallySmall.{wα} C] (D : α ⥤ StrictObjectG h G)
    (hα : HasCardinalLT (Arrow α) κ) (hD : ∀ a, Bounded κ (D.obj a).toSubcell) :
    Bounded κ (StrictObjectG.union D).toSubcell where
  cells := by
    rw [show (StrictObjectG.union D).toSubcell.cells = ⋃ a, (D.obj a).toSubcell.cells from
      unionCells_eq_iUnion D]
    exact hasCardinalLT_iUnion _ (hasCardinalLT_of_hasCardinalLT_arrow hα)
      (fun a ↦ (hD a).cells)
  bottom := by
    change IsCardinalPresentable (colimit (Staged.stage
      (stagedData (D ⋙ StrictObjectG.forget)) ⊥)) κ
    let _ (a : α) : IsCardinalPresentable
        ((Staged.stage (stagedData (D ⋙ StrictObjectG.forget)) ⊥).obj a) κ := (hD a).bottom
    exact isCardinalPresentable_of_isColimit _ (colimit.isColimit _) κ hα

end StrictObjectG

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram
