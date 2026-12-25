/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.SmallObject.CellSubcomplex.Short
public import TauCeti.CategoryTheory.SmallObject.CellSubcomplex.ReindexingConsumer

/-!
# Ordinary-import consumers of short selected-cell presentations

The total and empty subdiagrams of the nonidentity one-cell `Type` presentation have short cell
presentations, finite essential indices, and finitely presentable stages and targets.
-/

public section

namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.CellPresentationType

open CategoryTheory Limits
open SubcellDiagram

universe w

/-- The short presentation of the total one-cell subdiagram. -/
@[expose]
noncomputable def totalShortCell :=
  (SubcellDiagram.total (h := typeGeneratorArrowCell.{w})).shortCell

/-- The bottom stage of the concrete presentation is finitely presentable through its bottom
isomorphism. -/
lemma typeGeneratorArrowCellBottomPresentable : IsCardinalPresentable
    (typeGeneratorArrowCell.{w}.F.obj ⊥) Cardinal.aleph0.{w} := by
  let _ : IsCardinalPresentable PEmpty.{w + 1} Cardinal.aleph0.{w} :=
    (Types.isCardinalPresentable_iff Cardinal.aleph0.{w}).2
      (hasCardinalLT_of_finite _ _ le_rfl)
  exact isCardinalPresentable_of_iso typeGeneratorArrowCell.isoBot.symm _

/-- The total short presentation is a presentation of the total selected-cell arrow. -/
lemma totalShortCell_mem : transfiniteCompositionsOfShape (pushouts typeGenerator.{w})
    (Concatenation.Index (BlockIndex (SubcellDiagram.total (h := typeGeneratorArrowCell.{w}))))
    (SubcellDiagram.total (h := typeGeneratorArrowCell.{w})).arrow :=
  arrow_shortCell_mem _

/-- The total one-cell selection is finite, hence its short index is finite. -/
lemma totalShortCell_finite : HasCardinalLT
    (Concatenation.Index (BlockIndex (SubcellDiagram.total (h := typeGeneratorArrowCell.{w}))))
    Cardinal.aleph0.{w} :=
  hasCardinalLT_shortCell _ _ (hasCardinalLT_of_finite _ _ le_rfl)

/-- The empty short presentation is an actual length-zero-cell composite after flattening. -/
lemma emptyShortCell_mem : transfiniteCompositionsOfShape (pushouts typeGenerator.{w})
    (Concatenation.Index (BlockIndex (SubcellDiagram.empty (h := typeGeneratorArrowCell.{w}))))
    (SubcellDiagram.empty (h := typeGeneratorArrowCell.{w})).arrow :=
  arrow_shortCell_mem _

/-- The empty selection has a finite short index. -/
lemma emptyShortCell_finite : HasCardinalLT
    (Concatenation.Index (BlockIndex (SubcellDiagram.empty (h := typeGeneratorArrowCell.{w}))))
    Cardinal.aleph0.{w} :=
  hasCardinalLT_shortCell _ _ (hasCardinalLT_of_finite _ _ le_rfl)

/-- The target of the total short presentation is finitely presentable. -/
lemma totalShortCell_targetPresentable : IsCardinalPresentable
    (SubcellDiagram.total (h := typeGeneratorArrowCell.{w})).target Cardinal.aleph0.{w} :=
  isCardinalPresentable_shortCell_target _ _ (hasCardinalLT_of_finite _ _ le_rfl)
    typeGenerator_presentable typeGeneratorArrowCellBottomPresentable

/-- The target of the empty short presentation is finitely presentable. -/
lemma emptyShortCell_targetPresentable : IsCardinalPresentable
    (SubcellDiagram.empty (h := typeGeneratorArrowCell.{w})).target Cardinal.aleph0.{w} :=
  isCardinalPresentable_shortCell_target _ _ (hasCardinalLT_of_finite _ _ le_rfl)
    typeGenerator_presentable typeGeneratorArrowCellBottomPresentable

/-- Every stage of the total short presentation is finitely presentable. -/
lemma totalShortCell_objPresentable (j : Concatenation.Index
    (BlockIndex (SubcellDiagram.total (h := typeGeneratorArrowCell.{w})))) :
    IsCardinalPresentable (totalShortCell.{w}.F.obj j) Cardinal.aleph0.{w} :=
  isCardinalPresentable_shortCell_obj _ _ (hasCardinalLT_of_finite _ _ le_rfl)
    typeGenerator_presentable typeGeneratorArrowCellBottomPresentable j

/-- The bottom cell is active in the total presentation. -/
lemma total_activeCells_bot : ⊥ ∈ ActiveCells (SubcellDiagram.total
    (h := typeGeneratorArrowCell.{w})) :=
  ⟨Set.mem_univ _, typeGeneratorArrowCell_bot_not_isMax⟩

/-- The active bottom block of the total presentation has two stages. -/
lemma total_blockIndex_bot : BlockIndex (SubcellDiagram.total
    (h := typeGeneratorArrowCell.{w})) ⊥ = Shrink.{w} (Fin 2) :=
  blockIndex_of_mem _ total_activeCells_bot

/-- A block presentation is an actual cell presentation of its transition. -/
lemma total_blockCell_bot_mem : transfiniteCompositionsOfShape (pushouts typeGenerator.{w})
    (BlockIndex (SubcellDiagram.total (h := typeGeneratorArrowCell.{w})) ⊥)
    ((SubcellDiagram.total (h := typeGeneratorArrowCell.{w})).F.map
      (homOfLE (Order.le_succ ⊥))) :=
  ((SubcellDiagram.total (h := typeGeneratorArrowCell.{w})).blockCell ⊥).mem

/-- The essential-stage nonbottom assignment has the two public interval bounds. -/
lemma nextNonbot_bounds {J : Type w} [LinearOrder J] [SuccOrder J] [OrderBot J]
    [WellFoundedLT J] {K : J → Type w} [∀ j, LinearOrder (K j)] [∀ j, SuccOrder (K j)]
    [∀ j, OrderBot (K j)] [∀ j, WellFoundedLT (K j)] (q : Concatenation.Index K)
    (hq : ¬IsMax q) : q.val < (Concatenation.nextNonbot q hq).val ∧
      (Concatenation.nextNonbot q hq).val ≤ (Order.succ q).val :=
  ⟨Concatenation.nextNonbot_gt q hq, Concatenation.nextNonbot_le_succ q hq⟩

/-- The optional essential-stage map has both public elimination rules. -/
lemma essentialToOptionNonbot_elim {J : Type w} [LinearOrder J] [SuccOrder J] [OrderBot J]
    [WellFoundedLT J] {K : J → Type w} [∀ j, LinearOrder (K j)] [∀ j, SuccOrder (K j)]
    [∀ j, OrderBot (K j)] [∀ j, WellFoundedLT (K j)] (q : Concatenation.Index K) :
    (¬IsMax q → ∃ p, Concatenation.essentialToOptionNonbot q = some p) ∧
      (IsMax q → Concatenation.essentialToOptionNonbot q = none) := by
  constructor
  · intro hq
    exact ⟨Concatenation.nextNonbot q hq,
      Concatenation.essentialToOptionNonbot_of_not_isMax q hq⟩
  · exact Concatenation.essentialToOptionNonbot_of_isMax q

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.CellPresentationType
