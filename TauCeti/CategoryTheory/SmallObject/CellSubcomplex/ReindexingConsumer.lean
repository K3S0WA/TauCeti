/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.SmallObject.CellSubcomplex.Reindexing

/-!
# Ordinary-import consumers of selected-cell cutoff reindexing

Concrete cutoff computations for the nonidentity one-cell presentation in `Type`, including the
empty and total selected-cell diagrams and a selected attachment with both pushout squares.
-/

public section

namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape

open CategoryTheory Limits

namespace CellPresentationType

universe w

/-- The bottom stage of the top cutoff of the concrete one-cell presentation. -/
@[expose]
noncomputable def typeGeneratorCutoffBot : Set.Iic (⊤ : Shrink.{w} (Fin 2)) :=
  ⟨⊥, show (⊥ : Shrink.{w} (Fin 2)) ≤ ⊤ from le_top⟩

/-- The concrete cutoff bottom computes to the ambient bottom. -/
@[simp] lemma typeGeneratorCutoffBot_val :
    (typeGeneratorCutoffBot.{w}).val = (⊥ : Shrink.{w} (Fin 2)) := rfl

/-- The total one-cell diagram has a non-maximal bottom stage. -/
lemma typeGeneratorArrowCell_bot_not_isMax :
    ¬IsMax (⊥ : Shrink.{w} (Fin 2)) := by
  rw [not_isMax_iff]
  refine ⟨orderIsoShrink.{w} (Fin 2) 1, ?_⟩
  change equivShrink.{w} (Fin 2) 0 < equivShrink.{w} (Fin 2) 1
  exact equivShrink_lt_equivShrink.2 (by decide)

/-- The concrete cutoff bottom is non-maximal. -/
lemma typeGeneratorCutoffBot_not_isMax : ¬IsMax typeGeneratorCutoffBot.{w} := by
  rw [not_isMax_iff]
  refine ⟨⟨orderIsoShrink.{w} (Fin 2) 1,
    show orderIsoShrink.{w} (Fin 2) 1 ≤ ⊤ from le_top⟩, ?_⟩
  change equivShrink.{w} (Fin 2) 0 < equivShrink.{w} (Fin 2) 1
  exact equivShrink_lt_equivShrink.2 (by decide)

/-- The chosen attachment at the selected bottom of the total top cutoff. -/
@[expose]
noncomputable def typeGeneratorTotalCutoffAttachment :=
  (SubcellDiagram.total (h := typeGeneratorArrowCell.{w})).cutoffAttachment ⊤
    typeGeneratorCutoffBot.{w} typeGeneratorCutoffBot_not_isMax (Set.mem_univ _)

/-- The top cutoff of the empty one-cell subdiagram is a cell composite. -/
lemma empty_typeGenerator_cutoffConsumer :
    transfiniteCompositions.{w} (pushouts typeGenerator.{w})
      ((SubcellDiagram.empty (h := typeGeneratorArrowCell.{w})).cutoff ⊤).arrow :=
  SubcellDiagram.arrow_cutoff_mem _ _

/-- The top cutoff of the total one-cell subdiagram is a cell composite. -/
lemma total_typeGenerator_cutoffConsumer :
    transfiniteCompositions.{w} (pushouts typeGenerator.{w})
      ((SubcellDiagram.total (h := typeGeneratorArrowCell.{w})).cutoff ⊤).arrow :=
  SubcellDiagram.arrow_cutoff_mem _ _

/-- The total cutoff has the original generator at its selected bottom transition. -/
lemma total_typeGenerator_cutoffSelectedGenerator :
    typeGenerator.{w} (typeGeneratorTotalCutoffAttachment.{w}).generator :=
  (typeGeneratorTotalCutoffAttachment.{w}).generator_mem

/-- The selected cutoff attachment retains its subdiagram pushout square. -/
lemma total_typeGenerator_cutoffSelectedSub :
    IsPushout (typeGeneratorTotalCutoffAttachment.{w}).attaching
      (typeGeneratorTotalCutoffAttachment.{w}).generator
      (((SubcellDiagram.total (h := typeGeneratorArrowCell.{w})).cutoff ⊤).F.map
        (homOfLE (Order.le_succ typeGeneratorCutoffBot.{w})))
      (typeGeneratorTotalCutoffAttachment.{w}).inclusion :=
  (typeGeneratorTotalCutoffAttachment.{w}).sub

/-- The selected cutoff attachment retains its original pushout square. -/
lemma total_typeGenerator_cutoffSelectedOriginal :
    IsPushout
      ((typeGeneratorTotalCutoffAttachment.{w}).attaching ≫
        ((SubcellDiagram.total (h := typeGeneratorArrowCell.{w})).cutoff ⊤).toOriginal.app
          typeGeneratorCutoffBot.{w})
      (typeGeneratorTotalCutoffAttachment.{w}).generator
      ((typeGeneratorArrowCell.{w}.iic ⊤).F.map
        (homOfLE (Order.le_succ typeGeneratorCutoffBot.{w})))
      ((typeGeneratorTotalCutoffAttachment.{w}).inclusion ≫
        ((SubcellDiagram.total (h := typeGeneratorArrowCell.{w})).cutoff ⊤).toOriginal.app
          (Order.succ typeGeneratorCutoffBot.{w})) :=
  (typeGeneratorTotalCutoffAttachment.{w}).original

/-- The bottom cocone leg of the empty top cutoff computes to the original bottom. -/
lemma empty_typeGenerator_cutoffBottom :
    ((SubcellDiagram.empty (h := typeGeneratorArrowCell.{w})).cutoff ⊤).incl.app ⊥ =
      (SubcellDiagram.empty (h := typeGeneratorArrowCell.{w})).F.map
        (homOfLE (bot_le : (⊥ : Shrink.{w} (Fin 2)) ≤ ⊤)) := by
  rw [SubcellDiagram.cutoff_incl_app]

end CellPresentationType

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape
