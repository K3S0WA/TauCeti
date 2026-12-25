/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.SmallObject.CellSubcomplex.Short
public import TauCeti.CategoryTheory.SmallObject.CellSubcomplex.FilteredConsumer

/-!
# Ordinary-import consumers of short selected-cell presentations

The nonidentity one-cell `Type` presentation checks direct cell membership, index shortness and
presentability of the flattened target.
-/

public section

namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.CellPresentationType

open CategoryTheory Limits
open SubcellDiagram

/-- The flattened total one-cell arrow is an actual cell composite. -/
lemma total_flattenedCell_mem : transfiniteCompositions.{0} (pushouts typeGenerator.{0})
    (total (h := typeGeneratorArrowCell.{0})).arrow :=
  transfiniteCompositionsOfShape_le_transfiniteCompositions _ _ _
    (flattenedCell (total (h := typeGeneratorArrowCell.{0}))).mem

/-- The flattened total one-cell index is finite. -/
lemma total_flattenedIndex_short : HasCardinalLT
    (Concatenation.Index (fun j ↦
      ((total (h := typeGeneratorArrowCell.{0})).innerPresentation j).index)) Cardinal.aleph0.{0} :=
  hasCardinalLT_flattenedIndex _ _ total_bounded.cells

/-- The flattened total one-cell target is finitely presentable. -/
lemma total_flattenedCell_target : IsCardinalPresentable
    (total (h := typeGeneratorArrowCell.{0})).target Cardinal.aleph0.{0} :=
  isCardinalPresentable_flattenedCell_target _ _ total_bounded typeGenerator_presentable

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.CellPresentationType
