/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.CategoryTheory.SmallObject.CellSubcomplex
/-!
# Ordinary-import consumers of selected-cell flattening
Ordinary-import applications of generic and selected-cell flattening to a concrete one-cell
presentation in `Type`.
-/
public section
namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape

open CategoryTheory Limits

namespace CellPresentationType

/-- Generic idempotence applied to the total diagram of the concrete one-cell presentation. -/
lemma total_typeGenerator_flatteningConsumer :
    transfiniteCompositions.{w} (pushouts typeGenerator.{w})
      (SubcellDiagram.total (h := typeGeneratorArrowCell.{w})).arrow :=
  Concatenation.mem_transfiniteCompositions_of_iterated (pushouts typeGenerator.{w})
    (SubcellDiagram.total (h := typeGeneratorArrowCell.{w})).cellChain

/-- The selected-cell consequence applied to the same concrete total diagram. -/
lemma total_typeGenerator_selectedCellConsumer :
    transfiniteCompositions.{w} (pushouts typeGenerator.{w})
      (SubcellDiagram.total (h := typeGeneratorArrowCell.{w})).arrow :=
  (SubcellDiagram.total (h := typeGeneratorArrowCell.{w})).arrow_mem

end CellPresentationType

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape
