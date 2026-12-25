/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.SmallObject.CellSubcomplex.Union
public import TauCeti.CategoryTheory.SmallObject.CellSubcomplex.ReindexingConsumer

/-!
# Ordinary-import consumers of filtered selected-cell unions

Singleton filtered families of the empty and total subdiagrams of the nonidentity one-cell `Type`
presentation exercise union selection, staged computation, attachments, and cell membership.
-/

public section

namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.CellPresentationType

open CategoryTheory Limits
open SubcellDiagram

/-- The singleton filtered family containing the total one-cell subdiagram. -/
@[expose]
noncomputable def totalFamily : Discrete PUnit.{1} ⥤ SubcellDiagram typeGeneratorArrowCell.{0} :=
  Functor.fromPUnit (SubcellDiagram.total (h := typeGeneratorArrowCell.{0}))

/-- The singleton filtered family containing the empty one-cell subdiagram. -/
@[expose]
noncomputable def emptyFamily : Discrete PUnit.{1} ⥤ SubcellDiagram typeGeneratorArrowCell.{0} :=
  Functor.fromPUnit (SubcellDiagram.empty (h := typeGeneratorArrowCell.{0}))

/-- Computation of the total singleton family. -/
@[simp] lemma totalFamily_obj : totalFamily.obj ⟨PUnit.unit⟩ =
    SubcellDiagram.total (h := typeGeneratorArrowCell.{0}) := rfl

/-- Computation of the empty singleton family. -/
@[simp] lemma emptyFamily_obj : emptyFamily.obj ⟨PUnit.unit⟩ =
    SubcellDiagram.empty (h := typeGeneratorArrowCell.{0}) := rfl

/-- The total singleton union selects every cell. -/
lemma total_union_cells : (union totalFamily).cells = Set.univ := by
  ext j
  simp only [union_cells, Set.mem_univ, iff_true]
  exact ⟨⟨PUnit.unit⟩, Set.mem_univ _⟩

/-- The empty singleton union selects no cells. -/
lemma empty_union_cells : (union emptyFamily).cells = ∅ := by
  ext j
  constructor
  · intro hj
    obtain ⟨a, ha⟩ := mem_unionCells.1 hj
    change j ∈ (∅ : Set (Shrink.{0} (Fin 2))) at ha
    exact ha
  · intro hj
    exact hj.elim

/-- The bottom cell is selected in the total singleton union. -/
lemma total_union_selected : ⊥ ∈ (union totalFamily).cells := by
  rw [union_cells, mem_unionCells]
  exact ⟨⟨PUnit.unit⟩, Set.mem_univ _⟩

/-- The total singleton union is an actual cell composite. -/
lemma total_union_arrow_mem : transfiniteCompositions.{0} (pushouts typeGenerator.{0})
    (union totalFamily).arrow := arrow_union_mem _

/-- The empty singleton union is an actual cell composite. -/
lemma empty_union_arrow_mem : transfiniteCompositions.{0} (pushouts typeGenerator.{0})
    (union emptyFamily).arrow := arrow_union_mem _

/-- The selected attachment of the total singleton union at its bottom cell. -/
@[expose]
noncomputable def totalUnionAttachment :=
  unionAttachment totalFamily typeGeneratorArrowCell_bot_not_isMax ⟨PUnit.unit⟩ (Set.mem_univ _)

/-- The selected union attachment uses the original generator. -/
lemma totalUnionAttachment_generator : typeGenerator.{0} totalUnionAttachment.generator :=
  totalUnionAttachment.generator_mem

/-- The selected union attachment has the staged union pushout square. -/
lemma totalUnionAttachment_sub : IsPushout totalUnionAttachment.attaching
    totalUnionAttachment.generator ((union totalFamily).F.map (homOfLE (Order.le_succ ⊥)))
    totalUnionAttachment.inclusion := totalUnionAttachment.sub

/-- The selected union attachment retains its original pushout square. -/
lemma totalUnionAttachment_original : IsPushout
    (totalUnionAttachment.attaching ≫ (union totalFamily).toOriginal.app ⊥)
    totalUnionAttachment.generator (typeGeneratorArrowCell.{0}.F.map (homOfLE (Order.le_succ ⊥)))
    (totalUnionAttachment.inclusion ≫ (union totalFamily).toOriginal.app (Order.succ ⊥)) :=
  totalUnionAttachment.original

/-- The empty union has the public staged cocone computation. -/
lemma empty_union_incl : (union emptyFamily).incl.app ⊥ =
    Staged.inclApp (stagedData emptyFamily) ⊥ := by rw [union_incl_app]

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.CellPresentationType
