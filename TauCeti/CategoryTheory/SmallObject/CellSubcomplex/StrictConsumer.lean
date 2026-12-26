/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.SmallObject.CellSubcomplex.Strict
public import TauCeti.CategoryTheory.SmallObject.CellSubcomplex.ReindexingConsumer

/-!
# Ordinary-import consumers of strict selected-cell objects

The nonidentity one-cell `Type` presentation checks strict total data, packaged attachments and
uniqueness of strict endomorphisms.
-/

public section

namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.CellPresentationType

open CategoryTheory Limits
open SubcellDiagram

/-- The total strict one-cell object. -/
@[expose]
noncomputable def totalStrictObject : StrictObject typeGeneratorArrowCell.{0} :=
  StrictObject.total

/-- The total strict bottom attaching map is the original attaching map. -/
lemma totalStrictObject_attaching : totalStrictObject.data.attaching ⊥
    typeGeneratorArrowCell_bot_not_isMax (Set.mem_univ _) =
      (totalAttachment (h := typeGeneratorArrowCell.{0}) ⊥
        typeGeneratorArrowCell_bot_not_isMax).attaching := rfl

/-- The packaged total strict attachment uses the original generator. -/
lemma totalStrictObject_generator_mem : typeGenerator.{0}
    (totalStrictObject.data.attachment typeGeneratorArrowCell_bot_not_isMax
      (Set.mem_univ _)).generator :=
  (totalStrictObject.data.attachment typeGeneratorArrowCell_bot_not_isMax
    (Set.mem_univ _)).generator_mem

/-- Strict endomorphisms of the total one-cell object are unique. -/
lemma totalStrictObject_hom_unique (m n : StrictHom totalStrictObject totalStrictObject) : m = n :=
  StrictHom.eq m n

/-- The singleton strict diagram. -/
@[expose]
noncomputable def singletonStrictDiagram : Discrete PUnit.{1} ⥤ StrictObject typeGeneratorArrowCell.{0} where
  obj _ := totalStrictObject
  map _ := 𝟙 _
  map_id _ := StrictHom.eq _ _
  map_comp _ _ := StrictHom.eq _ _

/-- The singleton member maps strictly to its union. -/
noncomputable def singletonStrictToUnion :
    StrictHom totalStrictObject (StrictObject.union singletonStrictDiagram) :=
  StrictHom.toUnion singletonStrictDiagram ⟨PUnit.unit⟩

/-- The singleton strict union covers and presents the original one-cell arrow. -/
noncomputable def singletonStrictOriginalArrowIsColimit :
    IsColimit (originalArrowCocone (singletonStrictDiagram ⋙ StrictObject.forget)) :=
  StrictObject.originalArrowIsColimitOfCoverage _
    (fun j _ => ⟨⟨PUnit.unit⟩, Set.mem_univ j⟩)

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.CellPresentationType
