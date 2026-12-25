/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.SmallObject.CellSubcomplex.Filtered
public import TauCeti.CategoryTheory.SmallObject.CellSubcomplex.UnionConsumer

/-!
# Ordinary-import consumers of filtered-union comparison

The singleton total family of the nonidentity one-cell `Type` presentation exercises generic
attachment transport, member-to-union maps, arrow colimit introduction and elimination, and the
canonical cocone to the total presentation.
-/

public section

namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.CellPresentationType

open CategoryTheory Limits
open SubcellDiagram

/-- The attachment of the total subdiagram at its bottom cell. -/
@[expose]
noncomputable def totalBaseAttachment :=
  (SubcellDiagram.total (h := typeGeneratorArrowCell.{0})).attachment ⊥
    typeGeneratorArrowCell_bot_not_isMax (Set.mem_univ _)

/-- The generic under-category square of the bottom attachment is a pushout. -/
lemma totalBaseAttachment_underSquare :
    (Attachment.underSquareOf totalFamily typeGeneratorArrowCell_bot_not_isMax ⟨PUnit.unit⟩
      (Set.mem_univ _) totalBaseAttachment).IsPushout :=
  Attachment.underSquareOf_isPushout _ _ _ _ _

/-- The bottom attachment becomes a pushout in the singleton total union. -/
lemma totalBaseAttachment_unionPushout : IsPushout
    (totalBaseAttachment.attaching ≫
      colimit.ι (Staged.stage (stagedData totalFamily) ⊥) ⟨PUnit.unit⟩)
    totalBaseAttachment.generator ((union totalFamily).F.map (homOfLE (Order.le_succ ⊥)))
    (totalBaseAttachment.inclusion ≫
      colimit.ι (Staged.stage (stagedData totalFamily) (Order.succ ⊥)) ⟨PUnit.unit⟩) :=
  union_isPushout_of totalFamily typeGeneratorArrowCell_bot_not_isMax ⟨PUnit.unit⟩
    (Set.mem_univ _) totalBaseAttachment

/-- The canonical total inclusion has the original stages. -/
lemma total_toTotal_stages : (toTotal (SubcellDiagram.total
    (h := typeGeneratorArrowCell.{0}))).stages = 𝟙 _ := by
  rw [toTotal_stages]
  rfl

/-- The total inclusion is natural over the singleton union inclusion. -/
lemma total_toTotal_naturality :
    (unionHom totalFamily ⟨PUnit.unit⟩).target ≫ targetToOriginal (union totalFamily) =
      targetToOriginal (SubcellDiagram.total (h := typeGeneratorArrowCell.{0})) :=
  targetToOriginal_naturality _

/-- The singleton member-to-union bottom stage map computes by the staged colimit inclusion. -/
lemma total_unionHom_bot : (unionHom totalFamily ⟨PUnit.unit⟩).stages.app ⊥ =
    colimit.ι (Staged.stage (stagedData totalFamily) ⊥) ⟨PUnit.unit⟩ := by
  rw [unionHom_stages_app]

/-- The singleton union cocone has the canonical member map. -/
lemma total_unionCocone_member : (unionCocone totalFamily).ι.app ⟨PUnit.unit⟩ =
    unionHom totalFamily ⟨PUnit.unit⟩ := by rw [unionCocone_ι_app]

/-- The singleton union is a colimit in the arrow category. -/
noncomputable def total_unionArrow_colimit : IsColimit (unionArrowCocone totalFamily) :=
  unionArrowIsColimit _

/-- The singleton arrow colimit has the expected descent/factorization elimination rule. -/
lemma total_unionArrow_colimit_fac (s : Cocone (totalFamily ⋙ arrowFunctor)) (a : Discrete PUnit) :
    (unionArrowCocone totalFamily).ι.app a ≫ total_unionArrow_colimit.desc s = s.ι.app a :=
  total_unionArrow_colimit.fac s a

/-- The canonical original cocone has the total-inclusion arrow at the singleton member. -/
lemma total_originalArrowCocone_member : (originalArrowCocone totalFamily).ι.app ⟨PUnit.unit⟩ =
    arrowFunctor.map (toTotal (h := typeGeneratorArrowCell.{0})
      (SubcellDiagram.total (h := typeGeneratorArrowCell.{0}))) := by
  rw [originalArrowCocone_ι_app]
  rfl

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.CellPresentationType
