/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.SmallObject.CellSubcomplex.Filtered
public import TauCeti.CategoryTheory.SmallObject.CellSubcomplex.UnionConsumer

/-!
# Ordinary-import consumers of bounded selected-cell diagrams

The nonidentity one-cell `Type` presentation checks the arrow-functor, total-inclusion and
filtered arrow-colimit APIs.
-/

public section

namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.CellPresentationType

open CategoryTheory Limits
open SubcellDiagram

/-- The total one-cell subdiagram is finitely bounded. -/
lemma total_bounded : Bounded Cardinal.aleph0.{0} (total (h := typeGeneratorArrowCell.{0})) where
  cells := by
    change HasCardinalLT (Set.univ : Set (Shrink.{0} (Fin 2))) Cardinal.aleph0.{0}
    have hJ : HasCardinalLT (Shrink.{0} (Fin 2)) Cardinal.aleph0.{0} :=
      (hasCardinalLT_iff_of_equiv (equivShrink.{0} (Fin 2)) Cardinal.aleph0.{0}).1
        (hasCardinalLT_of_finite (Fin 2) _ le_rfl)
    exact hJ.of_injective _ Subtype.val_injective
  bottom := by
    let _ : IsCardinalPresentable PEmpty.{1} Cardinal.aleph0.{0} :=
      (Types.isCardinalPresentable_iff Cardinal.aleph0.{0}).2
        (hasCardinalLT_of_finite _ _ le_rfl)
    exact isCardinalPresentable_of_iso typeGeneratorArrowCell.{0}.isoBot.symm _

/-- The arrow functor recovers the nonidentity generator on the total presentation. -/
lemma total_arrowFunctor : arrowFunctor.obj (total (h := typeGeneratorArrowCell.{0})) =
    Arrow.mk (total (h := typeGeneratorArrowCell.{0})).arrow := rfl

/-- The total inclusion has the original stage map. -/
lemma total_toTotal_stages : (toTotal (total (h := typeGeneratorArrowCell.{0}))).stages =
    (total (h := typeGeneratorArrowCell.{0})).toOriginal := rfl

/-- The singleton total family has a colimiting arrow cocone. -/
noncomputable def total_unionArrowColimit : IsColimit (unionArrowCocone totalFamily) :=
  unionArrowIsColimit totalFamily

/-- The canonical union inclusion has the expected bottom stage. -/
lemma total_toUnion_stages : (toUnion totalFamily ⟨PUnit.unit⟩).stages.app ⊥ =
    colimit.ι (Staged.stage (stagedData totalFamily) ⊥) ⟨PUnit.unit⟩ := rfl

/-- The singleton total family presents the nonidentity generator in the arrow category. -/
noncomputable def total_originalArrowColimit : IsColimit (originalArrowCocone totalFamily) := by
  let a : Discrete PUnit.{1} := ⟨PUnit.unit⟩
  let ht : IsTerminal a := IsTerminal.ofUniqueHom
    (fun b ↦ ⟨Subsingleton.elim b.as PUnit.unit⟩) (fun _ _ ↦ Subsingleton.elim _ _)
  let _ : IsIso (colimit.ι (Staged.stage (stagedData totalFamily) ⊥) a) :=
    (colimit.isColimit _).isIso_ι_app_of_isTerminal _ ht
  let _ : IsIso (colimit.ι (totalFamily ⋙ targets) a) :=
    (colimit.isColimit _).isIso_ι_app_of_isTerminal _ ht
  let _ : IsIso ((union totalFamily).toOriginal.app ⊥) := by
    let _ : IsIso (colimit.ι (Staged.stage (stagedData totalFamily) ⊥) a ≫
        (union totalFamily).toOriginal.app ⊥) := by
      change IsIso (colimit.ι (Staged.stage (stagedData totalFamily) ⊥) a ≫
        (unionToOriginal totalFamily).app ⊥)
      rw [unionToOriginal_ι]
      change IsIso ((total (h := typeGeneratorArrowCell.{0})).toOriginal.app ⊥)
      exact IsIso.id _
    exact IsIso.of_isIso_comp_left
      (colimit.ι (Staged.stage (stagedData totalFamily) ⊥) a)
      ((union totalFamily).toOriginal.app ⊥)
  let _ : IsIso (targetToOriginal (union totalFamily)) := by
    have hc := targetToOriginal_naturality (toUnion totalFamily a)
    rw [toUnion_target] at hc
    let _ : IsIso (colimit.ι (totalFamily ⋙ targets) a ≫
        targetToOriginal (union totalFamily)) := by
      rw [hc]
      change IsIso (targetToOriginal (total (h := typeGeneratorArrowCell.{0})))
      rw [targetToOriginal_total]
      exact IsIso.id _
    exact IsIso.of_isIso_comp_left (colimit.ι (totalFamily ⋙ targets) a)
      (targetToOriginal (union totalFamily))
  exact originalArrowIsColimit_of_isIso totalFamily

/-- The original target cocone of the singleton total family. -/
noncomputable def total_originalTargetCocone : Cocone (totalFamily ⋙ targets) :=
  originalTargetCocone totalFamily

/-- The componentwise constructor also gives the singleton original-arrow colimit. -/
noncomputable def total_originalArrowColimit_components :
    IsColimit (originalArrowCocone totalFamily) := by
  let a : Discrete PUnit.{1} := ⟨PUnit.unit⟩
  let ht : IsTerminal a := IsTerminal.ofUniqueHom
    (fun b ↦ ⟨Subsingleton.elim b.as PUnit.unit⟩) (fun _ _ ↦ Subsingleton.elim _ _)
  have hbot : IsColimit (originalCocone totalFamily ⊥) := by
    refine IsColimit.ofIsoColimit (colimitOfDiagramTerminal ht _) (Cocone.ext (Iso.refl _) ?_)
    rintro ⟨b⟩
    cases b
    change 𝟙 (typeGeneratorArrowCell.{0}.F.obj ⊥) = 𝟙 _
    rfl
  have htgt : IsColimit (originalTargetCocone totalFamily) := by
    refine IsColimit.ofIsoColimit (colimitOfDiagramTerminal ht _) (Cocone.ext (Iso.refl _) ?_)
    rintro ⟨b⟩
    cases b
    change 𝟙 PUnit.{1} ≫ 𝟙 PUnit.{1} = 𝟙 PUnit.{1}
    exact Category.comp_id _
  exact originalArrowIsColimit_of_component_colimits totalFamily hbot htgt

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.CellPresentationType
