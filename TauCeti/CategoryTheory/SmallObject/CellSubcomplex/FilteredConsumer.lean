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

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.CellPresentationType
