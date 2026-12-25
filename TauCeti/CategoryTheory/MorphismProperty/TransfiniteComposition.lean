/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
public import Mathlib.Order.Shrink
public import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Elementary facts about transfinite compositions

This module supplies the length-zero transfinite composition of an identity in the
universe-polymorphic closure `MorphismProperty.transfiniteCompositions`.
-/

public section

namespace CategoryTheory.MorphismProperty

universe w v u

variable {C : Type u} [Category.{v} C]

/-- An identity is a transfinite composition of length zero of arrows in any class. -/
lemma id_mem_transfiniteCompositions (P : MorphismProperty C) (X : C) :
    transfiniteCompositions.{w} P (𝟙 X) := by
  classical
  exact transfiniteCompositionsOfShape_le_transfiniteCompositions P (Shrink.{w} (Fin 1)) _
    ((TransfiniteCompositionOfShape.id P X).ofOrderIso
      (orderIsoShrink.{w} (Fin 1)).symm).mem

/-- Any isomorphism is a cell presentation of length zero. -/
noncomputable def ofIsIso (P : MorphismProperty C) {X Y : C} (f : X ⟶ Y) [IsIso f] :
    P.TransfiniteCompositionOfShape (Shrink.{w} (Fin 1)) f :=
  ((TransfiniteCompositionOfShape.id P X).ofOrderIso
    (orderIsoShrink.{w} (Fin 1)).symm).ofArrowIso
      (CategoryTheory.Arrow.isoMk' (𝟙 X) f (Iso.refl X) (asIso f))

/-- Every isomorphism is a transfinite composite of arrows in any class. -/
lemma isomorphisms_le_transfiniteCompositions (P : MorphismProperty C) :
    isomorphisms C ≤ transfiniteCompositions.{w} P := by
  intro X Y f hf
  let _ : IsIso f := hf
  exact transfiniteCompositionsOfShape_le_transfiniteCompositions P _ _ (ofIsIso P f).mem

end CategoryTheory.MorphismProperty
