/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
public import Mathlib.Order.Shrink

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

end CategoryTheory.MorphismProperty
