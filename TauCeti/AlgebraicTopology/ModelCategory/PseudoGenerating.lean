/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Smith

/-!
# Simpson's pseudo-generating weak equivalences

A pseudo-generating pair consists of a generating class `I` for cofibrations and a class `K`
used to test weak equivalences after cellular extensions. This file exposes the cellular-square
witness and the resulting morphism property. The model-category construction and its filtered
presentation prerequisites are developed separately from the elementary introduction API.

## References

* C. Simpson, *Homotopy Theory of Higher Categories*, Section 9.9, condition (PG).
-/

public section

open CategoryTheory Limits

universe w v u

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]

/-- The data exhibiting Simpson's condition (PG) for a morphism `f`. The right vertical map is
`I`-injective and both horizontal maps are transfinite compositions of pushouts of maps in `K`. -/
structure PseudoGeneratingData (I K : MorphismProperty C) {X Y : C} (f : X ⟶ Y) where
  /-- The source of the injective approximation. -/
  source' : C
  /-- The target of the injective approximation. -/
  target' : C
  /-- The injective approximation of `f`. -/
  f' : source' ⟶ target'
  /-- The square from `f` to its approximation. -/
  square : CategoryTheory.Arrow.mk f ⟶ CategoryTheory.Arrow.mk f'
  /-- The right vertical map is `I`-injective. -/
  injective : I.rlp f'
  /-- The top horizontal map is cellular. -/
  left_cell : transfiniteCompositions.{w} (pushouts K) square.left
  /-- The bottom horizontal map is cellular. -/
  right_cell : transfiniteCompositions.{w} (pushouts K) square.right

namespace PseudoGeneratingData

variable {I K : MorphismProperty C} {X Y : C} {f : X ⟶ Y}

/-- An `I`-injective map has a pseudo-generating presentation with identity horizontal maps. -/
def ofInjective (hf : I.rlp f) : PseudoGeneratingData.{w} I K f where
  source' := X
  target' := Y
  f' := f
  square := 𝟙 _
  injective := hf
  left_cell := by
    simpa using
      (transfiniteCompositionsOfShape_le_transfiniteCompositions (pushouts K)
        (Shrink.{w} (Fin 1)) _
        (TransfiniteCompositionOfShape.ofOrderIso
          (TransfiniteCompositionOfShape.id (pushouts K) X)
          (orderIsoShrink.{w} (Fin 1)).symm).mem)
  right_cell := by
    simpa using
      (transfiniteCompositionsOfShape_le_transfiniteCompositions (pushouts K)
        (Shrink.{w} (Fin 1)) _
        (TransfiniteCompositionOfShape.ofOrderIso
          (TransfiniteCompositionOfShape.id (pushouts K) Y)
          (orderIsoShrink.{w} (Fin 1)).symm).mem)

/-- Extract the right vertical map and its `I`-injectivity proof. -/
lemma injective_f' (d : PseudoGeneratingData.{w} I K f) : I.rlp d.f' := d.injective

end PseudoGeneratingData

/-- Simpson's pseudo-generating weak equivalences: a map admits a square with cellular horizontal
maps whose right vertical map is `I`-injective. -/
def pseudoGeneratingWeakEquivalences (I K : MorphismProperty C) : MorphismProperty C :=
  fun _ _ f ↦ Nonempty (PseudoGeneratingData.{w} I K f)

namespace pseudoGeneratingWeakEquivalences

variable {I K : MorphismProperty C} {X Y : C} {f : X ⟶ Y}

/-- Introduce a pseudo-generating weak equivalence from its named cellular-square data. -/
lemma of (d : PseudoGeneratingData.{w} I K f) : pseudoGeneratingWeakEquivalences.{w} I K f := ⟨d⟩

/-- Eliminate a pseudo-generating weak equivalence into its named cellular-square data. -/
lemma data (hf : pseudoGeneratingWeakEquivalences.{w} I K f) :
    Nonempty (PseudoGeneratingData.{w} I K f) := hf

end pseudoGeneratingWeakEquivalences

/-- The defining existential form of Simpson's condition (PG). -/
lemma pseudoGeneratingWeakEquivalences_iff {I K : MorphismProperty C} {X Y : C} (f : X ⟶ Y) :
    pseudoGeneratingWeakEquivalences.{w} I K f ↔
      ∃ (X' Y' : C) (f' : X' ⟶ Y') (sq : CategoryTheory.Arrow.mk f ⟶ CategoryTheory.Arrow.mk f'),
        I.rlp f' ∧ transfiniteCompositions.{w} (pushouts K) sq.left ∧
          transfiniteCompositions.{w} (pushouts K) sq.right := by
  constructor
  · rintro ⟨d⟩
    exact ⟨d.source', d.target', d.f', d.square, d.injective, d.left_cell, d.right_cell⟩
  · rintro ⟨X', Y', f', sq, hf', hl, hr⟩
    exact .of ⟨X', Y', f', sq, hf', hl, hr⟩

/-- Every `I`-injective map is a pseudo-generating weak equivalence, using identity horizontal
maps in the defining square. -/
lemma rlp_le_pseudoGeneratingWeakEquivalences (I K : MorphismProperty C) :
    I.rlp ≤ pseudoGeneratingWeakEquivalences.{w} I K := by
  intro X Y f hf
  exact .of (PseudoGeneratingData.ofInjective hf)

end CategoryTheory.MorphismProperty
