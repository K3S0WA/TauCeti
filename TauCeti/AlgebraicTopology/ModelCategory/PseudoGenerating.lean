/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Smith
public import TauCeti.CategoryTheory.MorphismProperty.TransfiniteComposition

/-!
# Simpson's pseudo-generating weak equivalences

For classes `I` and `K`, a pseudo-generating weak equivalence is a map admitting a square to a
map in `I.rlp`, with both horizontal maps transfinite compositions of pushouts of maps in `K`.
The existential data are exposed by `PseudoGeneratingData`. This file also records the elementary
fact that every map in `I.rlp` is such a weak equivalence, using identity horizontal maps.

## References

* C. Simpson, *Homotopy Theory of Higher Categories*, §9.9, condition (PG).
-/

public section

namespace CategoryTheory.MorphismProperty

open CategoryTheory Limits

universe w v u

variable {C : Type u} [Category.{v} C]

/-- The data exhibiting a map `f` as a pseudo-generating weak equivalence for `I` and `K`.
The target arrow is not required to have a definitionally equal source or target: commutativity
of `square` is exactly the compatibility required by Simpson's condition (PG). -/
structure PseudoGeneratingData (I K : MorphismProperty C) {X Y : C} (f : X ⟶ Y) where
  /-- The arrow in `I.rlp` at the right of the pseudo-generating square. -/
  target : CategoryTheory.Arrow C
  /-- The pseudo-generating square. -/
  square : CategoryTheory.Arrow.mk f ⟶ target
  /-- The right vertical arrow has the right lifting property with respect to `I`. -/
  target_mem : I.rlp target.hom
  /-- The top horizontal map is a transfinite composite of pushouts of maps in `K`. -/
  left_mem : transfiniteCompositions.{w} (pushouts K) square.left
  /-- The bottom horizontal map is a transfinite composite of pushouts of maps in `K`. -/
  right_mem : transfiniteCompositions.{w} (pushouts K) square.right

/-- Simpson's pseudo-generating weak equivalences determined by `I` and `K`. -/
@[pp_with_univ]
def pseudoGeneratingWeakEquivalences (I K : MorphismProperty C) : MorphismProperty C :=
  fun _ _ f ↦ Nonempty (PseudoGeneratingData.{w} I K f)

namespace PseudoGeneratingData

variable {I K : MorphismProperty C} {X Y : C} {f : X ⟶ Y}

/-- Introduce a pseudo-generating weak equivalence from its named data. -/
lemma mem (d : PseudoGeneratingData.{w} I K f) :
    pseudoGeneratingWeakEquivalences.{w} I K f :=
  ⟨d⟩

/-- Eliminate a pseudo-generating weak equivalence into a square with the required properties. -/
lemma exists_square (hf : pseudoGeneratingWeakEquivalences.{w} I K f) :
    ∃ (target : CategoryTheory.Arrow C) (square : CategoryTheory.Arrow.mk f ⟶ target),
      I.rlp target.hom ∧
        transfiniteCompositions.{w} (pushouts K) square.left ∧
        transfiniteCompositions.{w} (pushouts K) square.right := by
  obtain ⟨d⟩ := hf
  exact ⟨d.target, d.square, d.target_mem, d.left_mem, d.right_mem⟩

/-- The identity square exhibits every map in `I.rlp` as pseudo-generating data. -/
noncomputable def ofRLP (I K : MorphismProperty C) (hf : I.rlp f) :
    PseudoGeneratingData.{w} I K f where
  target := .mk f
  square := CategoryTheory.Arrow.homMk' (𝟙 X) (𝟙 Y)
  target_mem := hf
  left_mem := id_mem_transfiniteCompositions (pushouts K) X
  right_mem := id_mem_transfiniteCompositions (pushouts K) Y

/-- A map in `K` has a pseudo-generating presentation whose lower horizontal is its identity. -/
def ofCell (I K : MorphismProperty C) (hf : K f) : PseudoGeneratingData.{w} I K f where
  target := .mk (𝟙 Y)
  square := CategoryTheory.Arrow.homMk' f (𝟙 Y) (by simp)
  target_mem := by
    -- Expose the identity hom in the terminal arrow.
    change I.rlp (𝟙 Y)
    exact I.rlp.of_isIso _
  left_mem := by
    -- The top horizontal of the cell square is `f`.
    change transfiniteCompositions.{w} (pushouts K) f
    exact (le_transfiniteCompositions (pushouts K)) _ (K.le_pushouts _ hf)
  right_mem := by
    -- The bottom horizontal is the identity.
    change transfiniteCompositions.{w} (pushouts K) (𝟙 Y)
    exact id_mem_transfiniteCompositions (pushouts K) Y

end PseudoGeneratingData

/-- Every map in `I.rlp` is a pseudo-generating weak equivalence, via identity horizontals. -/
lemma rlp_le_pseudoGeneratingWeakEquivalences (I K : MorphismProperty C) :
    I.rlp ≤ pseudoGeneratingWeakEquivalences.{w} I K := by
  intro X Y f hf
  exact (PseudoGeneratingData.ofRLP I K hf).mem

/-- Transfinite compositions of pushouts of `K` lie in its left lifting closure. -/
lemma transfiniteCompositions_pushouts_le_llp_rlp (K : MorphismProperty C) :
    transfiniteCompositions.{w} (pushouts K) ≤ K.rlp.llp :=
  (transfiniteCompositions_monotone K.pushouts_le_llp_rlp).trans
    (transfiniteCompositions_le (W := K.rlp.llp))

/-- Transfinite compositions of pushouts of `K.rlp.llp` stay in `K.rlp.llp`. -/
lemma llp_rlp_transfiniteCompositions_pushouts_le (K : MorphismProperty C) :
    transfiniteCompositions.{w} (pushouts K.rlp.llp) ≤ K.rlp.llp :=
  by
    rw [transfiniteCompositions_le_iff]
    exact K.rlp.llp.pushouts_le

/-- Every map in `K` is a pseudo-generating weak equivalence. -/
lemma cell_le_pseudoGeneratingWeakEquivalences (I K : MorphismProperty C) :
    K ≤ pseudoGeneratingWeakEquivalences.{w} I K := by
  intro X Y f hf
  exact (PseudoGeneratingData.ofCell I K hf).mem

end CategoryTheory.MorphismProperty
