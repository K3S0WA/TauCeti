/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.CofibrantSpanGluingOneSided
public import TauCeti.AlgebraicTopology.ModelCategory.HomotopyCartesian

/-!
# One-sided gluing for fibrant cospans

A levelwise weak equivalence of fibrant cospans whose first legs are fibrations induces a weak
equivalence of their actual pullbacks. The proof applies projective-resolution gluing in the
opposite model category, where cospans become spans and fibrant resolutions become cofibrant
resolutions. The resulting opposite-span colimit map is identified with the actual limit map.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty

universe v u

namespace HomotopicalAlgebra.Projective

variable {C : Type u} [Category.{v} C]

private lemma isCofibrant_op_of_isFibrant [ModelCategory C] {X : C} (hX : IsFibrant X) :
    IsCofibrant (Opposite.op X) := by
  rw [isCofibrant_iff_of_isInitial (terminal.from X).op
    (initialOpOfTerminal terminalIsTerminal), cofibration_op_iff]
  exact hX

/-- The opposite-span form of one-sided gluing for fibrant cospans. Only the first cospan legs
are assumed to be fibrations. -/
theorem weakEquivalence_colim_map_cospanOp_of_fibrant_cospan_inl [ModelCategory C]
    {S T : WalkingCospan ⥤ C} (φ : S ⟶ T)
    (hS₀ : IsFibrant (S.obj WalkingCospan.one))
    (hSₗ : IsFibrant (S.obj WalkingCospan.left))
    (hSᵣ : IsFibrant (S.obj WalkingCospan.right))
    (hSinl : Fibration (S.map WalkingCospan.Hom.inl))
    (hT₀ : IsFibrant (T.obj WalkingCospan.one))
    (hTₗ : IsFibrant (T.obj WalkingCospan.left))
    (hTᵣ : IsFibrant (T.obj WalkingCospan.right))
    (hTinl : Fibration (T.map WalkingCospan.Hom.inl))
    (hφ₀ : WeakEquivalence (φ.app WalkingCospan.one))
    (hφₗ : WeakEquivalence (φ.app WalkingCospan.left))
    (hφᵣ : WeakEquivalence (φ.app WalkingCospan.right)) :
    WeakEquivalence (colim.map (cospanOpMap φ)) := by
  refine weakEquivalence_colim_map_of_cofibrant_span_fst (cospanOpMap φ)
    (isCofibrant_op_of_isFibrant hT₀) (isCofibrant_op_of_isFibrant hTₗ)
    (isCofibrant_op_of_isFibrant hTᵣ) ((cofibration_op_iff _).2 hTinl)
    (isCofibrant_op_of_isFibrant hS₀) (isCofibrant_op_of_isFibrant hSₗ)
    (isCofibrant_op_of_isFibrant hSᵣ) ((cofibration_op_iff _).2 hSinl)
    ((weakEquivalences_op_iff _).2 hφ₀) ((weakEquivalences_op_iff _).2 hφₗ)
    ((weakEquivalences_op_iff _).2 hφᵣ)

/-- **One-sided gluing lemma for fibrant cospans**, dual to the cofibrant-span theorem.

If all three objects in each cospan are fibrant, the first leg in each cospan is a fibration, and
all three components of a map of cospans are weak equivalences, then the actual induced pullback
morphism `lim.map` is a weak equivalence. No fibration condition is imposed on the second legs. -/
theorem weakEquivalence_lim_map_of_fibrant_cospan_inl [ModelCategory C]
    {S T : WalkingCospan ⥤ C} (φ : S ⟶ T)
    (hS₀ : IsFibrant (S.obj WalkingCospan.one))
    (hSₗ : IsFibrant (S.obj WalkingCospan.left))
    (hSᵣ : IsFibrant (S.obj WalkingCospan.right))
    (hSinl : Fibration (S.map WalkingCospan.Hom.inl))
    (hT₀ : IsFibrant (T.obj WalkingCospan.one))
    (hTₗ : IsFibrant (T.obj WalkingCospan.left))
    (hTᵣ : IsFibrant (T.obj WalkingCospan.right))
    (hTinl : Fibration (T.map WalkingCospan.Hom.inl))
    (hφ₀ : WeakEquivalence (φ.app WalkingCospan.one))
    (hφₗ : WeakEquivalence (φ.app WalkingCospan.left))
    (hφᵣ : WeakEquivalence (φ.app WalkingCospan.right)) :
    WeakEquivalence (lim.map φ) :=
  weakEquivalence_lim_map_of_colim_map_cospanOp φ
    (weakEquivalence_colim_map_cospanOp_of_fibrant_cospan_inl φ
      hS₀ hSₗ hSᵣ hSinl hT₀ hTₗ hTᵣ hTinl hφ₀ hφₗ hφᵣ)

end HomotopicalAlgebra.Projective
