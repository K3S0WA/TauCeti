/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GeneralizedCohomology.Unreduced.HomologyTheory
public import TauCeti.AlgebraicTopology.GeneralizedCohomology.Unreduced.Triple

/-!
# The exact sequence of a triple in unreduced homology

Let `E` be an unreduced homology theory on CW pairs and let `(X, A, B)` be a CW triple
(`TauCeti.CWTriple`). Its three pairs form the long exact sequence

`⋯ ⟶ Eₙ₊₁(X, B) ⟶ Eₙ₊₁(X, A) ⟶ Eₙ(A, B) ⟶ Eₙ(X, B) ⟶ Eₙ(X, A) ⟶ ⋯`.

The maps between groups of the same degree are induced by the maps of pairs
`(A, B) ⟶ (X, B) ⟶ (X, A)`. The connecting map `TauCeti.UnreducedHomologyTheory.tripleδ` is the
connecting map `Eₙ₊₁(X, A) ⟶ Eₙ(A)` of the pair `(X, A)` followed by `Eₙ(A) ⟶ Eₙ(A, B)`, without a
sign. It is natural in the triple, and maps of theories commute with it
(`TauCeti.UnreducedHomologyTheory.Hom.tripleδ_comm`).

If the target category is abelian, the sequence is exact:
`TauCeti.UnreducedHomologyTheory.exact_triple_total` at `Eₙ(X, B)`,
`TauCeti.UnreducedHomologyTheory.exact_triple_inner` at `Eₙ(A, B)` and
`TauCeti.UnreducedHomologyTheory.exact_triple_outer` at `Eₙ₊₁(X, A)`. The proofs apply the sequence
in cohomology to the opposite theory `TauCeti.UnreducedHomologyTheory.op`.

## References

* S. Eilenberg and N. Steenrod, *Foundations of Algebraic Topology*, Chapter I, Section 10.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Opposite ComposableArrows

namespace TauCeti.UnreducedHomologyTheory

open CWPair CWTriple

variable {C : Type*} [Category* C]

section HasZeroMorphisms

variable [HasZeroMorphisms C] (E : UnreducedHomologyTheory.{u} C) (n : ℤ)

/-- The connecting map `Eₙ₊₁(X, A) ⟶ Eₙ(A, B)` of a CW triple `(X, A, B)`: the connecting map of the
pair `(X, A)` followed by the map `Eₙ(A) ⟶ Eₙ(A, B)`. -/
def tripleδ : outerPair ⋙ E.E (n + 1) ⟶ innerPair ⋙ E.E n :=
  Functor.whiskerLeft outerPair (E.δ n) ≫ Functor.whiskerRight outerSubspaceToInner (E.E n)

lemma tripleδ_app (T : CWTriple.{u}) :
    (E.tripleδ n).app T = (E.δ n).app (outerPair.obj T) ≫
      (E.E n).map (outerSubspaceToInner.app T) := (rfl)

/-- The connecting map of a triple for the opposite cohomology theory. -/
@[simp]
lemma op_tripleδ_app (T : CWTriple.{u}ᵒᵖ) :
    (E.op.tripleδ n).app T = ((E.tripleδ n).app T.unop).op :=
  UnreducedCohomologyTheory.tripleδ_app _ _ _

/-- A map of unreduced homology theories commutes with the connecting maps of triples. -/
@[reassoc]
lemma Hom.tripleδ_comm {E F : UnreducedHomologyTheory.{u} C} (f : E ⟶ F) (n : ℤ)
    (T : CWTriple.{u}) :
    (E.tripleδ n).app T ≫ (f.hom n).app (innerPair.obj T) =
      (f.hom (n + 1)).app (outerPair.obj T) ≫ (F.tripleδ n).app T := by
  rw [tripleδ_app, tripleδ_app, Category.assoc, (f.hom n).naturality, f.comm_app_assoc]

variable (T : CWTriple.{u})

/-- The maps `Eₙ₊₁(X, A) ⟶ Eₙ(A, B) ⟶ Eₙ(X, B)` of a CW triple compose to zero. -/
@[reassoc (attr := simp)]
lemma tripleδ_comp_map_innerToTotal :
    (E.tripleδ n).app T ≫ (E.E n).map (innerToTotal.app T) = 0 :=
  Quiver.Hom.op_inj <| (congrArg (_ ≫ ·) (E.op_tripleδ_app n (.op T)).symm).trans
    (E.op.map_innerToTotal_comp_tripleδ n T)

/-- The maps `Eₙ₊₁(X, B) ⟶ Eₙ₊₁(X, A) ⟶ Eₙ(A, B)` of a CW triple compose to zero. -/
@[reassoc (attr := simp)]
lemma map_totalToOuter_comp_tripleδ :
    (E.E (n + 1)).map (totalToOuter.app T) ≫ (E.tripleδ n).app T = 0 :=
  Quiver.Hom.op_inj <| (congrArg (· ≫ _) (E.op_tripleδ_app n (.op T)).symm).trans
    (E.op.tripleδ_comp_map_totalToOuter n T)

end HasZeroMorphisms

section Preadditive

variable [Preadditive C] (E : UnreducedHomologyTheory.{u} C) (n : ℤ)

/-- If the inclusion `A ⟶ X` of a CW pair is an isomorphism, then `Eₙ(X, A) = 0`. -/
lemma isZero_obj_of_isIso_map (X : CWPair.{u}) [IsIso X.obj.map] : IsZero ((E.E n).obj X) :=
  (E.op.isZero_obj_of_isIso_map n X).unop

/-- The maps `Eₙ(A, B) ⟶ Eₙ(X, B) ⟶ Eₙ(X, A)` of a CW triple compose to zero: the composite factors
through `Eₙ(A, A)`, which vanishes. -/
@[reassoc (attr := simp)]
lemma map_innerToTotal_comp_map_totalToOuter (T : CWTriple.{u}) :
    (E.E n).map (innerToTotal.app T) ≫ (E.E n).map (totalToOuter.app T) = 0 :=
  Quiver.Hom.op_inj (E.op.map_totalToOuter_comp_map_innerToTotal n T)

end Preadditive

section Abelian

variable [Abelian C] (E : UnreducedHomologyTheory.{u} C) (n : ℤ) (T : CWTriple.{u})

/-- **Exactness of the sequence of a triple** at `Eₙ(X, B)`: the sequence
`Eₙ(A, B) ⟶ Eₙ(X, B) ⟶ Eₙ(X, A)` is exact. -/
theorem exact_triple_total :
    (mk₂ ((E.E n).map (innerToTotal.app T)) ((E.E n).map (totalToOuter.app T))).Exact :=
  ((E.op.exact_triple_total n T).exact 0).unop.exact_toComposableArrows

/-- **Exactness of the sequence of a triple** at `Eₙ(A, B)`: the sequence
`Eₙ₊₁(X, A) ⟶ Eₙ(A, B) ⟶ Eₙ(X, B)` is exact. -/
theorem exact_triple_inner :
    (mk₂ ((E.tripleδ n).app T) ((E.E n).map (innerToTotal.app T))).Exact := by
  have h := E.op.exact_triple_inner n T
  rw [op_tripleδ_app] at h
  exact (h.exact 0).unop.exact_toComposableArrows

/-- **Exactness of the sequence of a triple** at `Eₙ₊₁(X, A)`: the sequence
`Eₙ₊₁(X, B) ⟶ Eₙ₊₁(X, A) ⟶ Eₙ(A, B)` is exact. -/
theorem exact_triple_outer :
    (mk₂ ((E.E (n + 1)).map (totalToOuter.app T)) ((E.tripleδ n).app T)).Exact := by
  have h := E.op.exact_triple_outer n T
  rw [op_tripleδ_app] at h
  exact (h.exact 0).unop.exact_toComposableArrows

end Abelian

end TauCeti.UnreducedHomologyTheory
