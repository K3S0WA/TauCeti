/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import TauCeti.Analysis.InnerProductSpace.Positive.VectorFunctional

/-!
# Vector functionals of a representation

For a representation `π` of a C⋆-algebra `A` on a Hilbert space `H` and a vector `ξ` of `H`, the
functional `a ↦ ⟪ξ, π a ξ⟫` is positive (`NonUnitalStarAlgHom.vectorPositiveFunctional`), and its
norm is at most `‖ξ‖ ^ 2` (`NonUnitalStarAlgHom.norm_vectorPositiveFunctional_le`). Equality holds
for nondegenerate `π`; see `TauCeti.Analysis.CStarAlgebra.Representation.Nondegenerate`.

A representation is normal with respect to a subspace `P` of the dual of `A` if all its matrix
coefficients `a ↦ ⟪ξ, π a η⟫` belong to `P` (`Submodule.IsNormalRepresentation`). If `P` is norm
closed, it suffices to consider `ξ` and `η` in a set with dense linear span
(`NonUnitalStarAlgHom.isNormalRepresentation_of_dense_span`).

## References

* B. Blackadar, *Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras*, II.6.
-/

public section

open scoped ComplexOrder InnerProductSpace

/-- A representation `π` of `A` on a Hilbert space is **normal** with respect to a subspace `P` of
the dual of `A`, for instance a predual, if all its matrix coefficients `a ↦ ⟪ξ, π a η⟫` belong to
`P`. Only the underlying function of `π` is used, so that the definition applies to unital and to
nonunital representations. -/
def Submodule.IsNormalRepresentation {A H : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (P : Submodule ℂ (StrongDual ℂ A))
    (π : A → H →L[ℂ] H) : Prop :=
  ∀ ξ η : H, ∃ φ ∈ P, ∀ a, φ a = ⟪ξ, π a η⟫_ℂ

/-- A representation is normal with respect to `P` exactly when each of its matrix coefficients is
given by a functional in `P`. -/
theorem Submodule.isNormalRepresentation_iff {A H : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {P : Submodule ℂ (StrongDual ℂ A)}
    {π : A → H →L[ℂ] H} :
    P.IsNormalRepresentation π ↔ ∀ ξ η : H, ∃ φ ∈ P, ∀ a, φ a = ⟪ξ, π a η⟫_ℂ :=
  Iff.rfl

namespace NonUnitalStarAlgHom

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Dense

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- Let `P` be a norm closed subspace of the dual of a C⋆-algebra. If the matrix coefficients
`a ↦ ⟪ξ, π a η⟫` of a representation `π` belong to `P` for all `ξ` and `η` in a set with dense
linear span, then `π` is normal with respect to `P`. -/
theorem isNormalRepresentation_of_dense_span (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    {P : Submodule ℂ (StrongDual ℂ A)} (hP : IsClosed (P : Set (StrongDual ℂ A))) {D : Set H}
    (hD : Dense (Submodule.span ℂ D : Set H))
    (h : ∀ ξ ∈ D, ∀ η ∈ D, ∃ φ ∈ P, ∀ a, φ a = ⟪ξ, π a η⟫_ℂ) :
    P.IsNormalRepresentation π := by
  intro ξ η
  let π' : A →L[ℂ] H →L[ℂ] H := π.toLinearMap.mkContinuous 1 fun a ↦ by
    simpa using norm_apply_le π a
  let c (ξ η : H) : StrongDual ℂ A := innerSL ℂ ξ ∘L π'.flip η
  -- The value of `c ξ η`, by definition.
  have hc (ξ η : H) (a : A) : c ξ η a = ⟪ξ, π a η⟫_ℂ := rfl
  have hcont₁ (η : H) : Continuous (c · η) := by fun_prop
  have hcont₂ (ξ : H) : Continuous (c ξ) := by fun_prop
  suffices c ξ η ∈ P from ⟨_, this, hc ξ η⟩
  have h₁ (ξ) (hξ : ξ ∈ D) (η : H) : c ξ η ∈ P := by
    refine hD.induction (P := fun η ↦ c ξ η ∈ P) (fun η hη ↦ ?_) (hP.preimage (hcont₂ ξ)) η
    induction hη using Submodule.span_induction with
    | mem η hη =>
      obtain ⟨φ, hφ, hφc⟩ := h ξ hξ η hη
      rwa [show c ξ η = φ from ContinuousLinearMap.ext fun a ↦ (hφc a).symm]
    | zero => simp [c]
    | add x y _ _ hx hy => simpa [c] using P.add_mem hx hy
    | smul z x _ hx => simpa [c] using P.smul_mem z hx
  refine hD.induction (P := fun ξ ↦ c ξ η ∈ P) (fun ξ hξ ↦ ?_) (hP.preimage (hcont₁ η)) ξ
  induction hξ using Submodule.span_induction with
  | mem ξ hξ => exact h₁ ξ hξ η
  | zero => simp [c]
  | add x y _ _ hx hy => simpa [c, ContinuousLinearMap.add_comp] using P.add_mem hx hy
  | smul z x _ hx => simpa [c, ContinuousLinearMap.smul_comp] using P.smul_mem (star z) hx

end Dense

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ : H)

/-- The vector functional `a ↦ ⟪ξ, π a ξ⟫` of a representation `π` of a C⋆-algebra, as a positive
continuous functional. -/
noncomputable def vectorPositiveFunctional : A →P[ℂ] ℂ :=
  PositiveContinuousLinearMap.ofClass
    ((ContinuousLinearMap.innerPositiveLinearMap ℂ ξ).comp (.ofClass π))

@[simp]
theorem vectorPositiveFunctional_apply (a : A) :
    π.vectorPositiveFunctional ξ a = ⟪ξ, π a ξ⟫_ℂ := by
  simp [vectorPositiveFunctional, PositiveLinearMap.ofClass]

/-- The vector functional of `ξ` has norm at most `‖ξ‖ ^ 2`. -/
theorem norm_vectorPositiveFunctional_le :
    ‖(π.vectorPositiveFunctional ξ : A →L[ℂ] ℂ)‖ ≤ ‖ξ‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦ ?_
  rw [PositiveContinuousLinearMap.coe_toContinuousLinearMap, vectorPositiveFunctional_apply,
    ← ContinuousLinearMap.innerPositiveLinearMap_apply]
  refine (ContinuousLinearMap.norm_innerPositiveLinearMap_apply_le ξ (π a)).trans ?_
  gcongr
  exact norm_apply_le π a

end NonUnitalStarAlgHom
