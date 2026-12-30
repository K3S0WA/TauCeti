/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Predual.Basic
import TauCeti.Analysis.Normed.Module.Dual.Submodule

/-!
# Separable preduals

Let `P` be a predual of a normed space `V`, as a subspace of the dual of `V`. A subset of `P` that
separates the points of `V` spans a dense subspace of `P`. So `P` is separable if it has a separable
subset that separates the points of `V` (`Submodule.IsPredual.separableSpace`).
-/

public section

open TopologicalSpace

namespace Submodule

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- A predual of `V` is separable if a separable subset of it separates the points of `V`. -/
theorem IsPredual.separableSpace {P : Submodule 𝕜 (StrongDual 𝕜 V)} (hP : P.IsPredual)
    {S : Set (StrongDual 𝕜 V)} (hS : IsSeparable S) (hSP : S ⊆ P)
    (h : ∀ v, (∀ φ ∈ S, φ v = 0) → v = 0) : SeparableSpace P := by
  refine ((hS.span (R := 𝕜)).closure.mono fun φ hφ ↦ ?_).separableSpace
  -- Otherwise some functional is `1` at `φ` and vanishes on `S`. On `P` it is evaluation at a
  -- vector, which is `0`.
  by_contra hφS
  obtain ⟨f, hf, hfφ⟩ := exists_dual_forall_mem_eq_zero_eq_one
    (span 𝕜 S).isClosed_topologicalClosure hφS
  obtain ⟨v, hv⟩ := hP.evalOn_surjective (f.comp P.subtypeL)
  have hv' (ψ : P) : (ψ : StrongDual 𝕜 V) v = f ψ :=
    (P.evalOn_apply v ψ).symm.trans congr($hv ψ)
  have hv0 := h v fun ψ hψ ↦ (hv' ⟨ψ, hSP hψ⟩).trans
    (hf ψ (le_topologicalClosure _ (subset_span hψ)))
  exact one_ne_zero (hfφ.symm.trans ((hv' ⟨φ, hφ⟩).symm.trans (by rw [hv0, map_zero])))

end Submodule
