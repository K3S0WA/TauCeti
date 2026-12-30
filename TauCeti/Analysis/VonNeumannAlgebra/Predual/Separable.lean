/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.Predual
import TauCeti.Analysis.Normed.Module.Predual.Separable
import TauCeti.Analysis.Normed.Operator.Norming

/-!
# Von Neumann algebras with separable predual

The predual of a von Neumann algebra on a separable Hilbert space is separable. Conversely, let `M`
be a von Neumann algebra on a Hilbert space `H` of any dimension, and suppose that its predual is
separable. Then `H` has a separable closed subspace `K` that is invariant under `M` and on which `M`
acts faithfully. Both directions together are `VonNeumannAlgebra.separableSpace_predual_iff`.

For the converse, countably many `d ∈ M` separate the predual, and countably many vectors `ξ ∈ H`
separate `M`. The vectors `d ξ` span a dense subspace of `K`.

## References

* C. Anantharaman and S. Popa, *An Introduction to II₁ Factors*, §2.6.
* J. Peterson, *Notes on von Neumann Algebras* (2013), §2.8.
-/

public section

open TopologicalSpace
open scoped InnerProductSpace

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H)

/-- The matrix coefficient `x ↦ ⟪η, x ξ⟫`, which is the linear map
`VonNeumannAlgebra.innerLinearMap`, as a continuous linear functional. It is defined by the trace
pairing, from which its membership in the predual and its continuity in `η` and `ξ` follow. -/
private noncomputable def coefficient (η ξ : H) : StrongDual ℂ M.toStarSubalgebra :=
  M.tracePairing (TauCeti.traceClassRankOne ℂ ξ η)

private theorem coefficient_apply (η ξ : H) (x : M.toStarSubalgebra) :
    M.coefficient η ξ x = ⟪η, (x : H →L[ℂ] H) ξ⟫_ℂ := by
  simp [coefficient]

private theorem coefficient_mem_predual (η ξ : H) : M.coefficient η ξ ∈ M.predual :=
  M.range_tracePairing ▸ ⟨_, rfl⟩

private theorem continuous_coefficient : Continuous fun p : H × H ↦ M.coefficient p.1 p.2 :=
  M.tracePairing.continuous.comp ((TauCeti.continuous_traceClassRankOne ℂ).comp continuous_swap)

/-- If the predual of `M` is separable, then countably many elements of `M` separate it. -/
private theorem exists_countable_separating_predual [SeparableSpace M.predual] :
    ∃ D : Set M.toStarSubalgebra, D.Countable ∧
      ∀ φ ∈ M.predual, (∀ d ∈ D, φ d = 0) → φ = 0 := by
  have h : IsSeparable (M.predual : Set (StrongDual ℂ M.toStarSubalgebra)) := .of_subtype _
  obtain ⟨D, hD, hne, -, hn⟩ := h.exists_countable_norming
  refine ⟨D, hD, fun φ hφ h0 ↦ norm_eq_zero.1 ?_⟩
  rw [hn φ hφ, Set.image_congr fun d hd ↦ by rw [h0 d hd, norm_zero], hne.image_const,
    csSup_singleton]

/-- If the predual of `M` is separable, then countably many vectors of `H` separate `M`. -/
private theorem exists_countable_separating_vectors [SeparableSpace M.predual] :
    ∃ C : Set H, C.Countable ∧ ∀ x ∈ M, (∀ ξ ∈ C, x ξ = 0) → x = 0 := by
  have h : IsSeparable (M.predual : Set (StrongDual ℂ M.toStarSubalgebra)) := .of_subtype _
  -- Countably many vector functionals are dense among all of them.
  obtain ⟨t, ht, htc, htd⟩ := (h.mono (Set.range_subset_iff.2 fun ξ ↦
    M.coefficient_mem_predual ξ ξ)).exists_countable_dense_subset
  choose! ζ hζ using ht
  refine ⟨ζ '' t, htc.image ζ, fun x hx h0 ↦ ContinuousLinearMap.ext fun ξ ↦ ?_⟩
  let y : M.toStarSubalgebra := ⟨star x * x, mul_mem (star_mem hx) hx⟩
  have hy (ξ : H) : M.coefficient ξ ξ y = ⟪x ξ, x ξ⟫_ℂ := by
    rw [coefficient_apply]
    exact ContinuousLinearMap.adjoint_inner_right x ξ (x ξ)
  have hc : IsClosed {φ : StrongDual ℂ M.toStarSubalgebra | φ y = 0} :=
    isClosed_eq (ContinuousLinearMap.apply ℂ ℂ y).continuous continuous_const
  have h1 : M.coefficient ξ ξ y = 0 := closure_minimal (fun φ hφ ↦ by
    rw [Set.mem_ofPred_eq, ← hζ hφ, hy, h0 _ ⟨φ, hφ, rfl⟩, inner_zero_left]) hc (htd ⟨ξ, rfl⟩)
  rwa [hy, inner_self_eq_zero] at h1

variable {M} in
/-- If `D` separates the predual of `M`, then `M ξ` lies in the closed span of the vectors `d ξ`. -/
private theorem apply_mem_topologicalClosure_span {D : Set M.toStarSubalgebra}
    (hD : ∀ φ ∈ M.predual, (∀ d ∈ D, φ d = 0) → φ = 0) {s : Set H} {ξ : H}
    (hs : ∀ d ∈ D, (d : H →L[ℂ] H) ξ ∈ s) (x : M.toStarSubalgebra) :
    (x : H →L[ℂ] H) ξ ∈ (Submodule.span ℂ s).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
  intro η hη
  have h := hD _ (M.coefficient_mem_predual η ξ) fun d hd ↦ by
    rw [coefficient_apply]
    exact Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (hs d hd)) hη
  rw [← coefficient_apply, h, zero_apply]

/-- **Separable preduals.** The predual of a von Neumann algebra `M` on `H` is separable exactly
when `M` acts faithfully on some separable closed invariant subspace of `H`. -/
theorem separableSpace_predual_iff :
    SeparableSpace M.predual ↔ ∃ K : Submodule ℂ H, IsClosed (K : Set H) ∧ SeparableSpace K ∧
      (∀ x ∈ M, ∀ ξ ∈ K, x ξ ∈ K) ∧ ∀ x ∈ M, (∀ ξ ∈ K, x ξ = 0) → x = 0 := by
  constructor
  · intro _
    obtain ⟨D, hD, hD0⟩ := M.exists_countable_separating_predual
    obtain ⟨C, hC, hC0⟩ := M.exists_countable_separating_vectors
    let s := Set.image2 (fun (x : M.toStarSubalgebra) (ξ : H) ↦ (x : H →L[ℂ] H) ξ) D C
    have hs : s.Countable := hD.image2 hC _
    have hK (x) (hx : x ∈ M) (ξ) (hξ : ξ ∈ C) : x ξ ∈ (Submodule.span ℂ s).topologicalClosure :=
      apply_mem_topologicalClosure_span hD0 (fun d hd ↦ Set.mem_image2_of_mem (a := d) hd hξ)
        ⟨x, hx⟩
    refine ⟨(Submodule.span ℂ s).topologicalClosure, Submodule.isClosed_topologicalClosure _,
      ((hs.isSeparable.span (R := ℂ)).closure).separableSpace, fun x hx ↦ ?_, fun x hx h ↦ ?_⟩
    · refine Submodule.topologicalClosure_minimal (t := .comap x.toLinearMap _) _
        (Submodule.span_le.2 ?_)
        ((Submodule.isClosed_topologicalClosure _).preimage x.continuous)
      rintro _ ⟨y, -, ξ, hξ, rfl⟩
      exact hK (x * y) (mul_mem hx y.property) ξ hξ
    · exact hC0 x hx fun ξ hξ ↦ h ξ (hK 1 (one_mem M) ξ hξ)
  · rintro ⟨K, -, _, hKM, hK0⟩
    refine M.isPredual_predual.separableSpace (S := Set.range fun p : K × K ↦
      M.coefficient p.1 p.2) ?_ (Set.range_subset_iff.2 fun p ↦ M.coefficient_mem_predual _ _)
      fun x hx ↦ ?_
    · exact isSeparable_range <| M.continuous_coefficient.comp <|
        (continuous_subtypeVal.comp continuous_fst).prodMk
          (continuous_subtypeVal.comp continuous_snd)
    · refine Subtype.ext (hK0 x x.property fun ξ hξ ↦ ?_)
      have h := hx _ ⟨(⟨_, hKM x x.property ξ hξ⟩, ⟨ξ, hξ⟩), rfl⟩
      rwa [coefficient_apply, inner_self_eq_zero] at h

end VonNeumannAlgebra
