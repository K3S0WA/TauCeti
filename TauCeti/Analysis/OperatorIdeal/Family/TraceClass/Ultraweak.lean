/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.UltraweakTopology
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Dual
import TauCeti.Analysis.Normed.Lp.L2Norm

/-!
# The ultraweak topology is the weak-* topology of the trace class

Let `E` and `F` be Hilbert spaces over `𝕜 = ℝ` or `ℂ`. The bounded operators `X : F → E` are the
dual of the trace-class operators `T : E → F` by the pairing `Tr (X T)`
(`TauCeti.traceClassDualEquiv`). This file shows that the weak-* topology of this duality is the
ultraweak topology, which is defined by the functionals `X ↦ ∑ₙ ⟪ηₙ, X ξₙ⟫` for square-summable
sequences `ξ` and `η` (`TauCeti.traceClassUltraweakEquiv`). So a net `Xᵢ` converges ultraweakly to
`X` exactly when `Tr (Xᵢ T) → Tr (X T)` for every trace-class `T`, and the ultraweakly continuous
linear functionals are the functionals `X ↦ Tr (X T)`.

The proof compares the functionals. For `ξ, η` in `ℓ²` the series `T = ∑ₙ ⟪ηₙ, ·⟫ ξₙ` is trace class
and `Tr (X T) = ∑ₙ ⟪ηₙ, X ξₙ⟫`. Conversely a trace-class operator is a series `∑ₖ ⟪uₖ, ·⟫ vₖ` with
`∑ₖ ‖uₖ‖ ‖vₖ‖ < ∞`, whose terms can be rescaled so that both families of vectors are
square-summable.

## Main results

* `TauCeti.exists_trace_comp_eq_inner_ampliation`: the functional `X ↦ Tr (X T)` is
  `X ↦ ∑ₖ ⟪ηₖ, X ξₖ⟫` for `ξ, η` in `ℓ²` with `‖ξ‖² ≤ ‖T‖₁` and `‖η‖² ≤ ‖T‖₁`.
* `TauCeti.ContinuousLinearMapUltraweak.continuous_trace_comp`: the functional `X ↦ Tr (X T)` is
  ultraweakly continuous for every trace-class `T`.
* `TauCeti.ContinuousLinearMapUltraweak.continuous_iff_exists_trace_comp_eq`: these are all the
  ultraweakly continuous linear functionals.
* `TauCeti.traceClassUltraweakEquiv`: the ultraweak topology is the weak-* topology.
* `TauCeti.ContinuousLinearMapUltraweak.tendsto_iff_forall_trace_comp_tendsto`: ultraweak
  convergence tested on the trace class.

## References

* J. Dixmier, *Von Neumann Algebras*, North-Holland, 1981, Part I, Chapter 3.
* M. Takesaki, *Theory of Operator Algebras I*, Springer, 1979, Chapter II, §2.
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace TauCeti.OperatorIdealFamily Topology
open scoped InnerProductSpace lp

namespace TauCeti

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

omit [InnerProductSpace 𝕜 E] in
/-- Vectors can be rescaled to norm at most `√(a k)`, for a summable family `a` of nonnegative
numbers, so that they form a vector of `ℓ²` with squared norm at most `∑ₖ a k`. -/
private theorem exists_lp_eq_sqrt_div_norm_smul [NormedSpace 𝕜 E] {κ : Type*} {a : κ → ℝ}
    (ha : Summable a) (h0 : ∀ k, 0 ≤ a k) (w : κ → E) :
    ∃ ξ : ℓ²(κ, E), (∀ k, ξ k = ((√(a k) / ‖w k‖ : ℝ) : 𝕜) • w k) ∧ ‖ξ‖ ^ 2 ≤ ∑' k, a k := by
  obtain ⟨y, hy⟩ : ∃ y : κ → E, ∀ k, y k = ((√(a k) / ‖w k‖ : ℝ) : 𝕜) • w k := ⟨_, fun _ ↦ rfl⟩
  have h (k : κ) : ‖y k‖ ^ 2 ≤ a k := by
    have h : ‖y k‖ ≤ √(a k) := by
      rw [hy, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity), div_mul_eq_mul_div]
      exact div_le_of_le_mul₀ (norm_nonneg _) (Real.sqrt_nonneg _) le_rfl
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt (h0 k))
  have hs := ha.of_nonneg_of_le (fun k ↦ by positivity) h
  let ξ : ℓ²(κ, E) := ⟨y, memℓp_gen (by simpa using hs)⟩
  have hn : ‖ξ‖ ^ 2 = ∑' k, ‖y k‖ ^ 2 := by
    simpa [ξ] using lp.norm_rpow_eq_tsum (p := 2) (by simp) ξ
  exact ⟨ξ, hy, hn.trans_le (hs.tsum_le_tsum h ha)⟩

variable [CompleteSpace E] [CompleteSpace F]

universe u in
/-- For a trace-class operator `T` the functional `X ↦ Tr (X T)` is `X ↦ ∑ₖ ⟪ηₖ, X ξₖ⟫` for
square-summable families `ξ` and `η` of vectors whose squared norms are at most the trace norm of
`T`. -/
theorem exists_trace_comp_eq_inner_ampliation {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (T : ((traceClass 𝕜).operatorGauge E F).Carrier) :
    ∃ (κ : Type u) (ξ : ℓ²(κ, F)) (η : ℓ²(κ, E)), ‖ξ‖ ^ 2 ≤ ‖T‖ ∧ ‖η‖ ^ 2 ≤ ‖T‖ ∧
      ∀ X : F →L[𝕜] E,
        (X ∘L T.toContinuousLinearMap).trace = ⟪η, lp.ampliation κ 2 X ξ⟫_𝕜 := by
  obtain ⟨κ, u, v, huv, hle, hT⟩ := exists_hasSum_traceClassRankOne T
  have h0 (k : κ) : 0 ≤ ‖u k‖ * ‖v k‖ := by positivity
  obtain ⟨ξ, hξ, hξ'⟩ := exists_lp_eq_sqrt_div_norm_smul (𝕜 := 𝕜) huv h0 v
  obtain ⟨η, hη, hη'⟩ := exists_lp_eq_sqrt_div_norm_smul (𝕜 := 𝕜) huv h0 u
  refine ⟨κ, ξ, η, hξ'.trans hle, hη'.trans hle, fun X ↦ ?_⟩
  have hX := hT.mapL (traceClassDualEquiv 𝕜 E F X)
  simp only [traceClassDualEquiv_apply, toContinuousLinearMap_traceClassRankOne,
    trace_comp_rankOne] at hX
  rw [← hX.tsum_eq, lp.inner_ampliation_apply]
  refine tsum_congr fun k ↦ ?_
  simp only [hξ, hη, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
  rcases eq_or_ne (u k) 0 with hu | hu
  · simp [hu]
  rcases eq_or_ne (v k) 0 with hv | hv
  · simp [hv]
  rw [← mul_assoc, ← RCLike.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt (h0 k),
    mul_comm ‖v k‖, div_self (by positivity), RCLike.ofReal_one, one_mul]

/-- Every square-summable vector functional `X ↦ ∑ₙ ⟪ηₙ, X ξₙ⟫` is `X ↦ Tr (X T)` for a trace-class
operator `T`. -/
theorem exists_trace_comp_eq_tsum_inner_apply {κ : Type*} (ξ : ℓ²(κ, F)) (η : ℓ²(κ, E)) :
    ∃ T : ((traceClass 𝕜).operatorGauge E F).Carrier, ∀ X : F →L[𝕜] E,
      (X ∘L T.toContinuousLinearMap).trace = ∑' k, ⟪η k, X (ξ k)⟫_𝕜 := by
  have h : Summable fun k ↦ traceClassRankOne 𝕜 (ξ k) (η k) := by
    have hξ : Summable fun k ↦ ‖ξ k‖ ^ 2 := by simpa using (lp.memℓp ξ).summable (by simp)
    have hη : Summable fun k ↦ ‖η k‖ ^ 2 := by simpa using (lp.memℓp η).summable (by simp)
    exact .of_norm (by simpa using summable_mul_of_summable_sq hξ hη)
  refine ⟨∑' k, traceClassRankOne 𝕜 (ξ k) (η k), fun X ↦ ?_⟩
  simpa using (h.hasSum.mapL (traceClassDualEquiv 𝕜 E F X)).tsum_eq.symm

namespace ContinuousLinearMapUltraweak

/-- The functional `X ↦ Tr (X T)` given by a trace-class operator `T` is ultraweakly
continuous. -/
@[fun_prop]
theorem continuous_trace_comp (T : ((traceClass 𝕜).operatorGauge E F).Carrier) :
    Continuous fun X : ContinuousLinearMapUltraweak 𝕜 F E ↦
      (X.toCLM ∘L T.toContinuousLinearMap).trace := by
  obtain ⟨κ, ξ, η, -, -, h⟩ := exists_trace_comp_eq_inner_ampliation T
  exact (ContinuousLinearMapWOT.continuous_iff.1
    (continuous_toWOT.comp (continuous_ampliation κ)) ξ η).congr fun X ↦ (h X.toCLM).symm

/-- **The ultraweakly continuous functionals are the trace class.** A linear functional on bounded
operators is ultraweakly continuous exactly when it is `X ↦ Tr (X T)` for a trace-class
operator `T`. -/
theorem continuous_iff_exists_trace_comp_eq
    (φ : ContinuousLinearMapUltraweak 𝕜 F E →ₗ[𝕜] 𝕜) :
    Continuous φ ↔ ∃ T : ((traceClass 𝕜).operatorGauge E F).Carrier, ∀ X,
      φ X = (X.toCLM ∘L T.toContinuousLinearMap).trace := by
  refine ⟨fun h ↦ ?_, fun ⟨T, h⟩ ↦ (continuous_trace_comp T).congr fun X ↦ (h X).symm⟩
  obtain ⟨ξ, η, h⟩ := (continuous_iff_exists_tsum_inner_apply_eq φ).1 h
  obtain ⟨T, hT⟩ := exists_trace_comp_eq_tsum_inner_apply (𝕜 := 𝕜) ξ η
  exact ⟨T, fun X ↦ (h X).trans (hT X.toCLM).symm⟩

end ContinuousLinearMapUltraweak

open ContinuousLinearMapUltraweak

variable (𝕜 E F) in
/-- **The ultraweak topology is the weak-* topology.** The trace pairing `Tr (X T)` identifies the
bounded operators `F → E` with the ultraweak topology and the dual of the trace-class operators
`E → F` with the weak-* topology. -/
def traceClassUltraweakEquiv : ContinuousLinearMapUltraweak 𝕜 F E ≃L[𝕜]
    WeakDual 𝕜 ((traceClass 𝕜).operatorGauge E F).Carrier where
  toLinearEquiv := (ContinuousLinearMapUltraweak.linearEquiv 𝕜).trans
    ((traceClassDualEquiv 𝕜 E F).toLinearEquiv.trans StrongDual.toWeakDual)
  continuous_toFun := WeakDual.continuous_of_continuous_eval fun T ↦
    (continuous_trace_comp T).congr fun X ↦ (traceClassDualEquiv_apply X.toCLM T).symm
  continuous_invFun := continuous_of_continuous_inner_ampliation_apply fun ξ η ↦ by
    obtain ⟨T, hT⟩ := exists_trace_comp_eq_tsum_inner_apply (𝕜 := 𝕜) ξ η
    refine (WeakDual.continuous_eval continuous_id T).congr fun ψ ↦ ?_
    rw [lp.inner_ampliation_apply, ← hT]
    exact (trace_traceClassDualEquiv_symm_comp (WeakDual.toStrongDual ψ) T).symm

@[simp]
theorem traceClassUltraweakEquiv_apply (X : ContinuousLinearMapUltraweak 𝕜 F E)
    (T : ((traceClass 𝕜).operatorGauge E F).Carrier) :
    traceClassUltraweakEquiv 𝕜 E F X T = (X.toCLM ∘L T.toContinuousLinearMap).trace :=
  traceClassDualEquiv_apply X.toCLM T

@[simp]
theorem toCLM_traceClassUltraweakEquiv_symm
    (ψ : WeakDual 𝕜 ((traceClass 𝕜).operatorGauge E F).Carrier) :
    ((traceClassUltraweakEquiv 𝕜 E F).symm ψ).toCLM =
      (traceClassDualEquiv 𝕜 E F).symm (WeakDual.toStrongDual ψ) :=
  (rfl)

/-- A net `Xᵢ` converges ultraweakly to `X` exactly when `Tr (Xᵢ T) → Tr (X T)` for every
trace-class operator `T`. -/
theorem ContinuousLinearMapUltraweak.tendsto_iff_forall_trace_comp_tendsto {α : Type*}
    {l : Filter α} {f : α → ContinuousLinearMapUltraweak 𝕜 F E}
    {X : ContinuousLinearMapUltraweak 𝕜 F E} :
    Tendsto f l (𝓝 X) ↔ ∀ T : ((traceClass 𝕜).operatorGauge E F).Carrier,
      Tendsto (fun a ↦ ((f a).toCLM ∘L T.toContinuousLinearMap).trace) l
        (𝓝 (X.toCLM ∘L T.toContinuousLinearMap).trace) := by
  rw [(traceClassUltraweakEquiv 𝕜 E F).toHomeomorph.isInducing.tendsto_nhds_iff,
    WeakDual.tendsto_iff_forall_eval_tendsto]
  simp

end TauCeti
