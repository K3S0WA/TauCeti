/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.Predual
import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional

/-!
# Positive functionals in the predual of a von Neumann algebra

Let `M` be a von Neumann algebra on a Hilbert space `H`, with predual `M.predual`, the space of
ultraweakly continuous linear functionals on `M`.

* A selfadjoint functional `φ` in the predual is a difference `a - b` of positive functionals in the
  predual, and `‖φ‖` is the infimum of `a 1 + b 1` over all such differences
  (`VonNeumannAlgebra.isGLB_map_one_add_map_one`).
* Every functional in the predual is a combination `a - b + i (c - d)` of four positive ones
  (`VonNeumannAlgebra.exists_nonneg_sub_add_I_smul_sub`).

The proofs use vector functionals instead of the positive and negative parts of a trace-class
operator. A functional in the predual is `x ↦ ∑ₖ ⟪ηₖ, x ξₖ⟫` with `‖ξ‖²` and `‖η‖²` arbitrarily
close to `‖φ‖`. If it is selfadjoint, then polarization writes it as the difference of the vector
functionals of `(ξ + η) / 2` and `(ξ - η) / 2`, whose values at `1` add up to
`(‖ξ‖² + ‖η‖²) / 2` by the parallelogram law.

## References

* J. Peterson, *Notes on von Neumann Algebras* (2013), §4.3.
-/

public section

open scoped ComplexOrder InnerProductSpace lp

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

variable (M) in
/-- The functional `x ↦ ∑ₖ ⟪ζₖ, x ζₖ⟫` of a square-summable family `ζ` is positive and lies in the
predual. -/
private theorem exists_mem_predual_inner_ampliation {κ : Type*} (ζ : ℓ²(κ, H)) :
    ∃ a ∈ M.predual, (∀ x, 0 ≤ x → 0 ≤ a x) ∧
      ∀ x : M.toStarSubalgebra, a x = ⟪ζ, lp.ampliation κ 2 (x : H →L[ℂ] H) ζ⟫_ℂ := by
  let ω : StrongDual ℂ (H →L[ℂ] H) :=
    innerSL ℂ ζ ∘L ContinuousLinearMap.apply ℂ _ ζ ∘L lp.ampliation κ 2
  let a : StrongDual ℂ M.toStarSubalgebra :=
    (ω.toLinearMap ∘ₗ M.toStarSubalgebra.subtype.toLinearMap).mkContinuous ‖ω‖ fun x ↦
      ω.le_opNorm x
  -- The value of `a`, by definition.
  have ha (x : M.toStarSubalgebra) : a x = ⟪ζ, lp.ampliation κ 2 (x : H →L[ℂ] H) ζ⟫_ℂ := rfl
  obtain ⟨T, hT⟩ := TauCeti.exists_trace_comp_eq_tsum_inner_apply (𝕜 := ℂ) ζ ζ
  refine ⟨a, mem_predual_iff_exists_trace_comp_eq.2 ⟨T, fun x ↦ ?_⟩, fun x hx ↦ ?_, ha⟩
  · rw [ha, hT, lp.inner_ampliation_apply]
  · rw [ha, lp.inner_ampliation_apply]
    have hx' : (x : H →L[ℂ] H).IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.1 hx
    exact tsum_nonneg fun k ↦ hx'.inner_nonneg_right _

universe u in
/-- A functional `φ` in the predual is `x ↦ ∑ₖ ⟪ηₖ, x ξₖ⟫` for square-summable families `ξ` and `η`
with squared norms arbitrarily close to `‖φ‖`. -/
private theorem exists_inner_ampliation_eq {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {φ : StrongDual ℂ M.toStarSubalgebra}
    (hφ : φ ∈ M.predual) {r : ℝ} (hr : ‖φ‖ < r) :
    ∃ (κ : Type u) (ξ η : ℓ²(κ, H)), ‖ξ‖ ^ 2 < r ∧ ‖η‖ ^ 2 < r ∧
      ∀ x : M.toStarSubalgebra, φ x = ⟪η, lp.ampliation κ 2 (x : H →L[ℂ] H) ξ⟫_ℂ := by
  obtain ⟨T, hT, h⟩ := exists_trace_comp_eq_of_norm_lt hφ hr
  obtain ⟨κ, ξ, η, hξ, hη, hT'⟩ := TauCeti.exists_trace_comp_eq_inner_ampliation T
  exact ⟨κ, ξ, η, hξ.trans_lt hT, hη.trans_lt hT, fun x ↦ (h x).trans (hT' x)⟩

/-- **Jordan decomposition with almost minimal mass.** A selfadjoint functional `φ` in the predual
is the difference of positive functionals `a` and `b` in the predual with `a 1 + b 1` arbitrarily
close to `‖φ‖`. -/
theorem exists_nonneg_sub_eq_of_norm_lt {φ : StrongDual ℂ M.toStarSubalgebra}
    (hφ : φ ∈ M.predual) (hstar : ∀ x, φ (star x) = star (φ x)) {r : ℝ} (hr : ‖φ‖ < r) :
    ∃ a ∈ M.predual, ∃ b ∈ M.predual, (∀ x, 0 ≤ x → 0 ≤ a x) ∧ (∀ x, 0 ≤ x → 0 ≤ b x) ∧
      φ = a - b ∧ a 1 + b 1 < r := by
  obtain ⟨κ, ξ, η, hξ, hη, h⟩ := exists_inner_ampliation_eq hφ hr
  obtain ⟨a, haM, ha0, ha⟩ := M.exists_mem_predual_inner_ampliation ((1 / 2 : ℂ) • (ξ + η))
  obtain ⟨b, hbM, hb0, hb⟩ := M.exists_mem_predual_inner_ampliation ((1 / 2 : ℂ) • (ξ - η))
  refine ⟨a, haM, b, hbM, ha0, hb0, ContinuousLinearMap.ext fun x ↦ ?_, ?_⟩
  · -- As `φ` is selfadjoint, `φ x` is also the matrix coefficient with `ξ` and `η` exchanged.
    have h' : φ x = ⟪ξ, lp.ampliation κ 2 (x : H →L[ℂ] H) η⟫_ℂ := by
      have hx := h (star x)
      rw [hstar, StarMemClass.coe_star, ← lp.star_ampliation, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right] at hx
      rw [← inner_conj_symm, ← hx]
      simp
    have hs := congr($(h x) + $h')
    rw [sub_apply, ha, hb]
    simp only [map_smul, map_add, map_sub, inner_smul_left, inner_smul_right, inner_add_left,
      inner_add_right, inner_sub_left, inner_sub_right]
    norm_num [Complex.conj_ofNat]
    linear_combination hs / 2
  · have hp := parallelogram_law_with_norm ℂ ξ η
    have hn (ζ : ℓ²(κ, H)) : ⟪ζ, ζ⟫_ℂ = ((‖ζ‖ ^ 2 : ℝ) : ℂ) := by
      simp [inner_self_eq_norm_sq_to_K]
    rw [ha, hb]
    simp only [OneMemClass.coe_one, lp.ampliation_one, one_apply_eq_self, hn]
    rw [← Complex.ofReal_add, Complex.real_lt_real, norm_smul, norm_smul]
    norm_num
    nlinarith

/-- **The norm of a selfadjoint functional in the predual** is the infimum of `a 1 + b 1` over the
decompositions `φ = a - b` into positive functionals in the predual. -/
theorem isGLB_map_one_add_map_one {φ : StrongDual ℂ M.toStarSubalgebra}
    (hφ : φ ∈ M.predual) (hstar : ∀ x, φ (star x) = star (φ x)) :
    IsGLB {r : ℝ | ∃ a ∈ M.predual, ∃ b ∈ M.predual, (∀ x, 0 ≤ x → 0 ≤ a x) ∧
      (∀ x, 0 ≤ x → 0 ≤ b x) ∧ φ = a - b ∧ r = a 1 + b 1} ‖φ‖ := by
  have hn {a : StrongDual ℂ M.toStarSubalgebra} (ha : ∀ x, 0 ≤ x → 0 ≤ a x) : ‖a‖ = a 1 :=
    ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.1 ((monotone_iff_map_nonneg a).2 ha)
  refine ⟨?_, fun s hs ↦ le_of_forall_gt fun r hr ↦ ?_⟩
  · rintro r ⟨a, -, b, -, ha, hb, rfl, h⟩
    rw [← hn ha, ← hn hb, ← Complex.ofReal_add, Complex.ofReal_inj] at h
    exact h ▸ norm_sub_le a b
  · obtain ⟨a, haM, b, hbM, ha, hb, h, hlt⟩ := exists_nonneg_sub_eq_of_norm_lt hφ hstar hr
    rw [← hn ha, ← hn hb, ← Complex.ofReal_add, Complex.real_lt_real] at hlt
    exact (hs ⟨a, haM, b, hbM, ha, hb, h, by rw [← hn ha, ← hn hb, Complex.ofReal_add]⟩).trans_lt
      hlt

/-- **Four positive functionals.** Every functional in the predual is a combination
`a - b + i (c - d)` of positive functionals in the predual. -/
theorem exists_nonneg_sub_add_I_smul_sub {φ : StrongDual ℂ M.toStarSubalgebra}
    (hφ : φ ∈ M.predual) :
    ∃ a ∈ M.predual, ∃ b ∈ M.predual, ∃ c ∈ M.predual, ∃ d ∈ M.predual,
      (∀ x, 0 ≤ x → 0 ≤ a x) ∧ (∀ x, 0 ≤ x → 0 ≤ b x) ∧ (∀ x, 0 ≤ x → 0 ≤ c x) ∧
      (∀ x, 0 ≤ x → 0 ≤ d x) ∧ φ = a - b + Complex.I • (c - d) := by
  obtain ⟨κ, ξ, η, -, -, h⟩ := exists_inner_ampliation_eq hφ (lt_add_one _)
  obtain ⟨a, haM, ha0, ha⟩ := M.exists_mem_predual_inner_ampliation ((1 / 2 : ℂ) • (η + ξ))
  obtain ⟨b, hbM, hb0, hb⟩ := M.exists_mem_predual_inner_ampliation ((1 / 2 : ℂ) • (η - ξ))
  obtain ⟨c, hcM, hc0, hc⟩ :=
    M.exists_mem_predual_inner_ampliation ((1 / 2 : ℂ) • (η - Complex.I • ξ))
  obtain ⟨d, hdM, hd0, hd⟩ :=
    M.exists_mem_predual_inner_ampliation ((1 / 2 : ℂ) • (η + Complex.I • ξ))
  refine ⟨a, haM, b, hbM, c, hcM, d, hdM, ha0, hb0, hc0, hd0, ContinuousLinearMap.ext fun x ↦ ?_⟩
  simp only [add_apply, sub_apply,
    smul_apply, h, ha, hb, hc, hd, map_smul, map_add, map_sub, inner_smul_left,
    inner_smul_right, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
  norm_num [Complex.conj_ofNat]
  linear_combination (⟪η, lp.ampliation κ 2 (x : H →L[ℂ] H) ξ⟫_ℂ -
    ⟪ξ, lp.ampliation κ 2 (x : H →L[ℂ] H) η⟫_ℂ) / 2 * Complex.I_sq

end VonNeumannAlgebra
