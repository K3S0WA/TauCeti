/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Count
public import TauCeti.Analysis.CStarAlgebra.Trace.ZeroAtInfty
public import TauCeti.Topology.Semicontinuity.Envelope
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Analysis.CStarAlgebra.PedersenIdeal.ZeroAtInfty
import TauCeti.Analysis.CStarAlgebra.Trace.PedersenIdeal

/-!
# Checks: a densely defined trace that is not lower semicontinuous

Let `μ` be a measure on a locally compact Hausdorff space `X`. The map on the positive functions of
`C₀(X, ℂ)` that is `∫ f dμ` if `f` has compact support and `∞` otherwise is a trace
(`TauCeti.TraceExamples.compactSupportTrace`). It is densely defined if `μ` is finite on compact
sets, and its lower semicontinuous envelope is `f ↦ ∫ f dμ` for all positive `f`. So it is not lower
semicontinuous, and not semifinite, as soon as some integrable positive function in `C₀(X, ℂ)` does
not have compact support.

For the counting measure on `ℕ` this is the trace on `c₀` that is the sum on finitely supported
sequences and `∞` on the other positive ones. Its envelope is the sum, and the sequence
`1 / (n + 1)²` shows that it is neither lower semicontinuous nor semifinite.
-/

public section

open MeasureTheory Set ZeroAtInftyContinuousMap
open scoped CStarAlgebra ComplexOrder ENNReal NNReal ZeroAtInfty

namespace TauCeti.TraceExamples

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- The map on `C₀(X, ℂ)` that is the trace of `μ` at functions with compact support and `∞` at the
others. -/
noncomputable def compactSupportTrace (μ : Measure X) (f : C₀(X, ℂ)) : ℝ≥0∞ :=
  open Classical in if HasCompactSupport f then μ.integralTrace f else ∞

/-- `compactSupportTrace μ` is the trace of `μ` at functions with compact support. -/
theorem compactSupportTrace_of_hasCompactSupport (μ : Measure X) {f : C₀(X, ℂ)}
    (hf : HasCompactSupport f) : compactSupportTrace μ f = μ.integralTrace f :=
  ite_eq_left hf

/-- `compactSupportTrace μ` is `∞` at functions without compact support. -/
theorem compactSupportTrace_of_not_hasCompactSupport (μ : Measure X) {f : C₀(X, ℂ)}
    (hf : ¬ HasCompactSupport f) : compactSupportTrace μ f = ∞ :=
  ite_eq_right hf

variable [PartialOrder C₀(X, ℂ)] [StarOrderedRing C₀(X, ℂ)]

omit [MeasurableSpace X] in
private theorem hasCompactSupport_of_le {f g : C₀(X, ℂ)} (hf : 0 ≤ f) (hfg : f ≤ g)
    (hg : HasCompactSupport g) : HasCompactSupport f := by
  refine hg.mono fun x hx hgx ↦ hx ?_
  exact le_antisymm ((le_iff.1 hfg x).trans_eq hgx) (nonneg_iff.1 hf x)

variable [OpensMeasurableSpace X]

/-- `compactSupportTrace μ` is a trace. -/
theorem isTrace_compactSupportTrace (μ : Measure X) : IsTrace (compactSupportTrace μ) where
  map_add_of_nonneg f g hf hg := by
    by_cases h : HasCompactSupport (f + g)
    · rw [compactSupportTrace_of_hasCompactSupport μ h,
        compactSupportTrace_of_hasCompactSupport μ
          (hasCompactSupport_of_le hf (le_add_of_nonneg_right hg) h),
        compactSupportTrace_of_hasCompactSupport μ
          (hasCompactSupport_of_le hg (le_add_of_nonneg_left hf) h),
        μ.isTrace_integralTrace.map_add_of_nonneg hf hg]
    · rw [compactSupportTrace_of_not_hasCompactSupport μ h, eq_comm, ENNReal.add_eq_top]
      by_contra! hfg
      exact h <| .add (by_contra fun h' ↦ hfg.1 (compactSupportTrace_of_not_hasCompactSupport μ h'))
        (by_contra fun h' ↦ hfg.2 (compactSupportTrace_of_not_hasCompactSupport μ h'))
  map_nnreal_smul_of_nonneg c f hf := by
    rcases eq_or_ne c 0 with rfl | hc
    · have h0 : HasCompactSupport (0 : C₀(X, ℂ)) := HasCompactSupport.zero
      simp [compactSupportTrace_of_hasCompactSupport μ h0, μ.isTrace_integralTrace.map_zero]
    have hiff : HasCompactSupport ((c : ℝ) • f) ↔ HasCompactSupport f := by
      have : Function.support ((c : ℝ) • f : C₀(X, ℂ)) = Function.support f := by
        ext x
        simp [hc]
      simp only [HasCompactSupport, tsupport, this]
    by_cases h : HasCompactSupport f
    · rw [compactSupportTrace_of_hasCompactSupport μ h,
        compactSupportTrace_of_hasCompactSupport μ (hiff.2 h),
        μ.isTrace_integralTrace.map_nnreal_smul_of_nonneg c hf]
    · rw [compactSupportTrace_of_not_hasCompactSupport μ h,
        compactSupportTrace_of_not_hasCompactSupport μ (mt hiff.1 h),
        ENNReal.mul_top (by simpa using hc)]
  map_star_mul_self f := by rw [mul_comm]

/-- If a positive function without compact support is integrable, then `compactSupportTrace μ` is
not semifinite. -/
theorem not_isSemifinite_compactSupportTrace {μ : Measure X} {f : C₀(X, ℂ)} (hf : 0 ≤ f)
    (hfc : ¬ HasCompactSupport f) (hi : Integrable f μ) :
    ¬ IsSemifinite (compactSupportTrace μ) := by
  intro h
  have h1 := (isSemifinite_iff.1 h hf).symm.trans
    (compactSupportTrace_of_not_hasCompactSupport μ hfc)
  refine (Measure.integralTrace_lt_top_iff.2 hi).not_ge (h1.ge.trans <| iSup₂_le fun g hg ↦ ?_)
  have hgc : HasCompactSupport g := by_contra fun h' ↦
    hg.2.2.ne (compactSupportTrace_of_not_hasCompactSupport μ h')
  rw [compactSupportTrace_of_hasCompactSupport μ hgc]
  exact μ.isTrace_integralTrace.mono hg.1 hg.2.1

variable [LocallyCompactSpace X] [T2Space X]

/-- `compactSupportTrace μ` is densely defined if `μ` is finite on compact sets. -/
theorem isDenselyDefined_compactSupportTrace (μ : Measure X) [IsFiniteMeasureOnCompacts μ] :
    IsDenselyDefined (compactSupportTrace μ) := by
  refine (isTrace_compactSupportTrace μ).isDenselyDefined_iff_forall_mem_pedersenIdeal.2
    fun f hf _ ↦ ?_
  have hfc := mem_pedersenIdeal_zeroAtInfty_iff.1 hf
  rw [compactSupportTrace_of_hasCompactSupport μ hfc, Measure.integralTrace_lt_top_iff]
  exact (map_continuous f).integrable_of_hasCompactSupport hfc

/-- The lower semicontinuous envelope of `compactSupportTrace μ` is the trace of `μ`. -/
theorem lowerEnvelope_compactSupportTrace (μ : Measure X) :
    EqOn ({f | 0 ≤ f}.lowerEnvelope (compactSupportTrace μ)) μ.integralTrace {f | 0 ≤ f} := by
  have hlsc := μ.lowerSemicontinuous_integralTrace.lowerSemicontinuousOn {f | 0 ≤ f}
  refine fun f hf ↦ le_antisymm ?_ (hlsc.le_lowerEnvelope (fun g _ ↦ ?_) f hf)
  · refine μ.isTrace_integralTrace.le_of_forall_mem_pedersenIdeal
      (lowerSemicontinuousOn_lowerEnvelope fun _ _ ↦ by isBoundedDefault) (fun g hg hg₀ ↦ ?_) hf
    exact (lowerEnvelope_le hg₀ (by isBoundedDefault)).trans_eq
      (compactSupportTrace_of_hasCompactSupport μ (mem_pedersenIdeal_zeroAtInfty_iff.1 hg))
  · by_cases hg : HasCompactSupport g
    · rw [compactSupportTrace_of_hasCompactSupport μ hg]
    · simp [compactSupportTrace_of_not_hasCompactSupport μ hg]

/-- If a positive function without compact support is integrable, then `compactSupportTrace μ` is
not lower semicontinuous. -/
theorem not_lowerSemicontinuousOn_compactSupportTrace {μ : Measure X} {f : C₀(X, ℂ)} (hf : 0 ≤ f)
    (hfc : ¬ HasCompactSupport f) (hi : Integrable f μ) :
    ¬ LowerSemicontinuousOn (compactSupportTrace μ) {f | 0 ≤ f} := by
  intro h
  have h1 := (eqOn_lowerEnvelope_iff fun _ _ ↦ by isBoundedDefault).2 h hf
  rw [lowerEnvelope_compactSupportTrace μ hf,
    compactSupportTrace_of_not_hasCompactSupport μ hfc] at h1
  exact (Measure.integralTrace_lt_top_iff.2 hi).ne h1

/-! ### The trace on `c₀` -/

/-- The sequence `n ↦ 1 / (n + 1)²`, as an element of `C₀(ℕ, ℂ)`. -/
noncomputable def invSq : C₀(ℕ, ℂ) where
  toFun n := (((n + 1 : ℝ) ^ 2)⁻¹ : ℝ)
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop, ← Complex.ofReal_zero]
    refine (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp ?_)
    exact (Filter.tendsto_pow_atTop two_ne_zero).comp
      (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

/-- The value of `invSq`. -/
@[simp]
theorem invSq_apply (n : ℕ) : invSq n = (((n + 1 : ℝ) ^ 2)⁻¹ : ℝ) :=
  (rfl)

private theorem not_hasCompactSupport_invSq : ¬ HasCompactSupport invSq := by
  intro h
  have hs : Function.support invSq = univ := eq_univ_of_forall fun n ↦ by
    simp only [Function.mem_support, invSq_apply, ne_eq, Complex.ofReal_eq_zero]
    positivity
  have := h.isCompact
  rw [tsupport, hs, closure_univ] at this
  exact infinite_univ this.finite_of_discrete

private theorem integrable_invSq : Integrable invSq Measure.count := by
  rw [integrable_count_iff]
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
  refine h.congr fun n ↦ ?_
  rw [invSq_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  push_cast
  -- Both sides are `((n + 1) ^ 2)⁻¹`.
  rfl

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

private theorem invSq_nonneg : 0 ≤ invSq :=
  nonneg_iff.2 fun n ↦ by
    rw [invSq_apply]
    exact Complex.zero_le_real.2 (by positivity)

/-- The lower semicontinuous envelope of the trace on `c₀` that is the sum on finitely supported
positive sequences and `∞` on the others is the sum. -/
theorem lowerEnvelope_compactSupportTrace_count :
    EqOn ({f | 0 ≤ f}.lowerEnvelope (compactSupportTrace (Measure.count (α := ℕ))))
      (fun f ↦ ∑' n, ‖f n‖ₑ) {f | 0 ≤ f} := fun f hf ↦ by
  rw [lowerEnvelope_compactSupportTrace _ hf, Measure.integralTrace_apply, lintegral_count]

/-- The trace on `c₀` that is the sum on finitely supported positive sequences and `∞` on the
others is not lower semicontinuous. -/
theorem not_lowerSemicontinuousOn_compactSupportTrace_count :
    ¬ LowerSemicontinuousOn (compactSupportTrace (Measure.count (α := ℕ))) {f | 0 ≤ f} :=
  not_lowerSemicontinuousOn_compactSupportTrace invSq_nonneg not_hasCompactSupport_invSq
    integrable_invSq

/-- The trace on `c₀` that is the sum on finitely supported positive sequences and `∞` on the
others is not semifinite. -/
theorem not_isSemifinite_compactSupportTrace_count :
    ¬ IsSemifinite (compactSupportTrace (Measure.count (α := ℕ))) :=
  not_isSemifinite_compactSupportTrace invSq_nonneg not_hasCompactSupport_invSq integrable_invSq

end TauCeti.TraceExamples
