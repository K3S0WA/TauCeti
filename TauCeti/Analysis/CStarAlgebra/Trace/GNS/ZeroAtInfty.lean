/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Trace.GNS.Basic
public import TauCeti.Analysis.CStarAlgebra.Trace.ZeroAtInfty
public import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# The GNS representation of the trace of a measure

Let `μ` be a regular Borel measure on a locally compact Hausdorff space `X`, and `τ_μ(f) = ∫ f dμ`
its trace on `C₀(X, ℂ)` (`MeasureTheory.Measure.integralTrace`). Its GNS space is `L²(X, μ)`:
sending the class of `f ∈ C₀(X, ℂ) ∩ L²(μ)` to `f` extends to a unitary
(`MeasureTheory.Measure.gnsIntegralTraceEquiv`). Under this unitary, the GNS representation is the
multiplication of functions in `L²(X, μ)` by functions in `C₀(X, ℂ)`, and the conjugation `J` of the
GNS space is complex conjugation.

## Main results

* `MeasureTheory.Measure.gnsIntegralTraceEquiv`: the unitary from the GNS space to `L²(X, μ)`.
* `MeasureTheory.Measure.gnsIntegralTraceEquiv_gnsNonUnitalStarAlgHom`: the representation.
* `MeasureTheory.Measure.gnsIntegralTraceEquiv_gnsConj`: the conjugation.
-/

public section

open MeasureTheory TauCeti
open scoped CStarAlgebra ComplexOrder ENNReal ZeroAtInfty

namespace MeasureTheory.Measure

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [PartialOrder C₀(X, ℂ)] [StarOrderedRing C₀(X, ℂ)] (μ : Measure X)

private theorem memLp_coe (f : μ.isTrace_integralTrace.sqIntegrableSubmodule) :
    MemLp (f : C₀(X, ℂ)) 2 μ :=
  mem_sqIntegrable_integralTrace_iff.1 (μ.isTrace_integralTrace.coe_mem_sqIntegrable f)

/-- The class in `L²(X, μ)` of a square-integrable function in `C₀(X, ℂ)`. -/
private noncomputable def sqIntegrableToLp :
    μ.isTrace_integralTrace.sqIntegrableSubmodule →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := (μ.memLp_coe f).toLp
  map_add' f g := MemLp.toLp_add (μ.memLp_coe f) (μ.memLp_coe g)
  map_smul' c f := MemLp.toLp_const_smul c (μ.memLp_coe f)

private theorem norm_sqIntegrableToLp (f : μ.isTrace_integralTrace.sqIntegrableSubmodule) :
    ‖μ.sqIntegrableToLp f‖ = ‖μ.isTrace_integralTrace.toGNS f‖ := by
  have hf := (μ.memLp_coe f).aestronglyMeasurable
  have h : μ.integralTrace (star (f : C₀(X, ℂ)) * f) = eLpNorm (f : C₀(X, ℂ)) 2 μ ^ 2 := by
    rw [integralTrace_apply]
    have h2 := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf
    simp only [NNReal.coe_ofNat, ENNReal.rpow_ofNat, ENNReal.coe_ofNat] at h2
    simp [h2, eNorm_mul, sq]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), IsTrace.norm_toGNS_sq, h, ENNReal.toReal_pow]
  exact congrArg (· ^ 2) (Lp.norm_toLp _ (μ.memLp_coe f))

private theorem denseRange_sqIntegrableToLp [LocallyCompactSpace X] [T2Space X] [μ.Regular] :
    DenseRange μ.sqIntegrableToLp := by
  refine fun g ↦ EMetric.mem_closure_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  obtain ⟨φ, hφc, hφ, hφ', hφm⟩ := (Lp.memLp g).exists_hasCompactSupport_eLpNorm_sub_le
    (by simp) hδ.ne'
  let f : C₀(X, ℂ) := ⟨⟨φ, hφ'⟩, hφc.is_zero_at_infty⟩
  let f' : μ.isTrace_integralTrace.sqIntegrableSubmodule :=
    ⟨f, μ.isTrace_integralTrace.mem_sqIntegrableSubmodule.2
      (mem_sqIntegrable_integralTrace_iff.2 hφm)⟩
  refine ⟨μ.sqIntegrableToLp f', ⟨f', rfl⟩, ?_⟩
  have h : edist g (hφm.toLp φ) = eLpNorm (⇑g - φ) 2 μ := by
    rw [Lp.edist_def]
    exact eLpNorm_congr_ae (.sub .rfl hφm.coeFn_toLp)
  exact (h.trans_le hφ).trans_lt hδε

variable [LocallyCompactSpace X] [T2Space X] [μ.Regular]

/-- The **GNS space of the trace of a measure** is `L²(X, μ)`: the unitary that sends the class of
`f ∈ C₀(X, ℂ) ∩ L²(μ)` to `f`. -/
noncomputable def gnsIntegralTraceEquiv : μ.isTrace_integralTrace.GNS ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  (LinearEquiv.refl ℂ _).extendOfIsometry μ.isTrace_integralTrace.toGNS μ.sqIntegrableToLp
    μ.isTrace_integralTrace.denseRange_toGNS μ.denseRange_sqIntegrableToLp
    fun f ↦ by rw [LinearEquiv.refl_apply, norm_sqIntegrableToLp]

/-- The unitary from the GNS space to `L²(X, μ)` sends the class of `f` to `f`. -/
@[simp]
theorem gnsIntegralTraceEquiv_toGNS (f : μ.isTrace_integralTrace.sqIntegrableSubmodule)
    (hf : MemLp (f : C₀(X, ℂ)) 2 μ) :
    μ.gnsIntegralTraceEquiv (μ.isTrace_integralTrace.toGNS f) = hf.toLp := by
  rw [gnsIntegralTraceEquiv, LinearEquiv.extendOfIsometry_eq, LinearEquiv.refl_apply]
  -- The class of `f` in `L²(X, μ)` does not depend on the proof that `f` is square-integrable.
  rfl

/-- Under the identification of the GNS space with `L²(X, μ)`, the GNS representation is
multiplication by functions in `C₀(X, ℂ)`. -/
theorem gnsIntegralTraceEquiv_gnsNonUnitalStarAlgHom (f : C₀(X, ℂ))
    (ξ : μ.isTrace_integralTrace.GNS) :
    μ.gnsIntegralTraceEquiv (μ.isTrace_integralTrace.gnsNonUnitalStarAlgHom f ξ) =
      BoundedContinuousFunction.mulLpL μ 2 f.toBCF (μ.gnsIntegralTraceEquiv ξ) := by
  induction ξ using μ.isTrace_integralTrace.denseRange_toGNS.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih g =>
    have hfg : MemLp (f * (g : C₀(X, ℂ)) : C₀(X, ℂ)) 2 μ := mem_sqIntegrable_integralTrace_iff.1 <|
      μ.isTrace_integralTrace.mul_mem_sqIntegrable_left f
        (μ.isTrace_integralTrace.coe_mem_sqIntegrable g)
    rw [IsTrace.gnsNonUnitalStarAlgHom_apply_toGNS, gnsIntegralTraceEquiv_toGNS _ _ hfg,
      gnsIntegralTraceEquiv_toGNS _ _ (μ.memLp_coe g)]
    refine Lp.ext ?_
    filter_upwards [hfg.coeFn_toLp, (μ.memLp_coe g).coeFn_toLp,
      BoundedContinuousFunction.coeFn_mulLpL μ 2 f.toBCF (μ.memLp_coe g).toLp] with x h₁ h₂ h₃
    rw [h₁, h₃, h₂]
    simp

/-- Under the identification of the GNS space with `L²(X, μ)`, the conjugation of the GNS space is
complex conjugation. -/
theorem gnsIntegralTraceEquiv_gnsConj (ξ : μ.isTrace_integralTrace.GNS) :
    μ.gnsIntegralTraceEquiv (μ.isTrace_integralTrace.gnsConj ξ) =
      star (μ.gnsIntegralTraceEquiv ξ) := by
  induction ξ using μ.isTrace_integralTrace.denseRange_toGNS.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih g =>
    have hg : MemLp (star (g : C₀(X, ℂ)) : C₀(X, ℂ)) 2 μ := mem_sqIntegrable_integralTrace_iff.1 <|
      μ.isTrace_integralTrace.star_mem_sqIntegrable
        (μ.isTrace_integralTrace.coe_mem_sqIntegrable g)
    rw [IsTrace.gnsConj_apply_toGNS, gnsIntegralTraceEquiv_toGNS _ _ hg,
      gnsIntegralTraceEquiv_toGNS _ _ (μ.memLp_coe g)]
    refine Lp.ext ?_
    filter_upwards [hg.coeFn_toLp, (μ.memLp_coe g).coeFn_toLp,
      Lp.coeFn_star (μ.memLp_coe g).toLp] with x h₁ h₂ h₃
    rw [h₁, h₃, Pi.star_apply, h₂]
    simp

end MeasureTheory.Measure
