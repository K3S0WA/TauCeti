/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
public import TauCeti.Analysis.CStarAlgebra.Trace.ZeroAtInfty
public import TauCeti.Topology.Semicontinuity.Envelope
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.CStarAlgebra.PedersenIdeal.ZeroAtInfty
import TauCeti.Analysis.CStarAlgebra.Trace.PedersenIdeal

/-!
# Densely defined traces on `C₀(X, ℂ)` and Radon measures

Let `X` be a locally compact Hausdorff space. A densely defined trace `τ` on the commutative
C⋆-algebra `C₀(X, ℂ)` is finite on positive functions with compact support, so by the
Riesz–Markov–Kakutani theorem there it is the integral for a regular Borel measure, the
*Riesz measure* of `τ` (`TauCeti.IsTrace.rieszMeasure`). On all positive functions, the trace of
this measure is the lower semicontinuous envelope of `τ`
(`TauCeti.IsTrace.eqOn_integralTrace_rieszMeasure_lowerEnvelope`), so it is equal to `τ` iff `τ` is
lower semicontinuous (`TauCeti.IsTrace.eqOn_integralTrace_rieszMeasure_iff`).

So regular Borel measures on `X` correspond to the densely defined lower semicontinuous traces on
`C₀(X, ℂ)`, where traces are compared on positive functions: every such trace is the trace of a
unique regular measure (`TauCeti.IsTrace.existsUnique_regular_eqOn_integralTrace`).

## Main definitions

* `TauCeti.IsTrace.rieszMeasure`: the regular Borel measure of a densely defined trace.

## References

* Jacques Dixmier, *Traces sur les C*-algèbres*, Ann. Inst. Fourier (Grenoble) 13 (1963),
  219–262.
-/

public section

open CompactlySupportedContinuousMap MeasureTheory Set ZeroAtInftyContinuousMap
open scoped CompactlySupported CStarAlgebra ComplexOrder ENNReal NNReal ZeroAtInfty

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- A nonnegative function with compact support, as an element of `C₀(X, ℂ)`. -/
private noncomputable def toZeroAtInfty (f : C_c(X, ℝ≥0)) : C₀(X, ℂ) where
  toFun x := ((f x : ℝ) : ℂ)
  continuous_toFun := by fun_prop
  zero_at_infty' := (f.hasCompactSupport.comp_left (g := fun r : ℝ≥0 ↦ ((r : ℝ) : ℂ))
    (by simp)).is_zero_at_infty

private theorem toZeroAtInfty_apply (f : C_c(X, ℝ≥0)) (x : X) :
    toZeroAtInfty f x = ((f x : ℝ) : ℂ) :=
  rfl

private theorem toZeroAtInfty_mem_pedersenIdeal [LocallyCompactSpace X] [RegularSpace X]
    (f : C_c(X, ℝ≥0)) : toZeroAtInfty f ∈ pedersenIdeal C₀(X, ℂ) :=
  mem_pedersenIdeal_zeroAtInfty_iff.2 <|
    f.hasCompactSupport.comp_left (g := fun r : ℝ≥0 ↦ ((r : ℝ) : ℂ)) (by simp)

variable [PartialOrder C₀(X, ℂ)] [StarOrderedRing C₀(X, ℂ)]

private theorem toZeroAtInfty_nonneg (f : C_c(X, ℝ≥0)) : 0 ≤ toZeroAtInfty f :=
  nonneg_iff.2 fun x ↦ by simp [toZeroAtInfty_apply]

variable [LocallyCompactSpace X]

private theorem exists_toZeroAtInfty_eq [RegularSpace X] {f : C₀(X, ℂ)}
    (hf : f ∈ pedersenIdeal C₀(X, ℂ)) (hf₀ : 0 ≤ f) : ∃ g : C_c(X, ℝ≥0), toZeroAtInfty g = f :=
  ⟨⟨⟨fun x ↦ ‖f x‖₊, by fun_prop⟩,
    (mem_pedersenIdeal_zeroAtInfty_iff.1 hf).comp_left (g := fun z : ℂ ↦ ‖z‖₊) nnNorm_zero⟩,
    ZeroAtInftyContinuousMap.ext fun x ↦ RCLike.norm_of_nonneg' (nonneg_iff.1 hf₀ x)⟩

namespace IsTrace

variable [T2Space X] {τ : C₀(X, ℂ) → ℝ≥0∞}

/-- The restriction of a densely defined trace to nonnegative functions with compact support. -/
private noncomputable def compactlySupportedFunctional (hτ : IsTrace τ) (hd : IsDenselyDefined τ) :
    C_c(X, ℝ≥0) →ₗ[ℝ≥0] ℝ≥0 where
  toFun f := (τ (toZeroAtInfty f)).toNNReal
  map_add' f g := by
    rw [← ENNReal.toNNReal_add
        (hτ.map_lt_top_of_mem_pedersenIdeal hd (toZeroAtInfty_mem_pedersenIdeal f)
          (toZeroAtInfty_nonneg f)).ne
        (hτ.map_lt_top_of_mem_pedersenIdeal hd (toZeroAtInfty_mem_pedersenIdeal g)
          (toZeroAtInfty_nonneg g)).ne,
      ← hτ.map_add_of_nonneg (toZeroAtInfty_nonneg f) (toZeroAtInfty_nonneg g)]
    congr 2
    ext x
    simp [toZeroAtInfty_apply]
  map_smul' c f := by
    rw [RingHom.id_apply, smul_eq_mul, ← ENNReal.toNNReal_coe c, ← ENNReal.toNNReal_mul,
      ENNReal.toNNReal_coe, ← hτ.map_nnreal_smul_of_nonneg c (toZeroAtInfty_nonneg f)]
    congr 2
    ext x
    simp [toZeroAtInfty_apply]

variable [MeasurableSpace X] [BorelSpace X]

/-- The **Riesz measure** of a densely defined trace `τ` on `C₀(X, ℂ)`: the regular Borel measure
`μ` with `τ(f) = ∫ f dμ` for all positive functions `f` with compact support. -/
noncomputable def rieszMeasure (hτ : IsTrace τ) (hd : IsDenselyDefined τ) : Measure X :=
  NNRealRMK.rieszMeasure (hτ.compactlySupportedFunctional hd)

/-- The Riesz measure of a trace is regular. -/
instance regular_rieszMeasure (hτ : IsTrace τ) (hd : IsDenselyDefined τ) :
    (hτ.rieszMeasure hd).Regular :=
  inferInstanceAs (NNRealRMK.rieszMeasure _).Regular

/-- On positive functions with compact support, a densely defined trace is the integral for its
Riesz measure. -/
theorem integralTrace_rieszMeasure_of_hasCompactSupport (hτ : IsTrace τ) (hd : IsDenselyDefined τ)
    {f : C₀(X, ℂ)} (hf : HasCompactSupport f) (hf₀ : 0 ≤ f) :
    (hτ.rieszMeasure hd).integralTrace f = τ f := by
  have hP := mem_pedersenIdeal_zeroAtInfty_iff.2 hf
  obtain ⟨g, rfl⟩ := exists_toZeroAtInfty_eq hP hf₀
  have h := NNRealRMK.lintegral_rieszMeasure (hτ.compactlySupportedFunctional hd) g
  rw [Measure.integralTrace_apply]
  calc ∫⁻ x, ‖toZeroAtInfty g x‖ₑ ∂(hτ.rieszMeasure hd)
      = ∫⁻ x, g x ∂(hτ.rieszMeasure hd) :=
        lintegral_congr fun x ↦ by simp [toZeroAtInfty_apply, eNorm_eq_nnNorm]
    _ = τ (toZeroAtInfty g) := h.trans <|
        ENNReal.coe_toNNReal (hτ.map_lt_top_of_mem_pedersenIdeal hd hP hf₀).ne

/-- On positive functions, the trace of the Riesz measure of a densely defined trace `τ` is the
lower semicontinuous envelope of `τ`, the largest lower semicontinuous function below `τ`. -/
theorem eqOn_integralTrace_rieszMeasure_lowerEnvelope (hτ : IsTrace τ) (hd : IsDenselyDefined τ) :
    EqOn (hτ.rieszMeasure hd).integralTrace ({f | 0 ≤ f}.lowerEnvelope τ) {f | 0 ≤ f} := by
  have hlsc := (hτ.rieszMeasure hd).lowerSemicontinuous_integralTrace.lowerSemicontinuousOn
    {f | 0 ≤ f}
  have h (f : C₀(X, ℂ)) (hf : f ∈ pedersenIdeal C₀(X, ℂ)) (hf₀ : 0 ≤ f) :=
    hτ.integralTrace_rieszMeasure_of_hasCompactSupport hd
      (mem_pedersenIdeal_zeroAtInfty_iff.1 hf) hf₀
  refine fun f hf ↦ le_antisymm ?_ ?_
  · exact hlsc.le_lowerEnvelope
      (fun g hg ↦ hτ.le_of_forall_mem_pedersenIdeal hlsc (fun y hy hy₀ ↦ (h y hy hy₀).le) hg)
      f hf
  · exact (Measure.isTrace_integralTrace _).le_of_forall_mem_pedersenIdeal
      (lowerSemicontinuousOn_lowerEnvelope fun _ _ ↦ by isBoundedDefault)
      (fun y hy hy₀ ↦ (lowerEnvelope_le hy₀ (by isBoundedDefault)).trans (h y hy hy₀).ge) hf

/-- A densely defined trace on `C₀(X, ℂ)` is the trace of its Riesz measure on positive functions
iff it is lower semicontinuous. -/
theorem eqOn_integralTrace_rieszMeasure_iff (hτ : IsTrace τ) (hd : IsDenselyDefined τ) :
    EqOn (hτ.rieszMeasure hd).integralTrace τ {f | 0 ≤ f} ↔
      LowerSemicontinuousOn τ {f | 0 ≤ f} := by
  rw [← eqOn_lowerEnvelope_iff fun _ _ ↦ by isBoundedDefault]
  have h := hτ.eqOn_integralTrace_rieszMeasure_lowerEnvelope hd
  exact ⟨h.symm.trans, h.trans⟩

/-- A regular Borel measure is determined by its trace on positive functions. -/
theorem _root_.MeasureTheory.Measure.eq_of_eqOn_integralTrace {μ ν : Measure X} [μ.Regular]
    [ν.Regular] (h : EqOn μ.integralTrace ν.integralTrace {f | 0 ≤ f}) : μ = ν := by
  have key (ρ : Measure X) (f : C_c(X, ℝ≥0)) :
      ∫ x, (f x : ℝ) ∂ρ = (ρ.integralTrace (toZeroAtInfty f)).toReal := by
    rw [Measure.integralTrace_apply,
      ← integral_norm_eq_lintegral_eNorm (map_continuous _).aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun x ↦ by simp [toZeroAtInfty_apply])
  refine Measure.ext_of_integral_eq_on_compactlySupported_nnreal fun f ↦ ?_
  rw [key, key, h (toZeroAtInfty_nonneg f)]

/-- The Riesz measure of the trace of a regular Borel measure `μ` is `μ`. -/
@[simp]
theorem rieszMeasure_integralTrace {μ : Measure X} [μ.Regular]
    (hd : IsDenselyDefined μ.integralTrace) : μ.isTrace_integralTrace.rieszMeasure hd = μ :=
  Measure.eq_of_eqOn_integralTrace <| (eqOn_integralTrace_rieszMeasure_iff _ hd).2 <|
    μ.lowerSemicontinuous_integralTrace.lowerSemicontinuousOn _

/-- **Densely defined lower semicontinuous traces on `C₀(X, ℂ)` are Radon measures**: every such
trace is `f ↦ ∫ f dμ` on positive functions for a unique regular Borel measure `μ`. -/
theorem existsUnique_regular_eqOn_integralTrace (hτ : IsTrace τ) (hd : IsDenselyDefined τ)
    (hlsc : LowerSemicontinuousOn τ {f | 0 ≤ f}) :
    ∃! μ : Measure X, μ.Regular ∧ EqOn μ.integralTrace τ {f | 0 ≤ f} :=
  ⟨hτ.rieszMeasure hd, ⟨inferInstance, (hτ.eqOn_integralTrace_rieszMeasure_iff hd).2 hlsc⟩,
    fun _ ⟨_, hν⟩ ↦ Measure.eq_of_eqOn_integralTrace <|
      hν.trans ((hτ.eqOn_integralTrace_rieszMeasure_iff hd).2 hlsc).symm⟩

end IsTrace

end TauCeti
