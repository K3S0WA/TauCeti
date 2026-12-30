/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Predual.WeakStarClosed
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Ultraweak

/-!
# Preduals of ultraweakly closed subspaces of bounded operators

Let `E` and `F` be Hilbert spaces over `𝕜 = ℝ` or `ℂ` and let `V` be a subspace of the bounded
operators `F → E`. This file defines the space `V.ultraweakDual` of the ultraweakly continuous
linear functionals on `V`, as a subspace of the Banach dual of `V`. Its elements are the
functionals `X ↦ Tr (X T)` for trace-class operators `T : E → F`
(`Submodule.mem_ultraweakDual_iff_exists_trace_comp_eq`), and pointwise convergence on them is the
ultraweak topology of `V` (`Submodule.isInducing_evalOn_ultraweakDual`). If `E` and `F` are
separable, then so is `V.ultraweakDual`.

If `V` is ultraweakly closed, then `V.ultraweakDual` is a predual of `V`
(`Submodule.isPredual_ultraweakDual`), and it is isometrically the quotient of the trace class by
the operators `T` with `Tr (X T) = 0` for all `X ∈ V`
(`Submodule.quotientKerTracePairingEquiv`). So the norm of a functional in `V.ultraweakDual` is the
infimum of the trace norms of the operators `T` that represent it
(`Submodule.exists_trace_comp_eq_of_norm_lt`).

## References

* J. Dixmier, *Von Neumann Algebras*, North-Holland, 1981, Part I, Chapter 3.
* M. Takesaki, *Theory of Operator Algebras I*, Springer, 1979, Chapter II, §2.
-/

public section

noncomputable section

open TauCeti TauCeti.OperatorIdealFamily TauCeti.ContinuousLinearMapUltraweak
open scoped Topology

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

namespace Submodule

variable (V : Submodule 𝕜 (F →L[𝕜] E))

/-- The ultraweakly continuous linear functionals on a subspace `V` of bounded operators: the
continuous linear functionals on `V` that are also continuous when `V` is regarded as a subspace of
the bounded operators with the ultraweak topology. -/
def ultraweakDual : Submodule 𝕜 V.SubspaceDual where
  carrier := {φ | Continuous fun X : V.comap (linearEquiv 𝕜).toLinearMap ↦
    φ ⟨X.val.toCLM, X.property⟩}
  add_mem' hφ hψ := Continuous.add hφ hψ
  zero_mem' := continuous_const
  smul_mem' c _ hφ := Continuous.const_smul hφ c

variable {V}

theorem mem_ultraweakDual_iff {φ : V.SubspaceDual} :
    φ ∈ V.ultraweakDual ↔
      Continuous fun X : V.comap (linearEquiv 𝕜).toLinearMap ↦ φ ⟨X.val.toCLM, X.property⟩ :=
  Iff.rfl

variable [CompleteSpace E] [CompleteSpace F]

/-- A continuous linear functional on `V` is ultraweakly continuous exactly when it is
`X ↦ Tr (X T)` for a trace-class operator `T`. -/
theorem mem_ultraweakDual_iff_exists_trace_comp_eq {φ : V.SubspaceDual} :
    φ ∈ V.ultraweakDual ↔ ∃ T : ((traceClass 𝕜).operatorGauge E F).Carrier, ∀ X : V,
      φ X = ((X : F →L[𝕜] E) ∘L T.toContinuousLinearMap).trace := by
  refine ⟨fun h ↦ ?_, fun ⟨T, h⟩ ↦ ?_⟩
  · -- By Hahn–Banach `φ` extends to an ultraweakly continuous functional on all operators.
    let r : V.comap (linearEquiv 𝕜).toLinearMap →ₗ[𝕜] V :=
      (linearEquiv 𝕜).toLinearMap.restrict fun _ hX ↦ hX
    have := (withSeminorms (𝕜 := 𝕜) (E := F) (F := E)).toPolynormableSpace
    obtain ⟨ψ, hψ⟩ := StrongDual.exists_extension _ ⟨φ.toLinearMap ∘ₗ r, mem_ultraweakDual_iff.1 h⟩
    obtain ⟨T, hT⟩ := (continuous_iff_exists_trace_comp_eq ψ.toLinearMap).1 ψ.continuous
    exact ⟨T, fun X ↦ (hψ ⟨ofCLM X, X.property⟩).symm.trans (hT (ofCLM X))⟩
  · rw [mem_ultraweakDual_iff]
    exact ((continuous_trace_comp T).comp continuous_subtypeVal).congr fun X ↦
      (h ⟨X.val.toCLM, X.property⟩).symm

variable (V)

/-- The restriction of a linear isometry to a subspace. It is stated for an arbitrary normed space
so that instances on a subspace of the bounded operators are found through its norm. -/
private def restrictIsometry {D Y : Type*} [NormedAddCommGroup D] [NormedSpace 𝕜 D]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (e : D ≃ₗᵢ[𝕜] Y) (W : Submodule 𝕜 D) : W →ₗᵢ[𝕜] Y :=
  e.toLinearIsometry.comp W.subtypeₗᵢ

/-- The continuous linear map that sends a trace-class operator `T` to the functional `X ↦ Tr (X T)`
on the subspace `V` of the bounded operators. -/
def tracePairing : ((traceClass 𝕜).operatorGauge E F).Carrier →L[𝕜] V.SubspaceDual :=
  (restrictIsometry (traceClassDualEquiv 𝕜 E F) V).toContinuousLinearMap.flip

@[simp]
theorem tracePairing_apply (T : ((traceClass 𝕜).operatorGauge E F).Carrier) (X : V) :
    V.tracePairing T X = ((X : F →L[𝕜] E) ∘L T.toContinuousLinearMap).trace :=
  traceClassDualEquiv_apply (X : F →L[𝕜] E) T

/-- The functionals `X ↦ Tr (X T)` on `V`, for `T` of trace class, are the ultraweakly continuous
ones. -/
theorem range_tracePairing : LinearMap.range V.tracePairing.toLinearMap = V.ultraweakDual := by
  ext φ
  simp only [mem_ultraweakDual_iff_exists_trace_comp_eq, LinearMap.mem_range]
  exact exists_congr fun T ↦ ⟨fun h X ↦ by simp [← h], fun h ↦ ContinuousLinearMap.ext fun X ↦ by
    simp [h X]⟩

/-- The ultraweak topology on `V` is the topology of pointwise convergence on the ultraweakly
continuous functionals. -/
theorem isInducing_evalOn_ultraweakDual :
    Topology.IsInducing fun X : V.comap (linearEquiv 𝕜).toLinearMap ↦ StrongDual.toWeakDual
      (evalOn (𝕜 := 𝕜) (V := V) V.ultraweakDual ⟨X.val.toCLM, X.property⟩) := by
  let t : ((traceClass 𝕜).operatorGauge E F).Carrier →L[𝕜] V.ultraweakDual :=
    V.tracePairing.codRestrict _ fun T ↦ V.range_tracePairing ▸ ⟨T, rfl⟩
  refine .of_comp (WeakDual.continuous_of_continuous_eval fun φ ↦
    (mem_ultraweakDual_iff.1 φ.property).congr fun X ↦ (evalOn_apply _ _ φ).symm)
    (g := fun ψ ↦ StrongDual.toWeakDual ((WeakDual.toStrongDual ψ).comp t))
    (WeakDual.continuous_of_continuous_eval fun T ↦ WeakDual.continuous_eval continuous_id (t T)) ?_
  convert (traceClassUltraweakEquiv 𝕜 E F).toHomeomorph.isInducing.comp .subtypeVal
  refine funext fun X ↦ DFunLike.ext _ _ fun T ↦ ?_
  exact ((evalOn_apply _ _ (t T)).trans (V.tracePairing_apply T ⟨X.val.toCLM, X.property⟩)).trans
    (traceClassUltraweakEquiv_apply X.val T).symm

/-- If `E` and `F` are separable, then so is the space of ultraweakly continuous functionals on `V`,
as a subspace of the Banach dual. -/
instance [TopologicalSpace.SeparableSpace E] [TopologicalSpace.SeparableSpace F] :
    TopologicalSpace.SeparableSpace V.ultraweakDual := by
  rw [← range_tracePairing]
  exact Set.rangeFactorization_surjective.denseRange.separableSpace
    (V.tracePairing.continuous.subtype_mk Set.mem_range_self)

variable (hV : IsClosed (ofCLM '' (V : Set (F →L[𝕜] E))))

include hV

private theorem isClosed_range_restrictIsometry :
    IsClosed (Set.range fun X ↦
      StrongDual.toWeakDual (restrictIsometry (traceClassDualEquiv 𝕜 E F) V X)) := by
  convert (traceClassUltraweakEquiv 𝕜 E F).toHomeomorph.isClosedMap _ hV
  rw [Set.image_image, Set.image_eq_range]
  refine congrArg Set.range (funext fun X ↦ DFunLike.ext _ _ fun T ↦ ?_)
  exact (V.tracePairing_apply T X).trans (traceClassUltraweakEquiv_apply (ofCLM X) T).symm

/-- **The predual of an ultraweakly closed subspace** of the bounded operators is the space of its
ultraweakly continuous linear functionals. -/
theorem isPredual_ultraweakDual : IsPredual (𝕜 := 𝕜) (V := V) V.ultraweakDual := by
  rw [← range_tracePairing]
  exact (restrictIsometry (traceClassDualEquiv 𝕜 E F) V).isPredual_range_flip
    (V.isClosed_range_restrictIsometry hV)

/-- The space of ultraweakly continuous functionals on an ultraweakly closed subspace `V` of the
bounded operators is isometrically the quotient of the trace class by the operators `T` with
`Tr (X T) = 0` for all `X ∈ V`. -/
def quotientKerTracePairingEquiv :
    (((traceClass 𝕜).operatorGauge E F).Carrier ⧸ LinearMap.ker V.tracePairing.toLinearMap)
      ≃ₗᵢ[𝕜] V.ultraweakDual :=
  ((restrictIsometry (traceClassDualEquiv 𝕜 E F) V).quotientKerFlipEquiv
    (V.isClosed_range_restrictIsometry hV)).trans (.ofEq _ _ V.range_tracePairing)

@[simp]
theorem coe_quotientKerTracePairingEquiv_mk (T : ((traceClass 𝕜).operatorGauge E F).Carrier) :
    (V.quotientKerTracePairingEquiv hV (Submodule.Quotient.mk T) : V.SubspaceDual) =
      V.tracePairing T :=
  LinearIsometry.coe_quotientKerFlipEquiv_mk _ (V.isClosed_range_restrictIsometry hV) T

variable {V}

/-- An ultraweakly continuous functional `φ` on an ultraweakly closed subspace is `X ↦ Tr (X T)` for
trace-class operators `T` of trace norm arbitrarily close to `‖φ‖`. -/
theorem exists_trace_comp_eq_of_norm_lt {φ : V.SubspaceDual} (hφ : φ ∈ V.ultraweakDual) {r : ℝ}
    (hr : ‖φ‖ < r) : ∃ T : ((traceClass 𝕜).operatorGauge E F).Carrier, ‖T‖ < r ∧
      ∀ X : V, φ X = ((X : F →L[𝕜] E) ∘L T.toContinuousLinearMap).trace := by
  let e := V.quotientKerTracePairingEquiv hV
  obtain ⟨T, hT, hlt⟩ := Submodule.Quotient.norm_mk_lt (e.symm ⟨φ, hφ⟩) (sub_pos.2 hr)
  have hn : ‖e.symm ⟨φ, hφ⟩‖ = ‖φ‖ := e.symm.norm_map _
  refine ⟨T, by linarith, fun X ↦ ?_⟩
  rw [← tracePairing_apply, ← coe_quotientKerTracePairingEquiv_mk V hV, hT, e.apply_symm_apply]

end Submodule
