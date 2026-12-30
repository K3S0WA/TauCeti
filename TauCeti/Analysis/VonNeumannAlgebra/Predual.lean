/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import TauCeti.Analysis.Normed.Module.Predual.ContinuousMap
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Predual
public import TauCeti.Analysis.VonNeumannAlgebra.Basic
public import TauCeti.Analysis.VonNeumannAlgebra.NormalFunctional
import TauCeti.Analysis.VonNeumannAlgebra.NormalFunctional.CompletelyAdditive
import TauCeti.Analysis.VonNeumannAlgebra.UltraweakClosure

/-!
# Preduals of W⋆-algebras

A C⋆-algebra is a `WStarAlgebra` exactly when it has a predual, as a subspace of its dual
(`wStarAlgebra_iff_exists_isPredual`). Hence, if `K` is compact Hausdorff and `C(K, ℂ)` is a
W⋆-algebra, then `K` is extremally disconnected (`WStarAlgebra.extremallyDisconnected`), and
`C([0, 1], ℂ)` is not a W⋆-algebra (`TauCeti.not_wStarAlgebra_continuousMap_unitInterval`).

The bounded operators on a complex Hilbert space form a W⋆-algebra, since they are the dual of the
trace class (`TauCeti.traceClassDualEquiv`). More generally, the ultraweakly continuous linear
functionals on a von Neumann algebra `M` on a Hilbert space `H` form a predual of `M`
(`VonNeumannAlgebra.predual`, `VonNeumannAlgebra.isPredual_predual`), so `M` is a W⋆-algebra. This
predual is separable if `H` is. Its elements are normal functionals
(`VonNeumannAlgebra.isNormalFunctional_of_mem_predual`).

## References

* M. Reed, B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, revised
  edition, Academic Press, 1980, §VI.6, for the dual of the trace class.
* S. Sakai, *C*-algebras and W*-algebras*, Springer, 1971.
-/

public section

/-- A W⋆-algebra has a predual, as a closed subspace of its dual. Mathlib's definition gives a
conjugate-linear identification with a dual space, which the star makes linear. -/
theorem WStarAlgebra.exists_isPredual (M : Type*) [CStarAlgebra M] [WStarAlgebra M] :
    ∃ P : Submodule ℂ (StrongDual ℂ M), P.IsPredual := by
  obtain ⟨X, _, _, _, ⟨e⟩⟩ := WStarAlgebra.exists_predual (M := M)
  exact ⟨_, (e.trans (starₗᵢ ℂ)).isPredual_topologicalClosure_range_functionalOfDual⟩

/-- A C⋆-algebra with a predual is a W⋆-algebra. -/
theorem Submodule.IsPredual.wStarAlgebra {M : Type*} [CStarAlgebra M]
    {P : Submodule ℂ (StrongDual ℂ M)} (hP : P.IsPredual) : WStarAlgebra M :=
  have : CompleteSpace P := hP.isClosed.completeSpace_coe
  ⟨P, inferInstance, inferInstance, this, ⟨hP.linearIsometryEquiv.symm.trans (starₗᵢ ℂ)⟩⟩

/-- A C⋆-algebra is a W⋆-algebra exactly when it has a predual, as a subspace of its dual. -/
theorem wStarAlgebra_iff_exists_isPredual {M : Type*} [CStarAlgebra M] :
    WStarAlgebra M ↔ ∃ P : Submodule ℂ (StrongDual ℂ M), P.IsPredual :=
  ⟨fun _ ↦ WStarAlgebra.exists_isPredual M, fun ⟨_, hP⟩ ↦ hP.wStarAlgebra⟩

/-- If `K` is compact Hausdorff and `C(K, ℂ)` is a W⋆-algebra, then `K` is extremally
disconnected. -/
theorem WStarAlgebra.extremallyDisconnected (K : Type*) [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [WStarAlgebra C(K, ℂ)] : ExtremallyDisconnected K :=
  let ⟨_, hP⟩ := WStarAlgebra.exists_isPredual C(K, ℂ)
  hP.extremallyDisconnected

/-- The C⋆-algebra of continuous complex functions on `[0, 1]` is not a W⋆-algebra. -/
theorem TauCeti.not_wStarAlgebra_continuousMap_unitInterval :
    ¬ WStarAlgebra C(unitInterval, ℂ) := fun _ ↦
  not_exists_isPredual_continuousMap_unitInterval (WStarAlgebra.exists_isPredual _)

/-- The bounded operators on a complex Hilbert space form a W⋆-algebra. Their predual is the
trace class: a functional on it is `T ↦ Tr (X T)` for a unique bounded operator `X`, and `X⋆`
depends conjugate-linearly on the functional, as Mathlib's definition requires. -/
instance (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] : WStarAlgebra (H →L[ℂ] H) :=
  ⟨_, inferInstance, inferInstance, inferInstance,
    ⟨(TauCeti.traceClassDualEquiv ℂ H H).symm.trans (starₗᵢ ℂ)⟩⟩

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H)

/-- The identity from a von Neumann algebra to its underlying subspace of the bounded operators. -/
private noncomputable def toSubmoduleₗᵢ :
    M.toStarSubalgebra ≃ₗᵢ[ℂ] Subalgebra.toSubmodule M.toStarSubalgebra.toSubalgebra :=
  ⟨(Subalgebra.toSubmoduleEquiv M.toStarSubalgebra.toSubalgebra).symm, fun _ ↦ rfl⟩

/-- **The predual of a von Neumann algebra** on a Hilbert space: the ultraweakly continuous linear
functionals, as a subspace of the Banach dual. -/
noncomputable def predual : Submodule ℂ (StrongDual ℂ M.toStarSubalgebra) :=
  (Subalgebra.toSubmodule M.toStarSubalgebra.toSubalgebra).ultraweakDual.comap
    ((M.toSubmoduleₗᵢ.symm : _ →L[ℂ] M.toStarSubalgebra).precomp ℂ).toLinearMap

variable {M}

theorem mem_predual_iff_continuous {φ : StrongDual ℂ M.toStarSubalgebra} :
    φ ∈ M.predual ↔ Continuous fun X :
      {X : TauCeti.ContinuousLinearMapUltraweak ℂ H H // X.toCLM ∈ M.toStarSubalgebra} ↦
        φ ⟨X.val.toCLM, X.property⟩ :=
  Submodule.mem_ultraweakDual_iff

/-- The predual of `M` consists of the functionals `x ↦ Tr (x T)` for trace-class operators `T`. -/
theorem mem_predual_iff_exists_trace_comp_eq {φ : StrongDual ℂ M.toStarSubalgebra} :
    φ ∈ M.predual ↔ ∃ T : ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).Carrier,
      ∀ x : M.toStarSubalgebra, φ x = ((x : H →L[ℂ] H) ∘L T.toContinuousLinearMap).trace :=
  Submodule.mem_ultraweakDual_iff_exists_trace_comp_eq

/-- The functionals in the predual of `M` are normal. -/
theorem isNormalFunctional_of_mem_predual {φ : StrongDual ℂ M.toStarSubalgebra}
    (hφ : φ ∈ M.predual) : M.IsNormalFunctional φ.toLinearMap :=
  have ⟨T, hT⟩ := mem_predual_iff_exists_trace_comp_eq.1 hφ
  isNormalFunctional_of_continuousOn
    (TauCeti.ContinuousLinearMapUltraweak.continuous_trace_comp T).continuousOn hT

variable (M) in
/-- The continuous linear map that sends a trace-class operator `T` to the functional `x ↦ Tr (x T)`
on `M`. -/
noncomputable def tracePairing :
    ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).Carrier →L[ℂ]
      StrongDual ℂ M.toStarSubalgebra :=
  (M.toSubmoduleₗᵢ.toContinuousLinearEquiv.toContinuousLinearMap.precomp ℂ).comp
    (Subalgebra.toSubmodule M.toStarSubalgebra.toSubalgebra).tracePairing

@[simp]
theorem tracePairing_apply
    (T : ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).Carrier)
    (x : M.toStarSubalgebra) :
    M.tracePairing T x = ((x : H →L[ℂ] H) ∘L T.toContinuousLinearMap).trace :=
  Submodule.tracePairing_apply _ T (M.toSubmoduleₗᵢ x)

variable (M) in
/-- The predual of `M` is the range of the trace pairing. -/
theorem range_tracePairing : LinearMap.range M.tracePairing.toLinearMap = M.predual := by
  ext φ
  simp only [mem_predual_iff_exists_trace_comp_eq, LinearMap.mem_range]
  exact exists_congr fun T ↦ ⟨fun h x ↦ by simp [← h], fun h ↦ ContinuousLinearMap.ext fun x ↦ by
    simp [h x]⟩

/-- A functional `φ` in the predual is `x ↦ Tr (x T)` for trace-class operators `T` of trace norm
arbitrarily close to `‖φ‖`. -/
theorem exists_trace_comp_eq_of_norm_lt {φ : StrongDual ℂ M.toStarSubalgebra}
    (hφ : φ ∈ M.predual) {r : ℝ} (hr : ‖φ‖ < r) :
    ∃ T : ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).Carrier, ‖T‖ < r ∧
      ∀ x : M.toStarSubalgebra, φ x = ((x : H →L[ℂ] H) ∘L T.toContinuousLinearMap).trace :=
  Submodule.exists_trace_comp_eq_of_norm_lt M.isClosed_image_ultraweakOfCLM hφ <| hr.trans_le' <|
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦
      φ.le_opNorm (M.toSubmoduleₗᵢ.symm x)

variable (M)

theorem isPredual_predual : M.predual.IsPredual :=
  (Submodule.isPredual_ultraweakDual _ M.isClosed_image_ultraweakOfCLM).comap M.toSubmoduleₗᵢ

/-- **Von Neumann algebras are W⋆-algebras.** Mathlib's definition asks for a conjugate-linear
identification of the algebra with a dual space. Here it is the linear one with the dual of the
predual, composed with the star. Equivalently, the algebra is the dual of the conjugate Banach space
of the predual. -/
instance : WStarAlgebra M.toStarSubalgebra := M.isPredual_predual.wStarAlgebra

/-- The predual of a von Neumann algebra on a separable Hilbert space is separable. -/
instance [TopologicalSpace.SeparableSpace H] : TopologicalSpace.SeparableSpace M.predual := by
  rw [← range_tracePairing]
  exact (TopologicalSpace.isSeparable_range M.tracePairing.continuous).separableSpace

end VonNeumannAlgebra
