/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Representation.VectorFunctional
public import TauCeti.Analysis.VonNeumannAlgebra.Predual
import TauCeti.Analysis.CStarAlgebra.GNS.Nondegenerate
import TauCeti.Analysis.CStarAlgebra.Representation.HilbertSum
import TauCeti.Analysis.Normed.Module.Dual.Goldstine
import TauCeti.Analysis.VonNeumannAlgebra.Kaplansky
import TauCeti.Analysis.VonNeumannAlgebra.Predual.Mul
import TauCeti.Analysis.VonNeumannAlgebra.Predual.Star
import TauCeti.Topology.MapClusterPt

/-!
# Sakai's theorem

Let `A` be a unital C⋆-algebra with a predual `P`, as a subspace of its dual. A representation `π`
of `A` on a Hilbert space is normal if all its matrix coefficients `a ↦ ⟪ξ, π a η⟫` belong to `P`
(`Submodule.IsNormalRepresentation`).

* `Submodule.IsPredual.exists_injective_normal_representation`: `A` has a faithful normal unital
  representation, namely the direct sum of the GNS representations of all positive functionals
  in `P`.
* `Submodule.IsPredual.centralizer_centralizer_range`: the image of a faithful normal unital
  representation is a von Neumann algebra.
* `Submodule.IsPredual.eq_topologicalClosure_span`: a faithful normal representation determines the
  predual, as the closed span of its matrix coefficients.
* `WStarAlgebra.exists_vonNeumannAlgebra_starAlgEquiv` is **Sakai's theorem**: a W⋆-algebra is
  isomorphic to a von Neumann algebra on a Hilbert space.

The direct sum is faithful since the positive functionals in `P` separate the points of `A`. It is
normal since the GNS representation of a positive functional in `P` is normal, which uses that the
multiplication of `A` is separately weak-⋆ continuous. The image of a faithful normal representation
`π` is a von Neumann algebra since its unit ball is the image of the unit ball of `A`, which is
weak-⋆ compact, and `π` is continuous from the weak-⋆ topology on this ball to the weak operator
topology.

## References

* S. Sakai, *A characterization of W*-algebras*, Pacific J. Math. 6 (1956), 763–773.
* J. Peterson, *Notes on von Neumann Algebras* (2013), Theorem 4.4.6.
-/

public section

open Filter Metric Set Topology
open scoped ComplexOrder InnerProductSpace

universe u

namespace Submodule.IsPredual

section Range

variable {A H : Type*} [CStarAlgebra A] {P : Submodule ℂ (StrongDual ℂ A)}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)}

/-- **The image of a faithful normal representation is a von Neumann algebra**: it is equal to its
double commutant. -/
theorem centralizer_centralizer_range (hP : P.IsPredual) (hπ : Function.Injective π)
    (hπP : P.IsNormalRepresentation π) :
    (π.range : Set (H →L[ℂ] H)).centralizer.centralizer = π.range := by
  rw [π.range.double_commutant_iff_isCompact_image_ofCLM_inter_closedBall zero_lt_one]
  have hn (a : A) : ‖π a‖ = ‖a‖ := NonUnitalStarAlgHom.norm_map π hπ a
  have h : (π.range : Set (H →L[ℂ] H)) ∩ closedBall 0 1 = π '' closedBall 0 1 := by
    ext x
    constructor
    · rintro ⟨⟨a, rfl⟩, ha⟩
      rw [mem_closedBall_zero_iff] at ha
      exact ⟨a, mem_closedBall_zero_iff.2 ((hn a).symm.trans_le ha), rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, rfl⟩, by simpa [hn] using ha⟩
  rw [h, image_image]
  refine isCompact_iff_ultrafilter_le_nhds.2 fun U hU ↦ ?_
  -- Lift the ultrafilter to the unit ball of `A`, where it converges weak-⋆.
  rw [le_principal_iff] at hU
  let V := Ultrafilter.ofComapInfPrincipal hU
  obtain ⟨w, hw, hwV⟩ := hP.exists_mapClusterPt (l := V) (v := id) (r := 1)
    (Filter.mem_of_superset (Ultrafilter.ofComapInfPrincipal_mem hU) fun a ha ↦ by simpa using ha)
  rw [mapClusterPt_def, ← Ultrafilter.coe_map, Ultrafilter.clusterPt_iff] at hwV
  refine ⟨_, mem_image_of_mem _ (mem_closedBall_zero_iff.2 hw), ?_⟩
  rw [← Ultrafilter.ofComapInfPrincipal_eq_of_map hU, Ultrafilter.coe_map]
  refine ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.2 fun η ξ ↦ ?_
  obtain ⟨φ, hφ, h⟩ := isNormalRepresentation_iff.1 hπP ξ η
  simpa [h] using tendsto_pi_nhds.1 hwV ⟨φ, hφ⟩

/-- **A faithful normal representation determines the predual**, as the closed linear span of its
matrix coefficients. -/
theorem eq_topologicalClosure_span (hP : P.IsPredual) (hπ : Function.Injective π)
    (hπP : P.IsNormalRepresentation π) :
    P = (span ℂ {φ : StrongDual ℂ A | ∃ ξ η, ∀ a, φ a = ⟪ξ, π a η⟫_ℂ}).topologicalClosure := by
  refine le_antisymm (fun φ hφ ↦ ?_) (topologicalClosure_minimal _ (span_le.2 ?_) hP.isClosed)
  · refine (mem_iff_forall_tendsto_zero (isClosed_topologicalClosure _)).2 fun l hl h ↦ ?_
    rw [← map_zero φ]
    -- A weak-⋆ cluster point is killed by all matrix coefficients, so it is zero.
    refine hP.tendsto_nhds_of_unique_mapClusterPt hl (fun w hw ↦ ?_) hφ
    have : l.NeBot := (hw.neBot.mono inf_le_right).of_map
    refine (map_eq_zero_iff π hπ).1 (ContinuousLinearMap.ext fun η ↦ ext_inner_left ℂ fun ξ ↦ ?_)
    obtain ⟨ψ, hψ, hψπ⟩ := isNormalRepresentation_iff.1 hπP ξ η
    have h1 := h ψ (le_topologicalClosure _ (subset_span ⟨ξ, η, hψπ⟩))
    have h2 := hw.continuousAt_comp (continuous_apply (⟨ψ, hψ⟩ : P)).continuousAt
    rw [← hψπ, zero_apply, inner_zero_right]
    simpa using h1.mapClusterPt_iff_eq.1 h2
  · rintro φ ⟨ξ, η, h⟩
    obtain ⟨ψ, hψ, hψπ⟩ := isNormalRepresentation_iff.1 hπP ξ η
    rwa [show φ = ψ from ContinuousLinearMap.ext fun a ↦ (h a).trans (hψπ a).symm]

end Range

/-- A C⋆-algebra with a predual has a **faithful normal unital representation**, on a Hilbert space
in the universe of the algebra. -/
theorem exists_injective_normal_representation {A : Type u} [CStarAlgebra A]
    {P : Submodule ℂ (StrongDual ℂ A)} (hP : P.IsPredual) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)), Function.Injective π ∧
        P.IsNormalRepresentation π := by
  classical
  let := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  -- The direct sum of the GNS representations of the positive functionals in `P`.
  let ι := {ω : A →P[ℂ] ℂ // (ω : StrongDual ℂ A) ∈ P}
  let σ (i : ι) := i.val.toPositiveLinearMap.gnsNonUnitalStarAlgHom
  have hσ : (NonUnitalStarAlgHom.hilbertSum σ).IsNondegenerate :=
    (NonUnitalStarAlgHom.isNondegenerate_hilbertSum_iff σ).2 fun i ↦
      i.val.toPositiveLinearMap.isNondegenerate_gnsNonUnitalStarAlgHom
  refine ⟨_, inferInstance, inferInstance, inferInstance, hσ.toStarAlgHom, ?_, ?_⟩
  · rw [hσ.coe_toStarAlgHom, NonUnitalStarAlgHom.injective_hilbertSum_iff]
    refine fun a ha ↦ hP.eq_of_forall_positive_apply_eq fun ω hω ↦ ?_
    rw [map_zero, ← ω.coe_toPositiveLinearMap, ← ω.toPositiveLinearMap.inner_gnsVector_coe,
      ← ω.toPositiveLinearMap.gnsNonUnitalStarAlgHom_apply_gnsVector]
    simp [show ω.toPositiveLinearMap.gnsNonUnitalStarAlgHom a = 0 from ha ⟨ω, hω⟩]
  · rw [hσ.coe_toStarAlgHom]
    -- It suffices to consider vectors in one of the summands.
    refine NonUnitalStarAlgHom.isNormalRepresentation_of_dense_span _ hP.isClosed
      (D := {x | ∃ i ξ, x = lp.single 2 i ξ}) (fun x ↦ ?_) ?_
    · refine mem_closure_of_tendsto (lp.hasSum_single (by simp) x) (.of_forall fun s ↦ ?_)
      exact sum_mem fun i _ ↦ subset_span ⟨i, x i, rfl⟩
    · rintro _ ⟨i, ξ, rfl⟩ _ ⟨j, η, rfl⟩
      by_cases hij : i = j
      · subst hij
        obtain ⟨φ, hφ, h⟩ :=
          isNormalRepresentation_iff.1 (hP.isNormalRepresentation_gns i.property) ξ η
        exact ⟨φ, hφ, fun a ↦ by simp [h, σ, lp.inner_single_left]⟩
      · exact ⟨0, P.zero_mem, fun a ↦ by
          simp [lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne hij]⟩

end Submodule.IsPredual

/-- **Sakai's theorem.** Every W⋆-algebra is isomorphic, as a star algebra, to a von Neumann algebra
on a Hilbert space. -/
theorem WStarAlgebra.exists_vonNeumannAlgebra_starAlgEquiv (A : Type u) [CStarAlgebra A]
    [WStarAlgebra A] :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (M : VonNeumannAlgebra H), Nonempty (A ≃⋆ₐ[ℂ] M.toStarSubalgebra) := by
  obtain ⟨P, hP⟩ := WStarAlgebra.exists_isPredual A
  obtain ⟨H, _, _, _, π, hπ, hπP⟩ := hP.exists_injective_normal_representation
  exact ⟨H, _, _, _, ⟨π.range, hP.centralizer_centralizer_range hπ hπP⟩,
    ⟨StarAlgEquiv.ofInjective π hπ⟩⟩
