/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Degree.Sum.Basic
public import TauCeti.Geometry.Diffeomorphism.Sphere.Conjugation
public import TauCeti.Geometry.Manifold.Orientation.Sphere.Basic

/-!
# Signed fibre counts on a disjoint union of circles

On two copies of the unit circle in `ℂ`, the identity on one copy and complex conjugation on the
other have signed fibre count `+1` on the identity copy and `-1` on the conjugation copy, for every
circle orientation. Thus the signed count depends on the point of this disconnected manifold, and
the corresponding diffeomorphism does not preserve the sum orientation globally.

## Main results

* `TauCeti.degreeAtRegularValue_sumMap_id_conjSphere_inl`: the count on the identity copy is `+1`.
* `TauCeti.degreeAtRegularValue_sumMap_id_conjSphere_inr`: the count on the conjugation copy is
  `-1`.
* `TauCeti.sumCongr_refl_conjCircleDiffeomorph_notMem_orientationPreservingSubgroup`: the
  corresponding diffeomorphism is outside the orientation-preserving subgroup.
-/

public section

noncomputable section

open Function Metric Set
open scoped Manifold ContDiff

namespace TauCeti

attribute [local instance] finrank_real_complex_fact'

/-- For any circle orientation, the identity-conjugation map has signed fibre count `+1` at a
point of the left summand. -/
@[simp]
theorem degreeAtRegularValue_sumMap_id_conjSphere_inl
    (o : Manifold.Orientation (𝓡 1) (sphere (0 : ℂ) 1) (Fin 1))
    (y : sphere (0 : ℂ) 1) :
    degreeAtRegularValue (o.sum o) (o.sum o) (Sum.map id conjSphere) (Sum.inl y) = 1 := by
  rw [degreeAtRegularValue_sumMap_inl o o o o (fun _ _ ↦ mdifferentiableAt_id),
    degreeAtRegularValue_id]

/-- For any circle orientation, the identity-conjugation map has signed fibre count `-1` at a
point of the right summand. -/
@[simp]
theorem degreeAtRegularValue_sumMap_id_conjSphere_inr
    (o : Manifold.Orientation (𝓡 1) (sphere (0 : ℂ) 1) (Fin 1))
    (y : sphere (0 : ℂ) 1) :
    degreeAtRegularValue (o.sum o) (o.sum o) (Sum.map id conjSphere) (Sum.inr y) = -1 := by
  rw [degreeAtRegularValue_sumMap_inr o o o o
    (fun _ _ ↦ (contMDiff_conjSphere (m := 1)).mdifferentiableAt one_ne_zero),
    degreeAtRegularValue_conjSphere]

/-- The identity-conjugation diffeomorphism does not preserve any sum orientation of two circles. -/
theorem sumCongr_refl_conjCircleDiffeomorph_notMem_orientationPreservingSubgroup
    (o : Manifold.Orientation (𝓡 1) (sphere (0 : ℂ) 1) (Fin 1)) :
    Diffeomorph.sumCongr (Diffeomorph.refl (𝓡 1) (sphere (0 : ℂ) 1) ∞)
      conjCircleDiffeomorph ∉ Diffeomorph.orientationPreservingSubgroup
        (n := ∞) (by simp) (o.sum o) := by
  intro hmem
  obtain ⟨y⟩ := (inferInstance : Nonempty (sphere (0 : ℂ) 1))
  let e := Diffeomorph.sumCongr (Diffeomorph.refl (𝓡 1) (sphere (0 : ℂ) 1) ∞)
    conjCircleDiffeomorph
  have hpres := Diffeomorph.mem_orientationPreservingSubgroup_iff.1 hmem
  have hfibre : ((e : (sphere (0 : ℂ) 1) ⊕ (sphere (0 : ℂ) 1) →
      (sphere (0 : ℂ) 1) ⊕ (sphere (0 : ℂ) 1)) ⁻¹' {Sum.inr y}).ncard = 1 := by
    rw [Set.ncard_preimage_of_injective_subset_range (f := (e : (sphere (0 : ℂ) 1) ⊕
      (sphere (0 : ℂ) 1) → (sphere (0 : ℂ) 1) ⊕ (sphere (0 : ℂ) 1)))
      e.injective (by simp), Set.ncard_singleton]
  have hdeg : degreeAtRegularValue (o.sum o) (o.sum o) e (Sum.inr y) = 1 := by
    rw [degreeAtRegularValue_eq_ncard (fun x _ ↦ hpres x), hfibre, Nat.cast_one]
  have he : (e : (sphere (0 : ℂ) 1) ⊕ (sphere (0 : ℂ) 1) →
      (sphere (0 : ℂ) 1) ⊕ (sphere (0 : ℂ) 1)) = Sum.map id conjSphere := by
    simp only [e, Diffeomorph.sumCongr_coe, Diffeomorph.coe_refl, coe_conjCircleDiffeomorph]
  rw [he, degreeAtRegularValue_sumMap_id_conjSphere_inr] at hdeg
  norm_num at hdeg

end TauCeti
