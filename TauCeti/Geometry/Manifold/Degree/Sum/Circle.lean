/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Degree.Sum.Basic
public import TauCeti.Geometry.Manifold.Orientation.Sphere.Basic

/-!
# Signed fibre counts on a disjoint union of circles

On two copies of the unit circle in `ℂ`, the sum orientation lets the identity on one copy and
complex conjugation on the other be compared at every value. The resulting diffeomorphism has
signed fibre count `+1` on the identity copy and `-1` on the conjugation copy. Thus the signed
count depends on the point of this disconnected manifold, and the diffeomorphism does not preserve
its orientation globally.

## Main definitions

* `TauCeti.circleSumOrientation`: the sum of the outward-normal orientations.
* `TauCeti.idSumConjSphere`: the identity on the left circle and conjugation on the right circle.

## Main results

* `TauCeti.degreeAtRegularValue_idSumConjSphere_inl` and
  `TauCeti.degreeAtRegularValue_idSumConjSphere_inr`: the signed counts are `+1` and `-1`.
* `TauCeti.degreeAtRegularValue_idSumConjSphere_ne`: the counts at the two copies differ.
* `TauCeti.idSumConjSphere_notMem_orientationPreservingSubgroup`: global orientation preservation
  fails.
-/

public section

noncomputable section

open Function Metric Set
open scoped Manifold ContDiff

namespace TauCeti

attribute [local instance] finrank_real_complex_fact'

/-- The sum of the outward-normal orientations of two copies of the unit circle. -/
def circleSumOrientation :
    Manifold.Orientation (𝓡 1) ((sphere (0 : ℂ) 1) ⊕ (sphere (0 : ℂ) 1)) (Fin 1) :=
  Complex.orientation.sphereOrientation.sum Complex.orientation.sphereOrientation

/-- The circle-sum orientation is the sum of the two outward-normal orientations. -/
theorem circleSumOrientation_def :
    circleSumOrientation =
      Complex.orientation.sphereOrientation.sum Complex.orientation.sphereOrientation := (rfl)

/-- The diffeomorphism of two copies of the unit circle which is the identity on the left copy and
complex conjugation on the right copy. -/
def idSumConjSphere : Diff (𝓡 1) ((sphere (0 : ℂ) 1) ⊕ (sphere (0 : ℂ) 1)) ∞ :=
  Diffeomorph.sumCongr (Diffeomorph.refl (𝓡 1) (sphere (0 : ℂ) 1) ∞)
    (Complex.conjLIE.unitSphereDiffeomorph ∞)

/-- The underlying map of `idSumConjSphere` is `Sum.map id conjSphere`. -/
theorem coe_idSumConjSphere :
    (idSumConjSphere : (sphere (0 : ℂ) 1) ⊕ (sphere (0 : ℂ) 1) →
      (sphere (0 : ℂ) 1) ⊕ (sphere (0 : ℂ) 1)) = Sum.map id conjSphere := by
  have hconj :
      (Complex.conjLIE.unitSphereDiffeomorph (n := 1) (k := 1) ∞ :
        (sphere (0 : ℂ) 1) → (sphere (0 : ℂ) 1)) = conjSphere := by
    funext z
    apply Subtype.ext
    simpa only [coe_conjSphere, Complex.conjLIE_apply] using
      (LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply
        (n := 1) (k := 1) (m := ∞) Complex.conjLIE z)
  rw [idSumConjSphere, Diffeomorph.sumCongr_coe, Diffeomorph.coe_refl, hconj]

/-- On the left summand, `idSumConjSphere` is the identity. -/
@[simp]
theorem idSumConjSphere_inl :
    (idSumConjSphere : (sphere (0 : ℂ) 1) ⊕ (sphere (0 : ℂ) 1) →
      (sphere (0 : ℂ) 1) ⊕ (sphere (0 : ℂ) 1)) ∘ Sum.inl = Sum.inl ∘ id := by
  rw [coe_idSumConjSphere]
  exact funext fun x ↦ Sum.map_inl id conjSphere x

/-- On the right summand, `idSumConjSphere` is complex conjugation. -/
@[simp]
theorem idSumConjSphere_inr :
    (idSumConjSphere : (sphere (0 : ℂ) 1) ⊕ (sphere (0 : ℂ) 1) →
      (sphere (0 : ℂ) 1) ⊕ (sphere (0 : ℂ) 1)) ∘ Sum.inr = Sum.inr ∘ conjSphere := by
  rw [coe_idSumConjSphere]
  exact funext fun x ↦ Sum.map_inr id conjSphere x

private theorem finite_preimage_idSumConjSphere (y : (sphere (0 : ℂ) 1) ⊕ (sphere (0 : ℂ) 1)) :
    ((idSumConjSphere : (sphere (0 : ℂ) 1) ⊕ (sphere (0 : ℂ) 1) →
      (sphere (0 : ℂ) 1) ⊕ (sphere (0 : ℂ) 1)) ⁻¹' {y}).Finite :=
  Set.Finite.preimage (EquivLike.injective idSumConjSphere).injOn (Set.finite_singleton y)

/-- At a point of the left circle, the signed fibre count of the identity-conjugation
diffeomorphism is `+1`. -/
@[simp]
theorem degreeAtRegularValue_idSumConjSphere_inl (y : (sphere (0 : ℂ) 1)) :
    degreeAtRegularValue circleSumOrientation circleSumOrientation idSumConjSphere
      (Sum.inl y) = 1 := by
  calc
    degreeAtRegularValue circleSumOrientation circleSumOrientation idSumConjSphere
        (Sum.inl y) =
        degreeAtRegularValue Complex.orientation.sphereOrientation
          Complex.orientation.sphereOrientation id y := by
      rw [circleSumOrientation_def, coe_idSumConjSphere]
      apply degreeAtRegularValue_sumMap_inl
      · simpa only [coe_idSumConjSphere] using finite_preimage_idSumConjSphere (Sum.inl y)
      · exact fun _ _ ↦ mdifferentiableAt_id
    _ = 1 := degreeAtRegularValue_id _ _

/-- At a point of the right circle, the signed fibre count of the identity-conjugation
diffeomorphism is `-1`. -/
@[simp]
theorem degreeAtRegularValue_idSumConjSphere_inr (y : (sphere (0 : ℂ) 1)) :
    degreeAtRegularValue circleSumOrientation circleSumOrientation idSumConjSphere
      (Sum.inr y) = -1 := by
  calc
    degreeAtRegularValue circleSumOrientation circleSumOrientation idSumConjSphere
        (Sum.inr y) =
        degreeAtRegularValue Complex.orientation.sphereOrientation
          Complex.orientation.sphereOrientation conjSphere y := by
      rw [circleSumOrientation_def, coe_idSumConjSphere]
      apply degreeAtRegularValue_sumMap_inr
      · simpa only [coe_idSumConjSphere] using finite_preimage_idSumConjSphere (Sum.inr y)
      · exact fun _ _ ↦ (contMDiff_conjSphere (m := 1)).mdifferentiableAt one_ne_zero
    _ = -1 := degreeAtRegularValue_conjSphere _ _

/-- The signed fibre count of the identity-conjugation diffeomorphism depends on the point of the
disconnected circle sum. -/
theorem degreeAtRegularValue_idSumConjSphere_ne (y z : (sphere (0 : ℂ) 1)) :
    degreeAtRegularValue circleSumOrientation circleSumOrientation idSumConjSphere
        (Sum.inl y) ≠
      degreeAtRegularValue circleSumOrientation circleSumOrientation idSumConjSphere
        (Sum.inr z) := by
  rw [degreeAtRegularValue_idSumConjSphere_inl, degreeAtRegularValue_idSumConjSphere_inr]
  decide

/-- The identity-conjugation diffeomorphism does not preserve the glued orientation globally. -/
theorem idSumConjSphere_notMem_orientationPreservingSubgroup :
    idSumConjSphere ∉ Diffeomorph.orientationPreservingSubgroup
      (n := ∞) (by simp) circleSumOrientation := by
  intro hmem
  obtain ⟨z⟩ := (inferInstance : Nonempty (sphere (0 : ℂ) 1))
  have hpres := Diffeomorph.mem_orientationPreservingSubgroup_iff.1 hmem
  rw [circleSumOrientation_def] at hpres
  have hpcomp := (hpres (Sum.inr z)).comp
    (Complex.orientation.sphereOrientation.isOrientationPreservingAt_sum_inr
      Complex.orientation.sphereOrientation z)
  have hrcomp : Manifold.Orientation.IsOrientationReversingAt
      Complex.orientation.sphereOrientation
      (Complex.orientation.sphereOrientation.sum Complex.orientation.sphereOrientation)
      ((idSumConjSphere : (sphere (0 : ℂ) 1) ⊕ (sphere (0 : ℂ) 1) →
        (sphere (0 : ℂ) 1) ⊕ (sphere (0 : ℂ) 1)) ∘ Sum.inr) z := by
    rw [idSumConjSphere_inr]
    exact (Complex.orientation.sphereOrientation.isOrientationPreservingAt_sum_inr
      Complex.orientation.sphereOrientation (conjSphere z)).comp_reversing
      (isOrientationReversingAt_conjSphere z)
  exact Manifold.Orientation.not_isOrientationPreservingAt_and_isOrientationReversingAt
    Complex.orientation.sphereOrientation
    (Complex.orientation.sphereOrientation.sum Complex.orientation.sphereOrientation)
    _ z ⟨hpcomp, hrcomp⟩

end TauCeti
