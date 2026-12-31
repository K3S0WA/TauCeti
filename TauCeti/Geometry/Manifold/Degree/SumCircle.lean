/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Sphere.Basic
public import TauCeti.Geometry.Manifold.Orientation.Glue
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Sum

/-!
# Signed fibre counts on a disjoint union of circles

On two copies of the unit circle in `ℂ`, glued orientation lets the identity on one copy and complex
conjugation on the other be compared at every value. The resulting diffeomorphism has signed fibre
count `+1` on the identity copy and `-1` on the conjugation copy. Thus the signed count depends on
the point of this disconnected manifold, and the diffeomorphism does not preserve its orientation
globally.

## Main definitions

* `TauCeti.circleSumOrientation`: the orientation glued from the outward-normal orientations.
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

/-- The outward-normal orientations of two copies of the unit circle, glued along their inclusions
in the disjoint union. -/
def circleSumOrientation :
    Manifold.Orientation (𝓡 1) ((sphere (0 : ℂ) 1) ⊕ (sphere (0 : ℂ) 1)) (Fin 1) :=
  Manifold.Orientation.glue
    (isLocalDiffeomorph_sumInl (I := 𝓡 1) (n := ∞))
    (isLocalDiffeomorph_sumInr (I := 𝓡 1) (n := ∞))
    Sum.inl_injective Sum.inr_injective Set.range_inl_union_range_inr
    (o₁ := Complex.orientation.sphereOrientation)
    (o₂ := Complex.orientation.sphereOrientation)
    (fun _ _ h ↦ by cases h)

/-- The diffeomorphism of two copies of the unit circle which is the identity on the left copy and
complex conjugation on the right copy. -/
def idSumConjSphere : Diff (𝓡 1) ((sphere (0 : ℂ) 1) ⊕ (sphere (0 : ℂ) 1)) ∞ :=
  Diffeomorph.sumCongr (Diffeomorph.refl (𝓡 1) (sphere (0 : ℂ) 1) ∞)
    (Complex.conjLIE.unitSphereDiffeomorph ∞)

/-- On the left summand, `idSumConjSphere` is the identity. -/
@[simp]
theorem idSumConjSphere_inl :
    (idSumConjSphere : (sphere (0 : ℂ) 1) ⊕ (sphere (0 : ℂ) 1) →
      (sphere (0 : ℂ) 1) ⊕ (sphere (0 : ℂ) 1)) ∘ Sum.inl = Sum.inl ∘ id := by
  rw [idSumConjSphere, Diffeomorph.sumCongr_inl, Diffeomorph.coe_refl]

/-- On the right summand, `idSumConjSphere` is complex conjugation. -/
@[simp]
theorem idSumConjSphere_inr :
    (idSumConjSphere : (sphere (0 : ℂ) 1) ⊕ (sphere (0 : ℂ) 1) →
      (sphere (0 : ℂ) 1) ⊕ (sphere (0 : ℂ) 1)) ∘ Sum.inr = Sum.inr ∘ conjSphere := by
  have hconj :
      (Complex.conjLIE.unitSphereDiffeomorph (n := 1) (k := 1) ∞ :
        (sphere (0 : ℂ) 1) → (sphere (0 : ℂ) 1)) = conjSphere := by
    funext z
    apply Subtype.ext
    simpa only [coe_conjSphere, Complex.conjLIE_apply] using
      (LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply
        (n := 1) (k := 1) (m := ∞) Complex.conjLIE z)
  rw [idSumConjSphere, Diffeomorph.sumCongr_inr, hconj]

/-- The left inclusion preserves the standard circle orientation to the glued orientation. -/
theorem isOrientationPreservingAt_circleSumOrientation_inl (z : (sphere (0 : ℂ) 1)) :
    Manifold.Orientation.IsOrientationPreservingAt Complex.orientation.sphereOrientation
      circleSumOrientation Sum.inl z :=
  Manifold.Orientation.isOrientationPreservingAt_glue_left
    (isLocalDiffeomorph_sumInl (I := 𝓡 1) (n := ∞))
    (isLocalDiffeomorph_sumInr (I := 𝓡 1) (n := ∞))
    Sum.inl_injective Sum.inr_injective Set.range_inl_union_range_inr
    (fun _ _ h ↦ by cases h) z

/-- The right inclusion preserves the standard circle orientation to the glued orientation. -/
theorem isOrientationPreservingAt_circleSumOrientation_inr (z : (sphere (0 : ℂ) 1)) :
    Manifold.Orientation.IsOrientationPreservingAt Complex.orientation.sphereOrientation
      circleSumOrientation Sum.inr z :=
  Manifold.Orientation.isOrientationPreservingAt_glue_right
    (isLocalDiffeomorph_sumInl (I := 𝓡 1) (n := ∞))
    (isLocalDiffeomorph_sumInr (I := 𝓡 1) (n := ∞))
    Sum.inl_injective Sum.inr_injective Set.range_inl_union_range_inr
    (fun _ _ h ↦ by cases h) z

private theorem finite_preimage_idSumConjSphere (y : (sphere (0 : ℂ) 1) ⊕ (sphere (0 : ℂ) 1)) :
    ((idSumConjSphere : (sphere (0 : ℂ) 1) ⊕ (sphere (0 : ℂ) 1) →
      (sphere (0 : ℂ) 1) ⊕ (sphere (0 : ℂ) 1)) ⁻¹' {y}).Finite :=
  Set.Finite.preimage (EquivLike.injective idSumConjSphere).injOn (Set.finite_singleton y)

private theorem degreeAtRegularValue_sumInl
    {g : (sphere (0 : ℂ) 1) → (sphere (0 : ℂ) 1)} (y : (sphere (0 : ℂ) 1))
    (hg : ∀ x ∈ g ⁻¹' {y}, MDifferentiableAt (𝓡 1) (𝓡 1) g x) :
    degreeAtRegularValue Complex.orientation.sphereOrientation circleSumOrientation
      (Sum.inl ∘ g) (Sum.inl y) =
        degreeAtRegularValue Complex.orientation.sphereOrientation
          Complex.orientation.sphereOrientation g y := by
  apply degreeAtRegularValue_comp_left
  · intro x hx
    simpa using hx
  · exact isOrientationPreservingAt_circleSumOrientation_inl y
  · exact hg

private theorem degreeAtRegularValue_sumInr
    {g : (sphere (0 : ℂ) 1) → (sphere (0 : ℂ) 1)} (y : (sphere (0 : ℂ) 1))
    (hg : ∀ x ∈ g ⁻¹' {y}, MDifferentiableAt (𝓡 1) (𝓡 1) g x) :
    degreeAtRegularValue Complex.orientation.sphereOrientation circleSumOrientation
      (Sum.inr ∘ g) (Sum.inr y) =
        degreeAtRegularValue Complex.orientation.sphereOrientation
          Complex.orientation.sphereOrientation g y := by
  apply degreeAtRegularValue_comp_left
  · intro x hx
    simpa using hx
  · exact isOrientationPreservingAt_circleSumOrientation_inr y
  · exact hg

/-- At a point of the left circle, the signed fibre count of the identity-conjugation
diffeomorphism is `+1`. -/
@[simp]
theorem degreeAtRegularValue_idSumConjSphere_inl (y : (sphere (0 : ℂ) 1)) :
    degreeAtRegularValue circleSumOrientation circleSumOrientation idSumConjSphere
      (Sum.inl y) = 1 := by
  rw [degreeAtRegularValue_eq_add_of_isCompl_range circleSumOrientation
    Complex.orientation.sphereOrientation Complex.orientation.sphereOrientation
    circleSumOrientation (m := 1) isLocalDiffeomorph_sumInl isLocalDiffeomorph_sumInr
    one_ne_zero Sum.inl_injective Sum.inr_injective Set.isCompl_range_inl_range_inr
    isOrientationPreservingAt_circleSumOrientation_inl
    isOrientationPreservingAt_circleSumOrientation_inr (finite_preimage_idSumConjSphere _),
    idSumConjSphere_inl, idSumConjSphere_inr,
    degreeAtRegularValue_sumInl y (fun _ _ ↦ mdifferentiableAt_id),
    degreeAtRegularValue_of_notMem_range
      (o := Complex.orientation.sphereOrientation) (o' := circleSumOrientation)
      (f := Sum.inr ∘ conjSphere) (y := Sum.inl y) (by simp),
    degreeAtRegularValue_id, add_zero]

/-- At a point of the right circle, the signed fibre count of the identity-conjugation
diffeomorphism is `-1`. -/
@[simp]
theorem degreeAtRegularValue_idSumConjSphere_inr (y : (sphere (0 : ℂ) 1)) :
    degreeAtRegularValue circleSumOrientation circleSumOrientation idSumConjSphere
      (Sum.inr y) = -1 := by
  rw [degreeAtRegularValue_eq_add_of_isCompl_range circleSumOrientation
    Complex.orientation.sphereOrientation Complex.orientation.sphereOrientation
    circleSumOrientation (m := 1) isLocalDiffeomorph_sumInl isLocalDiffeomorph_sumInr
    one_ne_zero Sum.inl_injective Sum.inr_injective Set.isCompl_range_inl_range_inr
    isOrientationPreservingAt_circleSumOrientation_inl
    isOrientationPreservingAt_circleSumOrientation_inr (finite_preimage_idSumConjSphere _),
    idSumConjSphere_inl, idSumConjSphere_inr,
    degreeAtRegularValue_of_notMem_range
      (o := Complex.orientation.sphereOrientation) (o' := circleSumOrientation)
      (f := Sum.inl ∘ id) (y := Sum.inr y) (by simp),
    degreeAtRegularValue_sumInr y
      (fun _ _ ↦ (contMDiff_conjSphere (m := 1)).mdifferentiableAt one_ne_zero),
    degreeAtRegularValue_conjSphere, zero_add]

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
  have hpcomp := (hpres (Sum.inr z)).comp (isOrientationPreservingAt_circleSumOrientation_inr z)
  have hrcomp : Manifold.Orientation.IsOrientationReversingAt
      Complex.orientation.sphereOrientation circleSumOrientation
      ((idSumConjSphere : (sphere (0 : ℂ) 1) ⊕ (sphere (0 : ℂ) 1) →
        (sphere (0 : ℂ) 1) ⊕ (sphere (0 : ℂ) 1)) ∘ Sum.inr) z := by
    rw [idSumConjSphere_inr]
    exact (isOrientationPreservingAt_circleSumOrientation_inr (conjSphere z)).comp_reversing
      (isOrientationReversingAt_conjSphere z)
  exact Manifold.Orientation.not_isOrientationPreservingAt_and_isOrientationReversingAt
    Complex.orientation.sphereOrientation circleSumOrientation _ z ⟨hpcomp, hrcomp⟩

end TauCeti
