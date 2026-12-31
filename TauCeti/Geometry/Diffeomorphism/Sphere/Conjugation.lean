/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Circle.Basic
public import TauCeti.Geometry.Diffeomorphism.Sphere
public import TauCeti.Geometry.Manifold.Instances.Sphere.Basic

/-!
# Complex conjugation of the unit circle

Complex conjugation restricts to a diffeomorphism of the unit circle in `ℂ`. It fixes `1` and `-1`,
acts as inversion under the identification with the circle group, and negates the tangent line at
its fixed point `1`.

## Main definitions

* `TauCeti.conjCircleDiffeomorph`: complex conjugation as a smooth diffeomorphism of the circle.

## Main results

* `TauCeti.coe_conjCircleDiffeomorph`: the underlying map is `TauCeti.conjSphere`.
* `TauCeti.conjCircleDiffeomorph_one`, `TauCeti.conjCircleDiffeomorph_neg_one`, and
  `TauCeti.conjCircleDiffeomorph_homeomorphSphere`: fixed points and inversion on the circle group.
* `TauCeti.mfderiv_conjCircleDiffeomorph_one`: the differential at `1` is negation.
-/

public section

noncomputable section

open Metric Module
open scoped Manifold ContDiff

namespace TauCeti

attribute [local instance] finrank_real_complex_fact'

/-- **Complex conjugation of the unit circle** `S¹ ⊆ ℂ`, as a smooth diffeomorphism: the
restriction of the linear isometry `Complex.conjLIE`. -/
abbrev conjCircleDiffeomorph : sphere (0 : ℂ) 1 ≃ₘ⟮𝓡 1, 𝓡 1⟯ sphere (0 : ℂ) 1 :=
  Complex.conjLIE.unitSphereDiffeomorph ∞

/-- As a function, complex conjugation of the unit circle is `TauCeti.conjSphere`. -/
theorem coe_conjCircleDiffeomorph : ⇑conjCircleDiffeomorph = conjSphere :=
  funext fun z ↦ Subtype.ext (by simp)

/-- Complex conjugation fixes the point `1` of the unit circle. -/
@[simp]
theorem conjCircleDiffeomorph_one : conjCircleDiffeomorph 1 = 1 :=
  Subtype.ext (by simp [Metric.unitSphere.coe_one])

/-- Complex conjugation fixes the point `-1` of the unit circle. -/
@[simp]
theorem conjCircleDiffeomorph_neg_one : conjCircleDiffeomorph (-1) = -1 :=
  Subtype.ext (by simp [Metric.unitSphere.coe_one])

/-- Complex conjugation inverts a point of the circle group, read on the unit sphere of `ℂ`; in
particular it sends `e^{iθ}` to `e^{-iθ}` (`Circle.exp_neg`). -/
@[simp]
theorem conjCircleDiffeomorph_homeomorphSphere (z : Circle) :
    conjCircleDiffeomorph (Circle.homeomorphSphere z) = Circle.homeomorphSphere z⁻¹ :=
  Subtype.ext (by
    rw [coe_conjCircleDiffeomorph, coe_conjSphere, Circle.coe_homeomorphSphere_apply,
      Circle.coe_homeomorphSphere_apply, Circle.coe_inv_eq_conj])

/-- **Complex conjugation reverses the tangent line of the circle at its fixed point `1`**: its
differential there is `-1`. Read in `ℂ`, the tangent line at `1` is the imaginary axis, which
conjugation negates. -/
@[simp]
theorem mfderiv_conjCircleDiffeomorph_one (w : TangentSpace (𝓡 1) (1 : sphere (0 : ℂ) 1)) :
    mfderiv (𝓡 1) (𝓡 1) conjCircleDiffeomorph 1 w = -w := by
  have hcoe : ⇑conjCircleDiffeomorph = LinearIsometryEquiv.unitSphereEquiv Complex.conjLIE :=
    LinearIsometryEquiv.coe_unitSphereDiffeomorph _
  rw [hcoe]
  have h := LinearIsometryEquiv.mvfderiv_coe_sphere_unitSphereEquiv (n := 1) (k := 1)
    Complex.conjLIE 1 w
  have hfix : LinearIsometryEquiv.unitSphereEquiv Complex.conjLIE (1 : sphere (0 : ℂ) 1) = 1 :=
    hcoe ▸ conjCircleDiffeomorph_one
  rw [hfix] at h
  -- Read in `ℂ`, the tangent vector `w` at `1` is orthogonal to `1`, so it is imaginary and
  -- conjugation negates it.
  have hw : mvfderiv (𝓡 1) ((↑) : sphere (0 : ℂ) 1 → ℂ) 1 w ∈
      (ℝ ∙ ((1 : sphere (0 : ℂ) 1) : ℂ))ᗮ :=
    range_mvfderiv_subtypeVal (n := 1) (1 : sphere (0 : ℂ) 1) ▸ LinearMap.mem_range_self _ w
  generalize hz : mvfderiv (𝓡 1) ((↑) : sphere (0 : ℂ) 1 → ℂ) 1 w = z at h hw
  have hre : z.re = 0 := by
    have := Submodule.mem_orthogonal_singleton_iff_inner_right.1 hw
    rwa [Complex.inner, Metric.unitSphere.coe_one, map_one, mul_one] at this
  apply injective_mvfderiv_subtypeVal_sphere (n := 1) (1 : sphere (0 : ℂ) 1)
  rw [map_neg, hz]
  refine h.trans (Complex.ext ?_ ?_) <;> simp [hre]

end TauCeti
