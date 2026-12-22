/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.TubularNeighborhood.Uniqueness

/-!
# The identity–reflection consumer of tubular uniqueness

This ordinary downstream consumer checks that the linear comparison is not suppressed:
identity and reflection have final identification equal to the identity, while the explicit
fibrewise-linear comparison is reflection.
-/

public section

open Set Function Topology Bundle

namespace TauCeti

/-- Negation as a unit in the continuous linear endomorphisms of the real line. -/
@[expose] noncomputable def realReflectionUnit : (ℝ →L[ℝ] ℝ)ˣ where
  val := -ContinuousLinearMap.id ℝ ℝ
  inv := -ContinuousLinearMap.id ℝ ℝ
  val_inv := by
    apply ContinuousLinearMap.ext
    intro v
    simp [mul_apply_eq_comp]
  inv_val := by
    apply ContinuousLinearMap.ext
    intro v
    simp [mul_apply_eq_comp]

/-- The identity framed tube on the trivial real line over a point. -/
@[expose] def lineIdentityTube : Unit × ℝ → ℝ := Prod.snd

/-- The reflection framed tube on the trivial real line over a point. -/
@[expose] def lineReflectionTube : Unit × ℝ → ℝ := fun p ↦ -p.2

/-- The core shared by the identity and reflection tubes is the origin. -/
@[expose] def lineCore : Unit → ℝ := fun _ ↦ 0

theorem isFramedTube_lineIdentity : IsFramedTube lineCore lineIdentityTube :=
  ⟨(Homeomorph.uniqueProd Unit ℝ).isOpenEmbedding, fun _ ↦ rfl⟩

theorem isFramedTube_lineReflection : IsFramedTube lineCore lineReflectionTube := by
  let e : (Unit × ℝ) ≃ₜ ℝ :=
    { toFun := fun p ↦ -p.2
      invFun := fun v ↦ ((), -v)
      left_inv := by rintro ⟨⟨⟩, v⟩; simp
      right_inv := by intro v; simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨?_, fun _ ↦ neg_zero⟩
  change IsOpenEmbedding (fun p : Unit × ℝ ↦ -p.2)
  exact e.isOpenEmbedding

/-- The comparison supplied by the uniqueness theorem for identity versus reflection. -/
@[expose] noncomputable def realReflectionComparison : (Unit × ℝ) ≃ₜ (Unit × ℝ) :=
  (prodUnitsHomeomorph (fun _ : Unit ↦ realReflectionUnit) continuous_const).symm

@[simp] theorem realReflectionComparison_apply (p : Unit × ℝ) :
    realReflectionComparison p = (p.1, -p.2) := by
  simp [realReflectionComparison, realReflectionUnit]

/-- Reflection is the fibre derivative of the transition from identity to reflection. -/
theorem hasTransitionFDeriv_reflection_identity :
    HasTransitionFDeriv lineReflectionTube lineIdentityTube
      fun _ ↦ (realReflectionUnit : ℝ →L[ℝ] ℝ) := by
  let e := prodUnitsHomeomorph (fun _ : Unit ↦ realReflectionUnit) continuous_const
  have heq : lineReflectionTube ∘ e = lineIdentityTube := by
    funext p
    simp [e, lineReflectionTube, lineIdentityTube, realReflectionUnit]
  rw [← heq]
  exact HasTransitionFDeriv.comp_prodUnitsHomeomorph lineReflectionTube continuous_const

/-- The corrected uniqueness theorem applies to identity and reflection.  Its final identification
is the identity, its comparison is reflection, and comparison followed by that identification is
exactly reflection. -/
theorem identity_reflection_tubular_uniqueness :
    ∃ D : FramedTubularIsotopyWithLinearComparison (f := lineCore)
      lineReflectionTube lineIdentityTube (fun _ : Unit ↦ realReflectionUnit) continuous_const,
      (∀ p, D.H (1, p) = p.2) ∧ D.comparison = realReflectionComparison ∧
      ∀ p, D.H (1, D.comparison p) = -p.2 := by
  obtain ⟨D⟩ := nonempty_framedTubularIsotopyWithLinearComparison
    isFramedTube_lineReflection isFramedTube_lineIdentity continuous_const
    hasTransitionFDeriv_reflection_identity
  refine ⟨D, ?_, by simpa [realReflectionComparison] using D.comparison_eq,
    fun p ↦ by simpa [lineReflectionTube] using D.final p⟩
  intro p
  simpa [D.comparison_eq, realReflectionComparison, realReflectionUnit, lineReflectionTube] using
    D.final (D.comparison p)


/-- The same example also consumes the interface whose inputs are literally tubular data. -/
theorem identity_reflection_isTubularNeighborhood_uniqueness :
    Nonempty (FramedTubularIsotopyWithLinearComparison (f := lineCore)
      ((lineReflectionTube ∘ trivialTubularDomainHomeomorph) ∘
        trivialTubularDomainHomeomorph.symm)
      ((lineIdentityTube ∘ trivialTubularDomainHomeomorph) ∘
        trivialTubularDomainHomeomorph.symm)
      (fun _ : Unit ↦ realReflectionUnit) continuous_const) := by
  apply nonempty_tubularNeighborhood_isotopy_with_linear_comparison
    (isTubularNeighborhood_of_isFramedTube isFramedTube_lineReflection)
    (isTubularNeighborhood_of_isFramedTube isFramedTube_lineIdentity) continuous_const
  simpa only [Function.comp_def, Homeomorph.apply_symm_apply] using
    hasTransitionFDeriv_reflection_identity

end TauCeti
