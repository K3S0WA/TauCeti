/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Degree.Basic
public import TauCeti.Geometry.Manifold.Orientation.Sum

/-!
# Signed fibre counts of maps between disjoint unions

For maps `f : M → M'` and `g : N → N'`, the signed fibre count of `Sum.map f g` at a point of the
left target summand is the signed fibre count of `f`; the right map contributes nothing. The
analogous statement holds at a point of the right target summand. Thus a signed count on either
target component can be computed from the corresponding component map alone.

## Main results

* `TauCeti.degreeAtRegularValue_sumMap_inl`: the signed fibre count over the left summand.
* `TauCeti.degreeAtRegularValue_sumMap_inr`: the signed fibre count over the right summand.
-/

public section

noncomputable section

open Function Set
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  {E' H' M' N' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold J 1 M'] [TopologicalSpace N'] [ChartedSpace H' N'] [IsManifold J 1 N']
  {ι : Type*} [Fintype ι]

open Manifold.Orientation

/-- At a point of the left target summand, the signed fibre count of `Sum.map f g` for the sum
orientations is the signed fibre count of `f`, provided `f` is differentiable on its fibre. -/
theorem degreeAtRegularValue_sumMap_inl (o : Manifold.Orientation I M ι)
    (oN : Manifold.Orientation I N ι) (o' : Manifold.Orientation J M' ι)
    (oN' : Manifold.Orientation J N' ι) {f : M → M'} {g : N → N'} {y : M'}
    (hf : ∀ x ∈ f ⁻¹' {y}, MDifferentiableAt I J f x) :
    degreeAtRegularValue (o.sum oN) (o'.sum oN') (Sum.map f g) (Sum.inl y) =
      degreeAtRegularValue o o' f y := by
  have hcomp := degreeAtRegularValue_comp_eq_finsum_inter_range
    (o.sum oN) o (o'.sum oN') (m := 1) isLocalDiffeomorph_sumInl one_ne_zero
    Sum.inl_injective (o.isOrientationPreservingAt_sum_inl oN) (Sum.map f g) (Sum.inl y)
  have hinl : Sum.map f g ∘ Sum.inl = Sum.inl ∘ f :=
    funext fun x ↦ Sum.map_inl f g x
  rw [hinl, degreeAtRegularValue_comp_left (e := Sum.inl) (by intro x hx; simpa using hx)
      (o'.isOrientationPreservingAt_sum_inl oN' y) hf] at hcomp
  have hrange : (Sum.map f g) ⁻¹' {Sum.inl y} ⊆ range (Sum.inl : M → M ⊕ N) := by
    rintro (x | x) _
    · exact mem_range_self x
    · simp_all
  simpa only [degreeAtRegularValue_def, inter_eq_left.2 hrange] using hcomp.symm

/-- At a point of the right target summand, the signed fibre count of `Sum.map f g` for the sum
orientations is the signed fibre count of `g`, provided `g` is differentiable on its fibre. -/
theorem degreeAtRegularValue_sumMap_inr (o : Manifold.Orientation I M ι)
    (oN : Manifold.Orientation I N ι) (o' : Manifold.Orientation J M' ι)
    (oN' : Manifold.Orientation J N' ι) {f : M → M'} {g : N → N'} {y : N'}
    (hg : ∀ x ∈ g ⁻¹' {y}, MDifferentiableAt I J g x) :
    degreeAtRegularValue (o.sum oN) (o'.sum oN') (Sum.map f g) (Sum.inr y) =
      degreeAtRegularValue oN oN' g y := by
  have hcomp := degreeAtRegularValue_comp_eq_finsum_inter_range
    (o.sum oN) oN (o'.sum oN') (m := 1) isLocalDiffeomorph_sumInr one_ne_zero
    Sum.inr_injective (o.isOrientationPreservingAt_sum_inr oN) (Sum.map f g) (Sum.inr y)
  have hinr : Sum.map f g ∘ Sum.inr = Sum.inr ∘ g :=
    funext fun x ↦ Sum.map_inr f g x
  rw [hinr, degreeAtRegularValue_comp_left (e := Sum.inr) (by intro x hx; simpa using hx)
      (o'.isOrientationPreservingAt_sum_inr oN' y) hg] at hcomp
  have hrange : (Sum.map f g) ⁻¹' {Sum.inr y} ⊆ range (Sum.inr : N → M ⊕ N) := by
    rintro (x | x) _
    · simp_all
    · exact mem_range_self x
  simpa only [degreeAtRegularValue_def, inter_eq_left.2 hrange] using hcomp.symm

end TauCeti
