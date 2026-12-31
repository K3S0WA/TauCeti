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

private theorem degreeAtRegularValue_sumMap_eq_add (o : Manifold.Orientation I M ι)
    (oN : Manifold.Orientation I N ι) (o' : Manifold.Orientation J M' ι)
    (oN' : Manifold.Orientation J N' ι) {f : M → M'} {g : N → N'} {y : M' ⊕ N'}
    (hfin : ((Sum.map f g) ⁻¹' {y}).Finite) :
    degreeAtRegularValue (o.sum oN) (o'.sum oN') (Sum.map f g) y =
      degreeAtRegularValue o (o'.sum oN') (Sum.inl ∘ f) y +
        degreeAtRegularValue oN (o'.sum oN') (Sum.inr ∘ g) y := by
  have hinl : Sum.map f g ∘ Sum.inl = Sum.inl ∘ f :=
    funext fun x ↦ Sum.map_inl f g x
  have hinr : Sum.map f g ∘ Sum.inr = Sum.inr ∘ g :=
    funext fun x ↦ Sum.map_inr f g x
  rw [degreeAtRegularValue_eq_add_of_isCompl_range (o.sum oN) o oN (o'.sum oN')
    (m := 1) isLocalDiffeomorph_sumInl isLocalDiffeomorph_sumInr one_ne_zero
    Sum.inl_injective Sum.inr_injective Set.isCompl_range_inl_range_inr
    (o.isOrientationPreservingAt_sum_inl oN) (o.isOrientationPreservingAt_sum_inr oN) hfin,
    hinl, hinr]

/-- At a point of the left target summand, the signed fibre count of `Sum.map f g` for the sum
orientations is the signed fibre count of `f`, provided the displayed fibre is finite and `f` is
differentiable on its fibre. -/
theorem degreeAtRegularValue_sumMap_inl (o : Manifold.Orientation I M ι)
    (oN : Manifold.Orientation I N ι) (o' : Manifold.Orientation J M' ι)
    (oN' : Manifold.Orientation J N' ι) {f : M → M'} {g : N → N'} {y : M'}
    (hfin : ((Sum.map f g) ⁻¹' {Sum.inl y}).Finite)
    (hf : ∀ x ∈ f ⁻¹' {y}, MDifferentiableAt I J f x) :
    degreeAtRegularValue (o.sum oN) (o'.sum oN') (Sum.map f g) (Sum.inl y) =
      degreeAtRegularValue o o' f y := by
  rw [degreeAtRegularValue_sumMap_eq_add o oN o' oN' hfin,
    degreeAtRegularValue_comp_left (e := Sum.inl) (by intro x hx; simpa using hx)
      (o'.isOrientationPreservingAt_sum_inl oN' y) hf,
    degreeAtRegularValue_of_notMem_range (o := oN) (o' := o'.sum oN')
      (f := Sum.inr ∘ g) (y := Sum.inl y) (by simp), add_zero]

/-- At a point of the right target summand, the signed fibre count of `Sum.map f g` for the sum
orientations is the signed fibre count of `g`, provided the displayed fibre is finite and `g` is
differentiable on its fibre. -/
theorem degreeAtRegularValue_sumMap_inr (o : Manifold.Orientation I M ι)
    (oN : Manifold.Orientation I N ι) (o' : Manifold.Orientation J M' ι)
    (oN' : Manifold.Orientation J N' ι) {f : M → M'} {g : N → N'} {y : N'}
    (hfin : ((Sum.map f g) ⁻¹' {Sum.inr y}).Finite)
    (hg : ∀ x ∈ g ⁻¹' {y}, MDifferentiableAt I J g x) :
    degreeAtRegularValue (o.sum oN) (o'.sum oN') (Sum.map f g) (Sum.inr y) =
      degreeAtRegularValue oN oN' g y := by
  rw [degreeAtRegularValue_sumMap_eq_add o oN o' oN' hfin,
    degreeAtRegularValue_of_notMem_range (o := o) (o' := o'.sum oN')
      (f := Sum.inl ∘ f) (y := Sum.inr y) (by simp),
    degreeAtRegularValue_comp_left (e := Sum.inr) (by intro x hx; simpa using hx)
      (o'.isOrientationPreservingAt_sum_inr oN' y) hg, zero_add]

end TauCeti
