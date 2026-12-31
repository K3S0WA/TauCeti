/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Glue
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Sum

/-!
# Orientations of disjoint unions of manifolds

Orientations of two manifolds modelled on the same space determine an orientation of their disjoint
union. It is obtained by gluing along the two summand inclusions, whose ranges are disjoint and
cover the union. Each inclusion preserves orientation from its summand to the union, and this
property characterizes the glued orientation.

## Main definitions

* `TauCeti.Manifold.Orientation.sum`: the orientation of a disjoint union of oriented manifolds.

## Main results

* `TauCeti.Manifold.Orientation.isOrientationPreservingAt_sum_inl` and
  `TauCeti.Manifold.Orientation.isOrientationPreservingAt_sum_inr`: the summand inclusions preserve
  orientation.
* `TauCeti.Manifold.Orientation.eq_sum_iff`: preservation on both summands characterizes the
  orientation of the union.
-/

public section

noncomputable section

open Function Set
open scoped Manifold ContDiff

namespace TauCeti.Manifold.Orientation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  {ι : Type*} [Fintype ι]

/-- The orientation of a disjoint union obtained from orientations of its two summands. -/
def sum (o : Orientation I M ι) (oN : Orientation I N ι) : Orientation I (M ⊕ N) ι :=
  glue (n := 1) isLocalDiffeomorph_sumInl isLocalDiffeomorph_sumInr
    Sum.inl_injective Sum.inr_injective Set.range_inl_union_range_inr
    (o₁ := o) (o₂ := oN) (fun _ _ h ↦ by cases h)

/-- The left inclusion preserves orientation from a summand to the oriented disjoint union. -/
theorem isOrientationPreservingAt_sum_inl (o : Orientation I M ι) (oN : Orientation I N ι)
    (x : M) : IsOrientationPreservingAt o (o.sum oN) Sum.inl x :=
  isOrientationPreservingAt_glue_left (n := 1)
    isLocalDiffeomorph_sumInl isLocalDiffeomorph_sumInr
    Sum.inl_injective Sum.inr_injective Set.range_inl_union_range_inr
    (fun _ _ h ↦ by cases h) x

/-- The right inclusion preserves orientation from a summand to the oriented disjoint union. -/
theorem isOrientationPreservingAt_sum_inr (o : Orientation I M ι) (oN : Orientation I N ι)
    (y : N) : IsOrientationPreservingAt oN (o.sum oN) Sum.inr y :=
  isOrientationPreservingAt_glue_right (n := 1)
    isLocalDiffeomorph_sumInl isLocalDiffeomorph_sumInr
    Sum.inl_injective Sum.inr_injective Set.range_inl_union_range_inr
    (fun _ _ h ↦ by cases h) y

/-- An orientation of a disjoint union is the sum orientation exactly when both inclusions
preserve orientation from the summands to it. -/
theorem eq_sum_iff (o : Orientation I M ι) (oN : Orientation I N ι)
    {oSum : Orientation I (M ⊕ N) ι} :
    oSum = o.sum oN ↔
      (∀ x, IsOrientationPreservingAt o oSum Sum.inl x) ∧
        ∀ y, IsOrientationPreservingAt oN oSum Sum.inr y := by
  rw [sum]
  exact eq_glue_iff (n := 1) isLocalDiffeomorph_sumInl isLocalDiffeomorph_sumInr
    Sum.inl_injective Sum.inr_injective Set.range_inl_union_range_inr
    (fun _ _ h ↦ by cases h)

end TauCeti.Manifold.Orientation
