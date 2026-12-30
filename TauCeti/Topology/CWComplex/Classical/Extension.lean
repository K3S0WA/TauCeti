/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CWComplex.Classical.Lift
public import TauCeti.Topology.Homotopy.Extension.Ball

/-!
# Extending maps over a relative CW complex

Let `C` be a relative CW complex with base `D`, and let `Y` be a space such that every map from
the sphere `Sⁿ⁻¹` to `Y` is null-homotopic, for each `n` for which `C` has `n`-cells.  Then every
map `D → Y` extends to a map `C → Y`, and more generally every map out of the skeleton
`skeletonLT C k` extends over `C` when the condition holds for the cells of dimension at least
`k`.

This is the case of a map to a point in the lifting theorem
`TauCeti.exists_lift_skeletonLT_of_forall_closedBall`, which constructs the extension skeleton by
skeleton: a null-homotopic map from the sphere extends over the closed ball
(`ContinuousMap.nullhomotopic_iff_exists_extension_closedBall`).

The spheres are those of the characteristic maps, the unit spheres of `Fin n → ℝ` with the sup
norm.  For `n = 0` the sphere is empty and the closed ball is a point, so the hypothesis for
`0`-cells says that `Y` is nonempty.  For path-connected `Y` the condition in dimension `n` is
Hatcher's hypothesis `πₙ₋₁(Y) = 0`, stated through free null-homotopies of maps from the sphere.

## Main results

* `TauCeti.exists_extension_skeletonLT_of_nullhomotopic`: maps out of `skeletonLT C k` extend over
  `C` when maps to `Y` from the boundary spheres of the cells of dimension at least `k` are
  null-homotopic.
* `TauCeti.exists_extension_of_nullhomotopic`: the **extension lemma**, maps out of the base `D`
  extend over `C`.
* `TauCeti.exists_extension_of_contractibleSpace`: maps out of the base into a contractible space
  extend over `C`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1, Lemma 4.7 (the extension lemma).
* G. W. Whitehead, *Elements of Homotopy Theory*, Chapter II, Section 3.
-/

public section

noncomputable section

open Metric Set Topology Topology.RelCWComplex

universe u

namespace TauCeti

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]
  {Y : Type*} [TopologicalSpace Y]

/-- **Maps out of a skeleton extend over a relative CW complex** when, for every `n ≥ k` such that
`C` has `n`-cells, every map from the unit sphere of `Fin n → ℝ` to `Y` is null-homotopic. -/
theorem exists_extension_skeletonLT_of_nullhomotopic (k : ℕ)
    (h : ∀ n, k ≤ n → Nonempty (cell C n) → ∀ g : C(sphere (0 : Fin n → ℝ) 1, Y),
      g.Nullhomotopic)
    (f : C((skeletonLT C k : Set X), Y)) :
    ∃ F : C(C, Y), ∀ x : (skeletonLT C k : Set X),
      F ⟨x, (skeletonLT C k).subset_complex x.property⟩ = f x := by
  -- A map to `Y` is a lift of the constant map to a point.
  obtain ⟨F, -, hF⟩ := exists_lift_skeletonLT_of_forall_closedBall (p := fun _ : Y ↦ ()) k
    (fun n hkn hn _ g _ ↦ by
      obtain ⟨G, hG⟩ := g.nullhomotopic_iff_exists_extension_closedBall.1 (h n hkn hn g)
      exact ⟨G, fun _ ↦ rfl, hG⟩) (.const _ ()) f fun _ ↦ rfl
  exact ⟨F, hF⟩

/-- **The extension lemma.**  Every map out of the base of a relative CW complex extends over the
complex when, for every `n` such that `C` has `n`-cells, every map from the unit sphere of
`Fin n → ℝ` to `Y` is null-homotopic. -/
theorem exists_extension_of_nullhomotopic
    (h : ∀ n, Nonempty (cell C n) → ∀ g : C(sphere (0 : Fin n → ℝ) 1, Y), g.Nullhomotopic)
    (f : C(D, Y)) :
    ∃ F : C(C, Y), ∀ x : D, F ⟨x, base_subset_complex x.property⟩ = f x := by
  have h0 : (skeletonLT C (0 : ℕ) : Set X) = D := skeletonLT_zero_eq_base
  obtain ⟨F, hF⟩ := exists_extension_skeletonLT_of_nullhomotopic 0 (fun n _ ↦ h n)
    (f.comp ⟨Set.inclusion h0.le, continuous_inclusion h0.le⟩)
  exact ⟨F, fun x ↦ hF ⟨x, h0.ge x.property⟩⟩

/-- Every map out of the base of a relative CW complex into a contractible space extends over the
complex. -/
theorem exists_extension_of_contractibleSpace [ContractibleSpace Y] (f : C(D, Y)) :
    ∃ F : C(C, Y), ∀ x : D, F ⟨x, base_subset_complex x.property⟩ = f x :=
  exists_extension_of_nullhomotopic (fun _ _ g ↦ (id_nullhomotopic Y).comp_left g) f

end TauCeti
