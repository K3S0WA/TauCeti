/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CWComplex.Classical.Skeleton.Induction

/-!
# Lifting maps from relative CW complexes cell by cell

Let `p : E → B` be a map, `C` a relative CW complex with base `D`, and `f : C → B` a continuous map
with a lift to `E` on `D`. If lifts from spheres extend over closed balls, for the dimensions of the
cells of `C`, then the lift on `D` extends to a lift of `f`
(`TauCeti.exists_lift_of_forall_closedBall`), and similarly for a lift on a skeleton
(`TauCeti.exists_lift_skeletonLT_of_forall_closedBall`). For `B` a point this gives the extension
lemma `TauCeti.exists_extension_of_nullhomotopic`.

The hypothesis concerns the closed unit balls of the sup norm on `Fin n → ℝ`, the domains of the
characteristic maps. The lift is constructed skeleton by skeleton, with the gluing lemmas
`TauCeti.exists_continuousMap_prod_skeletonLT_succ` and
`TauCeti.exists_continuousMap_prod_complex_of_skeletonLT`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1, Lemma 4.7 (the extension lemma), and Section 4.2, Proposition 4.48.
-/

public section

open Metric Set Topology Topology.RelCWComplex

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]
  {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}

/-- A lift on `skeletonLT C n` extends to `skeletonLT C (n + 1)` if lifts from the sphere extend
over the closed ball of dimension `n`. -/
private theorem exists_lift_skeletonLT_succ {f : C(C, B)} {n : ℕ}
    (hp : Nonempty (cell C n) → ∀ (φ : C(closedBall (0 : Fin n → ℝ) 1, B))
      (g : C(sphere (0 : Fin n → ℝ) 1, E)),
      (∀ y, p (g y) = φ ⟨y, sphere_subset_closedBall y.property⟩) →
        ∃ G : C(closedBall (0 : Fin n → ℝ) 1, E), (∀ y, p (G y) = φ y) ∧
          ∀ y : sphere (0 : Fin n → ℝ) 1, G ⟨y, sphere_subset_closedBall y.property⟩ = g y)
    (u : C(Unit × (skeletonLT C n : Set X), E))
    (hu : ∀ z, p (u z) = f ⟨z.2, (skeletonLT C n).subset_complex z.2.property⟩) :
    ∃ F : C(Unit × (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X), E),
      (∀ z, p (F z) = f ⟨z.2, (skeletonLT C _).subset_complex z.2.property⟩) ∧
        ∀ z (x : X) (hx : x ∈ (skeletonLT C n : Set X)),
          F (z, ⟨x, skeletonLT_mono (by exact_mod_cast n.le_succ) hx⟩) = u (z, ⟨x, hx⟩) := by
  let ψ (j : cell C n) : C(closedBall (0 : Fin n → ℝ) 1, C) :=
    ⟨fun y ↦ ⟨map n j y, closedCell_subset_complex n j ⟨y, y.property, rfl⟩⟩,
      (continuous_map_closedBall j).subtype_mk _⟩
  have hext (j : cell C n) : ∃ K : C(Unit × closedBall (0 : Fin n → ℝ) 1, E),
      (∀ z y, p (K (z, y)) = f (ψ j y)) ∧
        ∀ z (y : closedBall (0 : Fin n → ℝ) 1) (hy : (y : Fin n → ℝ) ∈ sphere 0 1),
          K (z, y) = u (z, ⟨map n j y, cellFrontier_subset_skeletonLT n j ⟨y, hy, rfl⟩⟩) := by
    let g : C(sphere (0 : Fin n → ℝ) 1, E) :=
      ⟨fun y ↦ u ((), ⟨map n j y, cellFrontier_subset_skeletonLT n j ⟨y, y.property, rfl⟩⟩),
        u.continuous.comp (continuous_const.prodMk
          (((continuousOn n j).comp_continuous continuous_subtypeVal
            fun y ↦ sphere_subset_closedBall y.property).subtype_mk _))⟩
    obtain ⟨G, hG, hGg⟩ := hp ⟨j⟩ (f.comp (ψ j)) g fun y ↦ hu _
    exact ⟨G.comp .snd, fun _ y ↦ hG y, fun () y hy ↦ hGg ⟨y, hy⟩⟩
  choose K hK hKu using hext
  obtain ⟨F, hFu, hFK⟩ := exists_continuousMap_prod_skeletonLT_succ u K hKu
  refine ⟨F, fun ⟨z, x⟩ ↦ ?_, hFu⟩
  rcases mem_skeletonLT_succ_iff.1 x.property with hx | ⟨j, y, hy, hxy⟩
  · exact (congrArg p (hFu z x hx)).trans (hu _)
  · obtain rfl : x = ⟨map n j y, map_mem_skeletonLT_succ j hy.le⟩ := Subtype.ext hxy.symm
    exact (congrArg p (hFK j z ⟨y, mem_closedBall_zero_iff.2 hy.le⟩)).trans (hK j _ _)

/-- **Lifts on a skeleton extend over a relative CW complex if they extend over its cells.** Let `C`
be a relative CW complex, let `p : E → B` be a map, and let `f : C → B` be continuous. Suppose that
for every `n ≥ k` such that `C` has `n`-cells, every lift on the unit sphere of a map from the
closed unit ball of `Fin n → ℝ` to `B` extends to a lift on the ball. Then every lift of `f` on the
skeleton `skeletonLT C k` extends to a lift of `f`. -/
theorem exists_lift_skeletonLT_of_forall_closedBall (k : ℕ)
    (hp : ∀ n, k ≤ n → Nonempty (cell C n) → ∀ (φ : C(closedBall (0 : Fin n → ℝ) 1, B))
      (g : C(sphere (0 : Fin n → ℝ) 1, E)),
      (∀ y, p (g y) = φ ⟨y, sphere_subset_closedBall y.property⟩) →
        ∃ G : C(closedBall (0 : Fin n → ℝ) 1, E), (∀ y, p (G y) = φ y) ∧
          ∀ y : sphere (0 : Fin n → ℝ) 1, G ⟨y, sphere_subset_closedBall y.property⟩ = g y)
    (f : C(C, B)) (g : C((skeletonLT C k : Set X), E))
    (hg : ∀ x, p (g x) = f ⟨x, (skeletonLT C k).subset_complex x.property⟩) :
    ∃ F : C(C, E), (∀ x, p (F x) = f x) ∧ ∀ x : (skeletonLT C k : Set X),
      F ⟨x, (skeletonLT C k).subset_complex x.property⟩ = g x := by
  let T (j : ℕ) := {u : C(Unit × (skeletonLT C ((k + j : ℕ) : ℕ∞) : Set X), E) //
    ∀ z, p (u z) = f ⟨z.2, (skeletonLT C _).subset_complex z.2.property⟩}
  have step (j : ℕ) (u : T j) : ∃ u' : T (j + 1), ∀ z (x : X)
      (hx : x ∈ (skeletonLT C ((k + j : ℕ) : ℕ∞) : Set X)),
        u'.val (z, ⟨x, skeletonLT_mono (by exact_mod_cast (k + j).le_succ) hx⟩) =
          u.val (z, ⟨x, hx⟩) := by
    obtain ⟨F, hF, hF'⟩ :=
      exists_lift_skeletonLT_succ (hp (k + j) (Nat.le_add_right k j)) u.val u.property
    exact ⟨⟨F, hF⟩, hF'⟩
  choose next hnext using step
  let u (j : ℕ) : T j := j.rec ⟨g.comp .snd, fun z ↦ hg z.2⟩ next
  obtain ⟨F, hF⟩ := exists_continuousMap_prod_complex_of_skeletonLT
    (fun j ↦ (u j).val) fun j ↦ hnext j (u j)
  refine ⟨F.comp ⟨fun x ↦ ((), x), by fun_prop⟩, fun x ↦ ?_, fun x ↦ hF 0 () x x.property⟩
  obtain ⟨j, hj⟩ := exists_mem_skeletonLT_add k x.property
  exact (congrArg p (hF j () x hj)).trans ((u j).property _)

/-- **Lifts on the base extend over a relative CW complex if they extend over its cells**: the case
of `exists_lift_skeletonLT_of_forall_closedBall` in which the lift is given on the base `D`. -/
theorem exists_lift_of_forall_closedBall
    (hp : ∀ n, Nonempty (cell C n) → ∀ (φ : C(closedBall (0 : Fin n → ℝ) 1, B))
      (g : C(sphere (0 : Fin n → ℝ) 1, E)),
      (∀ y, p (g y) = φ ⟨y, sphere_subset_closedBall y.property⟩) →
        ∃ G : C(closedBall (0 : Fin n → ℝ) 1, E), (∀ y, p (G y) = φ y) ∧
          ∀ y : sphere (0 : Fin n → ℝ) 1, G ⟨y, sphere_subset_closedBall y.property⟩ = g y)
    (f : C(C, B)) (g : C(D, E)) (hg : ∀ x : D, p (g x) = f ⟨x, base_subset_complex x.property⟩) :
    ∃ F : C(C, E), (∀ x, p (F x) = f x) ∧
      ∀ x : D, F ⟨x, base_subset_complex x.property⟩ = g x := by
  have h0 : (skeletonLT C (0 : ℕ) : Set X) = D := skeletonLT_zero_eq_base
  obtain ⟨F, hF, hFg⟩ := exists_lift_skeletonLT_of_forall_closedBall 0 (fun n _ ↦ hp n) f
    (g.comp ⟨Set.inclusion h0.le, continuous_inclusion h0.le⟩) fun x ↦ hg _
  exact ⟨F, hF, fun x ↦ hFg ⟨x, h0.ge x.property⟩⟩

end TauCeti
