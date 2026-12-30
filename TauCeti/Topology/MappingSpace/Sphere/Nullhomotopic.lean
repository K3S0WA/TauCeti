/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MappingSpace.Sphere.Unbased
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Null-homotopic maps from spheres and homotopy groups

A nonempty space `Z` is path connected with trivial homotopy groups if and only if every map to `Z`
from a unit sphere of `Fin n → ℝ`, for every `n`, is null-homotopic
(`TauCeti.forall_nullhomotopic_sphere_iff`). In a path-connected space this holds dimension by
dimension (`TauCeti.forall_nullhomotopic_sphere_succ_iff`). These spheres, for the sup norm, are the
boundary spheres of the cells of Mathlib's classical CW complexes. The empty sphere, for `n = 0`, is
included, since `Z` is nonempty.

The homotopies are free, so the action of the fundamental group on the homotopy groups enters: the
homotopy classes of maps from the `k`-sphere are its orbits
(`TauCeti.orbitEquivSphereMapComponents`), and the class of the constant loop is a fixed point.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section 4.1.
-/

public section

open Metric Set Topology Topology.Homotopy unitInterval

namespace TauCeti

variable {Z : Type*} [TopologicalSpace Z]

/-- Null-homotopy of all maps from the `0`-sphere is path connectedness. -/
private theorem forall_nullhomotopic_sphere_one_iff [Nonempty Z] :
    (∀ g : C(sphere (0 : Fin 1 → ℝ) 1, Z), g.Nullhomotopic) ↔ PathConnectedSpace Z := by
  have hs (y : sphere (0 : Fin 1 → ℝ) 1) : (y : Fin 1 → ℝ) 0 = 1 ∨ (y : Fin 1 → ℝ) 0 = -1 := by
    have h := mem_sphere_zero_iff_norm.1 y.property
    rw [Pi.norm_def] at h
    simpa [abs_eq] using h
  have : Finite (sphere (0 : Fin 1 → ℝ) 1) := by
    refine Finite.of_injective (β := ({1, -1} : Set ℝ)) (fun y ↦ ⟨(y : Fin 1 → ℝ) 0, hs y⟩) ?_
    intro x y h
    refine Subtype.ext (funext fun i ↦ ?_)
    rw [Subsingleton.elim i 0]
    exact congrArg Subtype.val h
  refine ⟨fun h ↦ ⟨‹_›, fun z z' ↦ ?_⟩, fun _ g ↦ ?_⟩
  · -- Join the values at the two points by a null-homotopy.
    classical
    obtain ⟨c, ⟨H⟩⟩ := h ⟨fun y ↦ if (y : Fin 1 → ℝ) 0 = 1 then z else z',
      continuous_of_discreteTopology⟩
    have h₁ : Joined z c := by
      simpa [Joined] using (⟨H.evalAt ⟨fun _ ↦ 1, by simp⟩⟩ : Joined _ _)
    have h₂ : Joined z' c := by
      have h := (⟨H.evalAt ⟨fun _ ↦ -1, by simp⟩⟩ : Joined _ _)
      have hne : ((-1 : ℝ) = 1) = False := by norm_num
      simpa [Joined, hne] using h
    exact h₁.trans h₂.symm
  · obtain ⟨c⟩ := (inferInstance : Nonempty Z)
    let γ (y : sphere (0 : Fin 1 → ℝ) 1) : Path (g y) c := PathConnectedSpace.somePath _ _
    exact ⟨c, ⟨{
      toFun := fun q ↦ γ q.2 q.1
      continuous_toFun := continuous_prod_of_discrete_right.2 fun y ↦ (γ y).continuous
      map_zero_left := fun y ↦ (γ y).source
      map_one_left := fun y ↦ (γ y).target }⟩⟩

/-- In a path-connected space, for `k ≥ 1`, all maps from the `k`-sphere are null-homotopic if and
only if the `k`-th homotopy group is trivial. -/
theorem forall_nullhomotopic_sphere_succ_iff [PathConnectedSpace Z] (k : ℕ) [NeZero k]
    (z : Z) : (∀ g : C(sphere (0 : Fin (k + 1) → ℝ) 1, Z), g.Nullhomotopic) ↔
      Subsingleton (HomotopyGroup (Fin k) Z z) := by
  let s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  let e : sphere (0 : Fin (k + 1) → ℝ) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
    sphereHomeomorphOfFinrankEq (by simp)
  let i : C(sphere (0 : Fin (k + 1) → ℝ) 1, sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    ⟨e, e.continuous⟩
  let j : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, sphere (0 : Fin (k + 1) → ℝ) 1) :=
    ⟨e.symm, e.symm.continuous⟩
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) := ⟨s₀⟩
  -- A map is null-homotopic exactly when it is in the component of a constant map.
  have hnull (g : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, Z)) :
      g.Nullhomotopic ↔ ZerothHomotopy.mk g = .mk (.const _ z) := by
    rw [ZerothHomotopy.mk_eq_mk_iff, ← ContinuousMap.homotopic_iff_joined]
    exact ⟨fun ⟨c, hc⟩ ↦ hc.trans
      (ContinuousMap.homotopic_const_iff.2 (PathConnectedSpace.joined c z)), fun h ↦ ⟨z, h⟩⟩
  refine ⟨fun h ↦ ⟨fun a b ↦ ?_⟩, fun _ g ↦ ?_⟩
  · have hall (a : HomotopyGroup (Fin k) Z z) : a = 1 := by
      have h₁ (a) : sphereMapComponent k s₀ z a = .mk (.const _ z) := by
        obtain ⟨g, hg⟩ := ZerothHomotopy.mk_surjective (sphereMapComponent k s₀ z a)
        rw [← hg, ← hnull]
        convert (h (g.comp i)).comp_left j
        ext x
        simp [i, j]
      obtain ⟨γ, hγ⟩ := sphereMapComponent_eq_iff.1 ((h₁ 1).trans (h₁ a).symm)
      exact hγ.symm.trans (smul_one γ)
    rw [hall a, hall b]
  · have hg : (g.comp j).Nullhomotopic := by
      rw [hnull]
      obtain ⟨a, ha⟩ := (orbitEquivSphereMapComponents k s₀ z).surjective
        (.mk (g.comp j))
      obtain ⟨b, hb⟩ := (orbitEquivSphereMapComponents k s₀ z).surjective (.mk (.const _ z))
      rw [← ha, ← hb]
      induction a using Quotient.inductionOn with | h a
      induction b using Quotient.inductionOn with | h b
      rw [Subsingleton.elim a b]
    convert hg.comp_left i
    ext x
    simp [i, j]

/-- **Weak contractibility through free null-homotopies.** Let `Z` be a nonempty space. All maps to
`Z` from the unit spheres of `Fin n → ℝ`, `n ≥ 0`, are null-homotopic if and only if `Z` is path
connected and all its homotopy groups are trivial. -/
theorem forall_nullhomotopic_sphere_iff [Nonempty Z] :
    (∀ (n : ℕ) (g : C(sphere (0 : Fin n → ℝ) 1, Z)), g.Nullhomotopic) ↔
      PathConnectedSpace Z ∧ ∀ (k : ℕ) (z : Z), Subsingleton (HomotopyGroup (Fin k) Z z) := by
  refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ n g ↦ ?_⟩
  · have hZ := forall_nullhomotopic_sphere_one_iff.1 (h 1)
    refine ⟨hZ, fun k z ↦ ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (N := Fin 0) z).1 hZ
    · have : NeZero k := ⟨hk.ne'⟩
      exact (forall_nullhomotopic_sphere_succ_iff k z).1 (h (k + 1))
  · obtain ⟨z⟩ := ‹Nonempty Z›
    rcases n with _ | _ | k
    · have : IsEmpty (sphere (0 : Fin 0 → ℝ) 1) := ⟨fun y ↦ by
      have h := mem_sphere_zero_iff_norm.1 y.property
      rw [Subsingleton.elim (y : Fin 0 → ℝ) 0, norm_zero] at h
      exact zero_ne_one h⟩
      exact ⟨z, by rw [Subsingleton.elim g (.const _ z)]⟩
    · exact forall_nullhomotopic_sphere_one_iff.2 ‹_› g
    · exact (forall_nullhomotopic_sphere_succ_iff (k + 1) z).2 (h _ z) g

end TauCeti
