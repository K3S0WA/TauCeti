/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.TubularNeighborhood.UniquenessReflection

/-!
# Topological tubular data do not supply a transition derivative

The identity and a piecewise-linear kink are valid topological tubular neighbourhoods on the
whole trivial real line over a compact point base.  Nevertheless there is no family of linear
maps satisfying `HasTransitionFDeriv` for their transition.  Thus the derivative hypothesis of
the framed Alexander theorem cannot be inferred from `IsTubularNeighborhood` alone.
-/

public section

open Set Function Topology Bundle

namespace TauCeti

/-- The increasing piecewise-linear kink `v ↦ min v (2v)` as a homeomorphism. -/
@[expose] noncomputable def kinkHomeomorph : ℝ ≃ₜ ℝ where
  toFun v := min v (2 * v)
  invFun v := max v (v / 2)
  left_inv v := by
    change max (min v (2 * v)) (min v (2 * v) / 2) = v
    by_cases hv : 0 ≤ v
    · rw [min_eq_left (by linarith : v ≤ 2 * v)]
      exact max_eq_left (by linarith)
    · rw [min_eq_right (by linarith : 2 * v ≤ v)]
      rw [show 2 * v / 2 = v by ring]
      exact max_eq_right (by linarith)
  right_inv v := by
    change min (max v (v / 2)) (2 * max v (v / 2)) = v
    by_cases hv : 0 ≤ v
    · rw [max_eq_left (by linarith : v / 2 ≤ v)]
      exact min_eq_left (by linarith)
    · rw [max_eq_right (by linarith : v ≤ v / 2)]
      rw [show 2 * (v / 2) = v by ring]
      exact min_eq_right (by linarith)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem kinkHomeomorph_apply_of_nonneg {v : ℝ} (hv : 0 ≤ v) :
    kinkHomeomorph v = v := by
  change min v (2 * v) = v
  exact min_eq_left (by linarith)

@[simp] theorem kinkHomeomorph_apply_of_neg {v : ℝ} (hv : v < 0) :
    kinkHomeomorph v = 2 * v := by
  change min v (2 * v) = 2 * v
  exact min_eq_right (by linarith)

/-- The kink as a framed tube around the origin on the trivial real line. -/
@[expose] noncomputable def kinkTube : Unit × ℝ → ℝ := fun p ↦ kinkHomeomorph p.2

theorem isFramedTube_kink : IsFramedTube lineCore kinkTube := by
  let e : (Unit × ℝ) ≃ₜ ℝ :=
    { toFun := fun p ↦ kinkHomeomorph p.2
      invFun := fun v ↦ ((), kinkHomeomorph.symm v)
      left_inv := by rintro ⟨⟨⟩, v⟩; simp
      right_inv := by intro v; simp
      continuous_toFun := kinkHomeomorph.continuous.comp continuous_snd
      continuous_invFun := continuous_const.prodMk kinkHomeomorph.symm.continuous }
  refine ⟨?_, fun _ ↦ by simp [kinkTube, kinkHomeomorph, lineCore]⟩
  change IsOpenEmbedding (fun p : Unit × ℝ ↦ kinkHomeomorph p.2)
  exact e.isOpenEmbedding

/-- No fibre-linear family is a derivative of the transition from the kink to the identity. -/
theorem not_hasTransitionFDeriv_lineIdentity_kink (A : Unit → ℝ →L[ℝ] ℝ) :
    ¬ HasTransitionFDeriv lineIdentityTube kinkTube fun x ↦ A x := by
  intro hτ
  obtain ⟨δ, hδ, h⟩ := hτ (1 / 4) (by norm_num)
  let v := δ / 2
  have hv : 0 < v := half_pos hδ
  have hvδ : ‖v‖ < δ := by
    rw [Real.norm_of_nonneg hv.le]
    dsimp [v]
    linarith
  have hnvδ : ‖-v‖ < δ := by rwa [norm_neg]
  obtain ⟨p, hp, hpbound⟩ := h () v hvδ
  obtain ⟨q, hq, hqbound⟩ := h () (-v) hnvδ
  have hpv : p.2 = v := by
    simpa [kinkTube, lineIdentityTube, kinkHomeomorph_apply_of_nonneg hv.le] using hp.symm
  have hqv : q.2 = 2 * (-v) := by
    have hnv : -v < 0 := neg_lt_zero.mpr hv
    simpa [kinkTube, lineIdentityTube, kinkHomeomorph_apply_of_neg hnv] using hq.symm
  rw [hpv] at hpbound
  rw [hqv, map_neg] at hqbound
  simp only [Real.norm_eq_abs, abs_of_nonneg hv.le] at hpbound
  simp only [norm_neg, Real.norm_eq_abs, abs_of_nonneg hv.le] at hqbound
  have hpabs := abs_le.mp hpbound
  have hqabs := abs_le.mp hqbound
  linarith [hpabs.1, hpabs.2, hqabs.1, hqabs.2]

/-- Two valid whole-line tubular neighbourhoods need not have any transition derivative. -/
theorem isTubularNeighborhood_identity_and_kink_no_transitionFDeriv :
    IsTubularNeighborhood lineCore Set.univ
      (lineIdentityTube ∘ trivialTubularDomainHomeomorph) ∧
    IsTubularNeighborhood lineCore Set.univ (kinkTube ∘ trivialTubularDomainHomeomorph) ∧
    ∀ A : Unit → ℝ →L[ℝ] ℝ,
      ¬ HasTransitionFDeriv lineIdentityTube kinkTube fun x ↦ A x :=
  ⟨isTubularNeighborhood_of_isFramedTube isFramedTube_lineIdentity,
    isTubularNeighborhood_of_isFramedTube isFramedTube_kink,
    not_hasTransitionFDeriv_lineIdentity_kink⟩

end TauCeti
