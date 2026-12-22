/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.BallExteriorEmbedding

/-!
# Euclidean checks for the ball-exterior embedding

This ordinary downstream consumer instantiates the public embedding and relative-slice theorems for
the identity on Euclidean space. It also proves non-vacuity by exhibiting a vector of norm two in
the exterior of the open unit ball.
-/

public section

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace TauCeti

theorem isLocalDiffeomorph_id_euclidean (n : ℕ) :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (𝓡 (n + 1)) ∞
      (id : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) :=
  (Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) _ ∞).isLocalDiffeomorph

/-- The exterior of the open unit ball in any finite-dimensional Euclidean space is nonempty. -/
theorem nonempty_ballExterior_id (n : ℕ) :
    Nonempty (ballExterior (id : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  let v : EuclideanSpace ℝ (Fin (n + 1)) :=
    (2 : ℝ) • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
  have hv : ‖v‖ = 2 := by
    dsimp [v, EuclideanSpace.single]
    rw [norm_smul, PiLp.norm_single]
    norm_num
  exact ⟨⟨v, by simp [Metric.mem_ball, dist_zero_right, hv]⟩⟩

/-- The public smooth-embedding theorem applies to the identity on Euclidean space. -/
theorem isSmoothEmbedding_subtypeVal_ballExterior_id (n : ℕ) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
    letI := (IsOpenEmbedding.id : IsOpenEmbedding (id : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)))).ballExteriorChartedSpace (n := n) zero_lt_one
    Manifold.IsSmoothEmbedding (𝓡∂ (n + 1)) (𝓡 (n + 1)) ∞
      (Subtype.val : ballExterior (id : EuclideanSpace ℝ (Fin (n + 1)) →
        EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  exact IsOpenEmbedding.isSmoothEmbedding_subtypeVal_ballExteriorChartedSpace IsOpenEmbedding.id
    (isLocalDiffeomorph_id_euclidean n) le_rfl zero_lt_one

/-- The public relative-slice theorem also applies to the identity on Euclidean space. -/
theorem isSliceEmbedding_subtypeVal_ballExterior_id (n : ℕ) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
    letI := (IsOpenEmbedding.id : IsOpenEmbedding (id : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)))).ballExteriorChartedSpace (n := n) zero_lt_one
    let h := IsOpenEmbedding.isSmoothEmbedding_subtypeVal_ballExteriorChartedSpace
      IsOpenEmbedding.id (isLocalDiffeomorph_id_euclidean n) le_rfl zero_lt_one
    IsSliceEmbedding (Set.range (𝓡∂ (n + 1)) ×ˢ ({0} : Set h.isImmersion.complement))
      (Subtype.val : ballExterior (id : EuclideanSpace ℝ (Fin (n + 1)) →
        EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  exact IsOpenEmbedding.isSliceEmbedding_subtypeVal_ballExteriorChartedSpace IsOpenEmbedding.id
    (isLocalDiffeomorph_id_euclidean n) le_rfl zero_lt_one

end TauCeti
