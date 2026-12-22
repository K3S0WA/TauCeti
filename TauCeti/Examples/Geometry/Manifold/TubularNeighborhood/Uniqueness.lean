/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.TubularNeighborhood.Uniqueness

/-!
# Non-vacuity of the line-tube obstruction

This ordinary downstream import checks that the identity and reflected line-tube models
are genuine, distinct tubular-neighborhood data.
-/

public section

open Bundle Set

namespace TauCeti

def nontrivialLinePoint :
    (Set.univ : Set (TotalSpace ℝ (Bundle.Trivial PUnit ℝ))) :=
  ⟨⟨default, 1⟩, mem_univ _⟩

/-- The identity and reflection models are non-vacuous and have different identifications. -/
theorem trivialLine_tubular_models_nonvacuous :
    (IsTubularNeighborhood (fun _ : PUnit ↦ (0 : ℝ))
      (Set.univ : Set (TotalSpace ℝ (Bundle.Trivial PUnit ℝ))) trivialLineId) ∧
    (IsTubularNeighborhood (fun _ : PUnit ↦ (0 : ℝ))
      (Set.univ : Set (TotalSpace ℝ (Bundle.Trivial PUnit ℝ))) trivialLineNeg) ∧
    trivialLineId nontrivialLinePoint ≠ trivialLineNeg nontrivialLinePoint := by
  refine ⟨isTubularNeighborhood_trivialLineId, isTubularNeighborhood_trivialLineNeg, ?_⟩
  norm_num [nontrivialLinePoint]

end TauCeti
