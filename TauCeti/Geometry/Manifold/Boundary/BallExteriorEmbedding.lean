/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.BallExterior
public import TauCeti.Geometry.Manifold.LocallyFlat.Smooth

/-!
# The exterior of a smooth coordinate ball is smoothly embedded

The exterior `TauCeti.ballExterior φ r` of a coordinate ball is the outer side of the sphere
bicollar. Its inclusion into the ambient manifold is therefore a `C^k` smooth embedding in the
strong sense: it is both a `C^k` immersion and a topological embedding. This upgrades
`Topology.IsOpenEmbedding.contMDiff_subtypeVal_ballExteriorChartedSpace`, which proves only
smoothness.

The source is modelled on the half-space `𝓡∂ (n + 1)` and has intrinsic boundary the sphere,
while the target is modelled on the boundaryless model `𝓡 (n + 1)`. Consequently the local
flatness conclusion is relative: `TauCeti.IsSliceEmbedding.of_isSmoothEmbedding` flattens the
inclusion onto `Set.range (𝓡∂ (n + 1)) ×ˢ {0}`. This is the honest local picture of a closed
half-space embedded in Euclidean space. It is not an assertion that the preimage of the ambient
model's boundary is the intrinsic boundary of the exterior: the ambient boundary is empty, while
the intrinsic boundary is the sphere. Nor is it an application of the boundaryless-source theorem
`TauCeti.IsLocallyFlat.of_isSmoothEmbedding`.

## Main results

* `Topology.IsOpenEmbedding.isSmoothEmbedding_subtypeVal_ballExteriorChartedSpace`: the exterior
  inclusion is a smooth embedding.
* `Topology.IsOpenEmbedding.isSliceEmbedding_subtypeVal_ballExteriorChartedSpace`: the induced
  relative slice embedding, with the complement carried by that smooth embedding's immersion.
-/

public section

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Topology.IsOpenEmbedding

variable {E X : Type*} {n : ℕ} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = n + 1)] [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) X] {φ : E → X} {r : ℝ}

/-- The exterior inclusion has the relative slice supplied by its smooth embedding. The source
model is deliberately the half-space and the ambient model is boundaryless. -/
theorem isSliceEmbedding_subtypeVal_ballExteriorChartedSpace {k : WithTop ℕ∞}
    [IsManifold (𝓡 (n + 1)) k X] (hφ : IsOpenEmbedding φ)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡 (n + 1)) k φ) (hk : k ≤ ∞) (hr : 0 < r) :
    letI := hφ.ballExteriorChartedSpace (n := n) hr
    let h := hφ.isSmoothEmbedding_subtypeVal_ballExteriorChartedSpace hφd hk hr
    TauCeti.IsSliceEmbedding
      (Set.range (𝓡∂ (n + 1)) ×ˢ ({0} : Set h.isImmersion.complement))
      (Subtype.val : TauCeti.ballExterior φ r → X) := by
  let := hφ.ballExteriorChartedSpace (n := n) hr
  exact TauCeti.IsSliceEmbedding.of_isSmoothEmbedding
    (hφ.isSmoothEmbedding_subtypeVal_ballExteriorChartedSpace hφd hk hr)

end Topology.IsOpenEmbedding
