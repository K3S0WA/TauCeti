module

import TauCeti.Geometry.Manifold.Boundary.BoundedBallExteriorTransport

noncomputable section

open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti.SmoothEmbedding

local notation "𝔼₁" => EuclideanSpace ℝ (Fin 1)

/-- The inclusion of the open ball of radius two in the Euclidean line. -/
def dimensionOneEmbedding :
    SmoothEmbedding (𝓡 1) (𝓡 1) ∞ (TauCeti.openBall (0 : 𝔼₁) (1 + (1 : ℝ))) 𝔼₁ :=
  TauCeti.euclideanOpenBallEmbedding (R := 1 + (1 : ℝ)) 0 (by norm_num)

/-- A concrete ordinary-import use of the one-dimensional transported atlas. -/
@[instance_reducible]
def dimensionOneExteriorChartedSpace :
    ChartedSpace (EuclideanHalfSpace 1) (boundedBallExterior dimensionOneEmbedding) :=
  boundedBallExteriorChartedSpace (n := 1) (δ := 1)
    (by norm_num) (by norm_num) dimensionOneEmbedding

/-- The concrete Euclidean-line exterior is a smooth manifold with boundary. -/
theorem dimensionOneExterior_isManifold :
    letI := dimensionOneExteriorChartedSpace
    IsManifold (𝓡∂ 1) ∞ (boundedBallExterior dimensionOneEmbedding) := by
  let := dimensionOneExteriorChartedSpace
  exact isManifold_boundedBallExteriorChartedSpace (n := 1) (δ := 1)
    (by norm_num) (by norm_num) dimensionOneEmbedding

/-- The concrete one-dimensional boundary is the embedded two-point unit sphere. -/
theorem dimensionOneExterior_boundary :
    letI := dimensionOneExteriorChartedSpace
    (𝓡∂ 1).boundary (boundedBallExterior dimensionOneEmbedding) =
      Subtype.val ⁻¹' imageUnitSphere dimensionOneEmbedding := by
  let := dimensionOneExteriorChartedSpace
  exact boundary_boundedBallExteriorChartedSpace (n := 1) (δ := 1)
    (by norm_num) (by norm_num) dimensionOneEmbedding

/-- The one-dimensional interior is the complement of the embedded closed unit ball. -/
theorem dimensionOneExterior_interior :
    letI := dimensionOneExteriorChartedSpace
    (𝓡∂ 1).interior (boundedBallExterior dimensionOneEmbedding) =
      Subtype.val ⁻¹' (imageClosedUnitBall dimensionOneEmbedding)ᶜ := by
  let := dimensionOneExteriorChartedSpace
  exact interior_boundedBallExteriorChartedSpace (n := 1) (δ := 1)
    (by norm_num) (by norm_num) dimensionOneEmbedding

/-- The concrete one-dimensional subtype inclusion is smooth. -/
theorem dimensionOneExterior_contMDiff :
    letI := dimensionOneExteriorChartedSpace
    ContMDiff (𝓡∂ 1) (𝓡 1) ∞
      (Subtype.val : boundedBallExterior dimensionOneEmbedding → 𝔼₁) := by
  let := dimensionOneExteriorChartedSpace
  exact contMDiff_subtypeVal_boundedBallExteriorChartedSpace (n := 1) (δ := 1)
    (by norm_num) (by norm_num) dimensionOneEmbedding

/-- The concrete nonnegative radial side is the annulus with both bounds explicit. -/
theorem dimensionOneExterior_radialAnnulus :
    boundedTransportAnnulus (R := 1 + (1 : ℝ)) (by norm_num) dimensionOneEmbedding =
        imageRadialAnnulus dimensionOneEmbedding ∧
      boundedTransportAnnulus (R := 1 + (1 : ℝ)) (by norm_num) dimensionOneEmbedding =
        boundedBallExterior dimensionOneEmbedding ∩
          range (boundedTransportBicollar (by norm_num) dimensionOneEmbedding) :=
  boundedTransportAnnulus_eq (m := 0) (M := 𝔼₁) (R := 1 + (1 : ℝ))
    (by norm_num) dimensionOneEmbedding

/-- Twice a unit vector gives a concrete point of the one-dimensional exterior. -/
theorem dimensionOneExterior_nonempty : (boundedBallExterior dimensionOneEmbedding).Nonempty :=
  TauCeti.nonempty_boundedBallExterior_euclideanOpenBallEmbedding 0 (by norm_num)

end TauCeti.SmoothEmbedding
