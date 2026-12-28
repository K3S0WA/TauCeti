import TauCeti.Geometry.Manifold.Boundary.BoundedBallExterior

open Metric Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti.BallExteriorR3Consumer

#check SmoothEmbedding.imageOpenUnitBall
#check SmoothEmbedding.imageUnitSphere
#check SmoothEmbedding.imageClosedUnitBall
#check SmoothEmbedding.boundedBallExterior
#check SmoothEmbedding.mem_imageOpenUnitBall_iff
#check SmoothEmbedding.boundedBallExterior_sdiff_imageUnitSphere
#check SmoothEmbedding.boundedRadialBicollar
#check SmoothEmbedding.boundedRadialBicollar_apply
#check SmoothEmbedding.boundedBallExteriorChartedSpace
#check SmoothEmbedding.isManifold_boundedBallExteriorChartedSpace
#check SmoothEmbedding.boundary_boundedBallExteriorChartedSpace
#check SmoothEmbedding.interior_boundedBallExteriorChartedSpace
#check SmoothEmbedding.contMDiff_subtypeVal_boundedBallExteriorChartedSpace
#check TauCeti.norm_univBallToOpenBall_exp_unitBallParameter_smul
#check TauCeti.time_nonneg_iff_one_le_norm_univBallToOpenBall
#check TauCeti.mem_openBall
#check TauCeti.openBall_zero_one

noncomputable abbrev testE : SmoothEmbedding (𝓡 1) (𝓡 1) ∞
    (openBall (0 : EuclideanSpace ℝ (Fin 1)) 2) (EuclideanSpace ℝ (Fin 1)) :=
  SmoothEmbedding.ofOpens (n := ∞) (openBall (0 : EuclideanSpace ℝ (Fin 1)) 2)

noncomputable abbrev testChart : ChartedSpace (EuclideanHalfSpace 1)
    (SmoothEmbedding.boundedBallExterior testE) :=
  SmoothEmbedding.boundedBallExteriorChartedSpace (R := 2) (by norm_num) testE (by simp)

theorem test_manifold :
    letI := testChart
    IsManifold (𝓡∂ 1) ∞ (SmoothEmbedding.boundedBallExterior testE) := by
  exact SmoothEmbedding.isManifold_boundedBallExteriorChartedSpace (R := 2) (by norm_num)
    (by simp) (by simp) testE

theorem test_boundary :
    letI := testChart
    (𝓡∂ 1).boundary (SmoothEmbedding.boundedBallExterior testE) =
      Subtype.val ⁻¹' SmoothEmbedding.imageUnitSphere testE := by
  exact SmoothEmbedding.boundary_boundedBallExteriorChartedSpace (R := 2) (by norm_num)
    (by simp) testE

theorem test_interior :
    letI := testChart
    (𝓡∂ 1).interior (SmoothEmbedding.boundedBallExterior testE) =
      Subtype.val ⁻¹' (SmoothEmbedding.imageClosedUnitBall testE)ᶜ := by
  exact SmoothEmbedding.interior_boundedBallExteriorChartedSpace (R := 2) (by norm_num)
    (by simp) testE

theorem test_contMDiff :
    letI := testChart
    ContMDiff (𝓡∂ 1) (𝓡 1) ∞
      (Subtype.val : SmoothEmbedding.boundedBallExterior testE →
        EuclideanSpace ℝ (Fin 1)) := by
  exact SmoothEmbedding.contMDiff_subtypeVal_boundedBallExteriorChartedSpace (R := 2)
    (by norm_num) (by simp) (by simp) testE

#print axioms SmoothEmbedding.imageOpenUnitBall
#print axioms SmoothEmbedding.imageUnitSphere
#print axioms SmoothEmbedding.imageClosedUnitBall
#print axioms SmoothEmbedding.boundedBallExterior
#print axioms SmoothEmbedding.mem_imageOpenUnitBall_iff
#print axioms SmoothEmbedding.boundedBallExterior_sdiff_imageUnitSphere
#print axioms SmoothEmbedding.isOpenEmbedding_bounded
#print axioms SmoothEmbedding.boundedRadialBicollar
#print axioms SmoothEmbedding.boundedRadialZeroSlice
#print axioms SmoothEmbedding.range_boundedRadialZeroSlice
#print axioms SmoothEmbedding.isBicollar_boundedRadialBicollar
#print axioms SmoothEmbedding.boundedRadialBicollar_apply
#print axioms SmoothEmbedding.preimage_boundedRadialBicollar
#print axioms SmoothEmbedding.imageClosedUnitBall_eq_range
#print axioms SmoothEmbedding.isCompact_imageClosedUnitBall
#print axioms SmoothEmbedding.isOpen_boundedBallExterior_sdiff
#print axioms SmoothEmbedding.isLocalDiffeomorph_boundedRadialBicollar
#print axioms SmoothEmbedding.contMDiff_boundedRadialBicollar
#print axioms SmoothEmbedding.boundedBallExteriorChartedSpace
#print axioms SmoothEmbedding.isManifold_boundedBallExteriorChartedSpace
#print axioms SmoothEmbedding.boundary_boundedBallExteriorChartedSpace
#print axioms SmoothEmbedding.interior_boundedBallExteriorChartedSpace
#print axioms SmoothEmbedding.contMDiff_subtypeVal_boundedBallExteriorChartedSpace
#print axioms TauCeti.norm_univBallToOpenBall_exp_unitBallParameter_smul
#print axioms TauCeti.time_nonneg_iff_one_le_norm_univBallToOpenBall
#print axioms TauCeti.mem_openBall
#print axioms TauCeti.openBall_zero_one

end TauCeti.BallExteriorR3Consumer
