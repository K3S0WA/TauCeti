import TauCeti.Geometry.Manifold.Boundary.BoundedBallExterior

open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff

#check @TauCeti.openBall
#check @TauCeti.coe_openBall
#check @TauCeti.univBallToOpenBall
#check @TauCeti.coe_univBallToOpenBall
#check @TauCeti.surjective_univBallToOpenBall
#check @TauCeti.isEmbedding_univBallToOpenBall
#check @TauCeti.isOpenEmbedding_univBallToOpenBall
#check @TauCeti.unitBallParameter
#check @TauCeti.unitBallParameter_pos
#check @TauCeti.norm_coe_univBallToOpenBall
#check @TauCeti.norm_univBallToOpenBall_lt_one_iff
#check @TauCeti.norm_univBallToOpenBall_eq_one_iff
#check @TauCeti.univBallToOpenBall_image_sphere
#check @TauCeti.isLocalDiffeomorph_univBallToOpenBall

section NormedSpaceOnly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

#check fun (x : E) ↦ TauCeti.univBallToOpenBall (0 : E) (r := 2) (by norm_num) x
#check fun (x : E) ↦ TauCeti.norm_coe_univBallToOpenBall (E := E) (R := 2) (by norm_num) x
#check fun (x : E) ↦ TauCeti.norm_univBallToOpenBall_lt_one_iff (E := E) (R := 2)
  (by norm_num) x
#check TauCeti.univBallToOpenBall_image_sphere (E := E) (R := 2) (by norm_num)

end NormedSpaceOnly

#check @TauCeti.SmoothEmbedding.boundedBallExterior
#check @TauCeti.SmoothEmbedding.mem_imageOpenUnitBall_iff
#check @TauCeti.SmoothEmbedding.isOpenEmbedding_bounded
#check @TauCeti.SmoothEmbedding.boundedRadialBicollar_apply
#check @TauCeti.SmoothEmbedding.isLocalDiffeomorph_boundedRadialBicollar
#check @TauCeti.SmoothEmbedding.contMDiff_boundedRadialBicollar
#check @TauCeti.SmoothEmbedding.boundedBallExteriorSuccChartedSpace
#check @TauCeti.SmoothEmbedding.isManifold_boundedBallExteriorSuccChartedSpace
#check @TauCeti.SmoothEmbedding.boundedBallExteriorChartedSpace
#check @TauCeti.SmoothEmbedding.isManifold_boundedBallExteriorChartedSpace
#check @TauCeti.SmoothEmbedding.boundary_boundedBallExteriorChartedSpace
#check @TauCeti.SmoothEmbedding.interior_boundedBallExteriorChartedSpace
#check @TauCeti.SmoothEmbedding.contMDiff_subtypeVal_boundedBallExteriorChartedSpace
#check @TauCeti.boundedBallExterior_ofOpens_openBall
#check @TauCeti.nonempty_boundedBallExterior_ofOpens_openBall

section C1BoundedExterior

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M]
  [IsManifold (𝓡 (m + 1)) 1 M] [BoundarylessManifold (𝓡 (m + 1)) M]
variable (e : TauCeti.SmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (𝓡 (m + 1)) 1
  (TauCeti.openBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 2) M)

#check TauCeti.SmoothEmbedding.isManifold_boundedBallExteriorSuccChartedSpace
  (m := m) (k := 1) (R := 2) (by norm_num) e (by simp) (by simp)
#check TauCeti.SmoothEmbedding.contMDiff_subtypeVal_boundedBallExteriorSuccChartedSpace
  (m := m) (k := 1) (R := 2) (by norm_num) e (by simp) (by simp)

end C1BoundedExterior

#check @Topology.IsOpenEmbedding.ballExteriorChartedSpace
#check @Topology.IsOpenEmbedding.ballExteriorBoundaryDiffeomorph
#check @Topology.IsOpenEmbedding.coe_ballExteriorBoundaryDiffeomorph_symm_apply
#check @Topology.IsOpenEmbedding.apply_ballExteriorBoundaryDiffeomorph

#print axioms TauCeti.univBallToOpenBall
#print axioms TauCeti.surjective_univBallToOpenBall
#print axioms TauCeti.isEmbedding_univBallToOpenBall
#print axioms TauCeti.isOpenEmbedding_univBallToOpenBall
#print axioms TauCeti.unitBallParameter_pos
#print axioms TauCeti.norm_coe_univBallToOpenBall
#print axioms TauCeti.norm_univBallToOpenBall_lt_one_iff
#print axioms TauCeti.norm_univBallToOpenBall_eq_one_iff
#print axioms TauCeti.univBallToOpenBall_image_sphere
#print axioms TauCeti.isLocalDiffeomorph_univBallToOpenBall
#print axioms TauCeti.SmoothEmbedding.mem_imageOpenUnitBall_iff
#print axioms TauCeti.SmoothEmbedding.isOpenEmbedding_bounded
#print axioms TauCeti.SmoothEmbedding.isBicollar_boundedRadialBicollar
#print axioms TauCeti.SmoothEmbedding.boundedRadialBicollar_apply
#print axioms TauCeti.SmoothEmbedding.isLocalDiffeomorph_boundedRadialBicollar
#print axioms TauCeti.SmoothEmbedding.contMDiff_boundedRadialBicollar
#print axioms TauCeti.SmoothEmbedding.boundedBallExteriorSuccChartedSpace
#print axioms TauCeti.SmoothEmbedding.isManifold_boundedBallExteriorSuccChartedSpace
#print axioms TauCeti.SmoothEmbedding.boundedBallExteriorChartedSpace
#print axioms TauCeti.SmoothEmbedding.isManifold_boundedBallExteriorChartedSpace
#print axioms TauCeti.SmoothEmbedding.boundary_boundedBallExteriorChartedSpace
#print axioms TauCeti.SmoothEmbedding.interior_boundedBallExteriorChartedSpace
#print axioms TauCeti.SmoothEmbedding.contMDiff_subtypeVal_boundedBallExteriorChartedSpace
#print axioms Topology.IsOpenEmbedding.ballExteriorChartedSpace
#print axioms Topology.IsOpenEmbedding.ballExteriorBoundaryDiffeomorph
#print axioms Topology.IsOpenEmbedding.coe_ballExteriorBoundaryDiffeomorph_symm_apply
#print axioms Topology.IsOpenEmbedding.apply_ballExteriorBoundaryDiffeomorph
