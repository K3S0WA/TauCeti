import TauCeti.Geometry.Diffeomorphism.SmoothFamily

open Filter Set Topology
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney

#check @Diffeomorph.SmoothFamily
#check @Diffeomorph.ContinuousSmoothFamily
#check @Diffeomorph.SmoothFamily.adjoint
#check @Diffeomorph.SmoothFamily.ofSmoothFamily
#check @Diffeomorph.SmoothFamily.ofSmoothFamily_apply
#check @Diffeomorph.ContinuousSmoothFamily.adjoint
#check @Diffeomorph.ofSmoothFamilyMap
#check @Diffeomorph.ofContinuousSmoothFamily
#check @Diffeomorph.ofSmoothFamilyEquiv
#check @Diffeomorph.continuous_adjoint
#check @Diffeomorph.SmoothFamily.jointWeakWhitneyTopology
#check @Diffeomorph.SmoothFamily.compactOpenTopology
#check @Diffeomorph.SmoothFamily.continuous_ofSmoothFamily
#check @Diffeomorph.SmoothFamily.jointWeakWhitney_le_compactOpen
#check @TauCeti.continuousCircleRotationHom
#check @TauCeti.continuousCircleRotationHom_apply
#check @TauCeti.absRotationFamily
#check @TauCeti.absRotationFamily_apply
#check @TauCeti.absRotationFamily_notMem_range_ofSmoothFamily
#check @TauCeti.oscillatingPhase
#check @TauCeti.oscillatingPhase_exp
#check @TauCeti.oscillatingRotationFamily
#check @TauCeti.oscillatingRotationFamily_apply
#check @TauCeti.circleIdentitySmoothFamily
#check @TauCeti.tendsto_ofSmoothFamily_oscillating
#check @TauCeti.hasDerivAt_oscillatingRotationFamily_zero
#check @TauCeti.CircleSmoothFamily
#check @TauCeti.not_continuous_adjoint_compactOpen_circle
#check @TauCeti.jointWeakWhitney_lt_compactOpen_circle

private theorem consumer_abs_adjoint_continuous :
    Continuous fun z : ℝ × Circle ↦ TauCeti.absRotationFamily z.1 z.2 :=
  Diffeomorph.continuous_adjoint TauCeti.absRotationFamily

private theorem consumer_abs_formula (t : ℝ) (z : Circle) :
    TauCeti.absRotationFamily t z = Circle.exp |t| * z :=
  TauCeti.absRotationFamily_apply t z

private theorem consumer_derivative (k : ℕ) (z : Circle) :
    HasDerivAt (fun t : ℝ ↦ ((TauCeti.oscillatingRotationFamily k).val (Circle.exp t) z : ℂ))
      (Complex.I * (z : ℂ)) 0 :=
  TauCeti.hasDerivAt_oscillatingRotationFamily_zero k z

#print axioms Diffeomorph.ofSmoothFamilyEquiv
#print axioms Diffeomorph.continuous_adjoint
#print axioms Diffeomorph.SmoothFamily.continuous_ofSmoothFamily
#print axioms Diffeomorph.SmoothFamily.jointWeakWhitney_le_compactOpen
#print axioms TauCeti.absRotationFamily_notMem_range_ofSmoothFamily
#print axioms TauCeti.tendsto_ofSmoothFamily_oscillating
#print axioms TauCeti.hasDerivAt_oscillatingRotationFamily_zero
#print axioms TauCeti.not_continuous_adjoint_compactOpen_circle
#print axioms TauCeti.jointWeakWhitney_lt_compactOpen_circle
#print axioms consumer_abs_adjoint_continuous
