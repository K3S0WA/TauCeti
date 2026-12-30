module
public import TauCeti.Geometry.Diffeomorphism.SmoothApprox
public import TauCeti.KnotTheory.SmoothCircle
public import Mathlib.Geometry.Manifold.Instances.Real

open Set Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney

#check @Diffeomorph.exists_homotopy_ofSmoothFamily
#print axioms Diffeomorph.exists_homotopy_ofSmoothFamily

/-- The main theorem applies to every continuous family of diffeomorphisms of the circle. -/
theorem consumer_circle (f : C(Circle, TauCeti.Diff (𝓡 1) Circle ∞)) : True := by
  have _ := Diffeomorph.exists_homotopy_ofSmoothFamily (I := 𝓡 1) (I' := 𝓡 1)
    (M := Circle) (P := Circle) f
  trivial

#print axioms consumer_circle
