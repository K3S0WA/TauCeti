/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.TubularNeighborhood.PointCore
public import TauCeti.Topology.VectorBundle.Smul
public import Mathlib.Topology.VectorBundle.Constructions

/-!
# Identity and reflection as tubular neighbourhoods

This ordinary consumer of `TubularNeighborhood.Uniqueness` realizes identity and reflection on the
trivial real line as genuine tubular neighbourhoods of the same zero-section core.  The constant
identity isotopy satisfies the corrected endpoint law with reflection as its explicit fibrewise-
linear comparison.  Thus the comparison is not redundant and is not isotopic to the identity.
-/

public section

noncomputable section

open Set Function Topology Bundle Manifold
open scoped ContDiff Manifold

namespace TauCeti.Examples.TubularUniqueness

/-- The one-point base of the trivial real line. -/
abbrev LineBase := PUnit

/-- The fibre family of the trivial real line. -/
abbrev LineFiber : LineBase → Type := fun _ => ℝ

/-- The total space of the trivial real line. -/
abbrev LineTotal := TotalSpace ℝ LineFiber

/-- The common zero-section core. -/
abbrev LineCore : LineBase → LineTotal := zeroSection ℝ LineFiber

/-- Reflection in the fibre of the trivial real line. -/
@[expose] def lineReflection : LineTotal ≃ₜ LineTotal :=
  TauCeti.VectorBundle.affineHomeomorph (-1 : ℝ) (by norm_num) (fun _ : LineBase => (0 : ℝ)) (by
    change Continuous (zeroSection ℝ LineFiber)
    exact Bundle.Trivialization.continuous_zeroSection ℝ)

@[simp] theorem lineReflection_apply (p : LineTotal) :
    lineReflection p = TotalSpace.mk' ℝ p.proj (-p.snd) := by
  simp [lineReflection, TauCeti.VectorBundle.affineHomeomorph_apply]

/-- Reflection as explicit fibrewise-linear comparison data. -/
@[expose] def lineComparison : FiberwiseLinearHomeomorph ℝ LineFiber where
  toHomeomorph := lineReflection
  linear _ := LinearEquiv.neg ℝ
  apply_eq p := by simp

@[simp] theorem lineComparison_apply (p : LineTotal) :
    lineComparison.toHomeomorph p = TotalSpace.mk' ℝ p.proj (-p.snd) :=
  lineReflection_apply p

/-- The comparison really is reflection on every fibre. -/
theorem lineComparison_linear (x : LineBase) :
    lineComparison.linear x = LinearEquiv.neg ℝ := rfl

/-- The zero section is an embedding. -/
theorem isEmbedding_lineCore : IsEmbedding LineCore :=
  Function.LeftInverse.isEmbedding (f := TotalSpace.proj) (fun _ => rfl)
    (FiberBundle.continuous_proj ℝ LineFiber)
    (Bundle.Trivialization.continuous_zeroSection ℝ)

/-- Radial contraction of the trivial real line is jointly continuous. -/
theorem continuous_lineRadial : Continuous (fun p : Icc (0 : ℝ) 1 × LineTotal =>
    (⟨p.2.proj, (p.1 : ℝ) • p.2.snd⟩ : LineTotal)) :=
  (continuous_subtypeVal.comp continuous_fst).smul_totalSpace continuous_snd

/-- The identity identification is a tubular neighbourhood of the zero-section core. -/
theorem isTubularNeighborhood_lineIdentity :
    IsTubularNeighborhood LineCore (Set.univ : Set LineTotal) (fun u => u.val) :=
  isTubularNeighborhood_zeroSection isEmbedding_lineCore continuous_lineRadial

/-- Reflection is also a tubular neighbourhood of the same zero-section core. -/
theorem isTubularNeighborhood_lineReflection :
    IsTubularNeighborhood LineCore (Set.univ : Set LineTotal)
      (fun u => lineComparison.toHomeomorph u.val) :=
  isTubularNeighborhood_lineIdentity.postcomposeHomeomorph lineComparison.toHomeomorph
    lineComparison.map_zeroSection

/-- The constant identity family on the whole trivial line. -/
@[expose] def lineH : unitInterval × (Set.univ : Set LineTotal) → LineTotal := fun q => q.2.val

/-- Every slice of the constant identity family is the identity tubular neighbourhood. -/
theorem isTubularIsotopy_lineH : IsTubularIsotopy LineCore Set.univ lineH where
  continuous := continuous_subtypeVal.comp continuous_snd
  slice _ := isTubularNeighborhood_lineIdentity

/-- Identity and reflection fit the corrected uniqueness conclusion, with reflection itself as the
fibrewise-linear comparison. -/
@[expose] def lineIsotopyLinearComparison : TubularIsotopyLinearComparison LineCore Set.univ
    (fun u => u.val) (fun u => lineComparison.toHomeomorph u.val) where
  H := lineH
  isTubularIsotopy := isTubularIsotopy_lineH
  comparison := lineComparison
  mapsTo _ _ := Set.mem_univ _
  mapsTo_symm _ _ := Set.mem_univ _
  endpoint_zero _ := rfl
  endpoint_one u := by
    change (u : LineTotal) = lineComparison.toHomeomorph (lineComparison.toHomeomorph u)
    rw [lineComparison_apply, lineComparison_apply]
    simp

/-- The exact endpoint law `Φ H₁ = g`: inverse precomposition by reflection turns the constant
identity final slice into the reflected tubular identification. -/
theorem line_comparison_precompose_one :
    lineIsotopyLinearComparison.comparison.precompose
      lineIsotopyLinearComparison.mapsTo_symm
      (fun u => lineIsotopyLinearComparison.H (1, u)) =
        (fun u => lineComparison.toHomeomorph u.val) :=
  lineIsotopyLinearComparison.comparison_precompose_one

/-- Pointwise form of the corrected endpoint law. -/
theorem line_comparison_precompose_one_apply (u : (Set.univ : Set LineTotal)) :
    lineIsotopyLinearComparison.comparison.precompose
      lineIsotopyLinearComparison.mapsTo_symm
      (fun u => lineIsotopyLinearComparison.H (1, u)) u = lineComparison.toHomeomorph u.val :=
  congrFun line_comparison_precompose_one u


/-- The identity as a smooth embedding of the real line. -/
@[expose] def realIdentity : SmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ ℝ ℝ :=
  SmoothEmbedding.ofContinuousLinearEquiv (ContinuousLinearEquiv.refl ℝ ℝ)

/-- Reflection as a smooth embedding of the real line. -/
@[expose] def realReflection : SmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ ℝ ℝ :=
  SmoothEmbedding.ofContinuousLinearEquiv (ContinuousLinearEquiv.neg ℝ)

/-- The identity has the identity chart derivative. -/
theorem fderiv_realIdentity :
    fderiv ℝ (chartAt ℝ (realIdentity 0) ∘ (realIdentity : ℝ → ℝ)) 0 =
      (ContinuousLinearEquiv.refl ℝ ℝ).toContinuousLinearMap := by
  simp [realIdentity, chartAt_self_eq]

/-- Reflection has the reflection chart derivative. -/
theorem fderiv_realReflection :
    fderiv ℝ (chartAt ℝ (realIdentity 0) ∘ (realReflection : ℝ → ℝ)) 0 =
      (ContinuousLinearEquiv.neg ℝ).toContinuousLinearMap := by
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, CompTriple.comp_eq,
    realReflection]
  rw [SmoothEmbedding.coe_ofContinuousLinearEquiv, ContinuousLinearEquiv.fderiv]

/-- The general point-core theorem also produces identity and reflection, with reflection as its
linear comparison. -/
theorem exists_realIsotopyLinearComparison_from_pointCore :
    ∃ I : TubularIsotopyLinearComparison (fun _ : PointBase => realIdentity 0) Set.univ
      (pointMap (realIdentity : ℝ → ℝ)) (pointMap (realReflection : ℝ → ℝ)),
      I.comparison = pointLinearComparison (ContinuousLinearEquiv.neg ℝ) := by
  obtain ⟨I, hI⟩ := exists_pointCore_tubularIsotopyLinearComparison realIdentity realReflection
    (by simp [realIdentity, realReflection]) (ContinuousLinearEquiv.refl ℝ ℝ)
    (ContinuousLinearEquiv.neg ℝ) fderiv_realIdentity fderiv_realReflection
  refine ⟨I, ?_⟩
  rw [hI]
  congr 1

end TauCeti.Examples.TubularUniqueness
