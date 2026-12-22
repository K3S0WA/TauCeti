/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.TubularNeighborhood.Uniqueness
public import TauCeti.Geometry.Manifold.SmoothIsotopy.DiscTheorem
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
public import TauCeti.Topology.VectorBundle.Smul
public import Mathlib.Topology.VectorBundle.Constructions

/-!
# Tubular uniqueness over a point

Two smooth embeddings of a finite-dimensional normed space into a manifold of the same dimension,
with invertible chart derivatives at their common centre, admit a tubular isotopy after the
explicit linear comparison `Φ = (Dg)⁻¹ Df`.  The derivative of `g ∘ Φ` at the centre is `Df`, so
the disc theorem supplies the isotopy without imposing any orientation condition on `Φ`.

This is the one-point-core case of tubular uniqueness.  The general vector-bundle case is not
asserted here.
-/

public section

noncomputable section

open Set Function Topology Bundle Manifold
open scoped ContDiff Manifold

namespace TauCeti

/-- The one-point base used for point-core tubular neighbourhoods. -/
abbrev PointBase := PUnit.{1}

/-- A constant fibre family over the one-point base. -/
abbrev PointFiber (E : Type*) := Bundle.Trivial PointBase E

/-- The total space of a constant fibre family over the one-point base. -/
abbrev PointTotal (E : Type*) := TotalSpace E (PointFiber E)

/-- The whole point-core total space as a tubular domain. -/
abbrev PointDomain (E : Type*) := {x : PointTotal E // x ∈ (Set.univ : Set (PointTotal E))}

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- The product-model homeomorphism from a point-core total space to its fibre. -/
@[expose] def pointTotalHomeomorph : PointTotal E ≃ₜ E :=
  (Bundle.Trivial.homeomorphProd PointBase E).trans (Homeomorph.punitProd E)

omit [NormedSpace ℝ E] in
@[simp] theorem pointTotalHomeomorph_apply (p : PointTotal E) :
    pointTotalHomeomorph p = p.snd := by
  simp [pointTotalHomeomorph]

/-- The whole total space, viewed as a subtype, identified with the fibre. -/
@[expose] def pointDomainHomeomorph : PointDomain E ≃ₜ E :=
  (Homeomorph.Set.univ _).trans (pointTotalHomeomorph)

omit [NormedSpace ℝ E] in
@[simp] theorem pointDomainHomeomorph_apply (u : PointDomain E) :
    pointDomainHomeomorph u = u.val.snd := by
  simp [pointDomainHomeomorph]

/-- Read a map on the fibre through the whole point-core tubular domain. -/
@[expose] def pointMap (k : E → M) : PointDomain E → M :=
  k ∘ pointDomainHomeomorph

/-- Conjugate a linear equivalence of the fibre to a homeomorphism of the point-core total space. -/
@[expose] def pointTotalLinearHomeomorph (Φ : E ≃L[ℝ] E) : PointTotal E ≃ₜ PointTotal E :=
  (pointTotalHomeomorph (E := E)).trans
    (Φ.toHomeomorph.trans (pointTotalHomeomorph (E := E)).symm)

/-- A continuous linear equivalence as explicit comparison data on a point-core total space. -/
@[expose] def pointLinearComparison (Φ : E ≃L[ℝ] E) :
    FiberwiseLinearHomeomorph E (PointFiber E) where
  toHomeomorph := pointTotalLinearHomeomorph Φ
  linear _ := Φ.toLinearEquiv
  apply_eq p := by
    apply (pointTotalHomeomorph (E := E)).injective
    simp [pointTotalLinearHomeomorph]

@[simp] theorem pointLinearComparison_apply (Φ : E ≃L[ℝ] E) (p : PointTotal E) :
    (pointLinearComparison Φ).toHomeomorph p =
      TotalSpace.mk' E p.proj (Φ p.snd) := by
  exact (pointLinearComparison Φ).apply_eq p

omit [ChartedSpace E M] in
/-- An open embedding of the fibre with centre `p` is a whole-bundle tubular neighbourhood. -/
theorem isTubularNeighborhood_pointCore {p : M} {k : E → M} (hk : IsOpenEmbedding k)
    (hk0 : k 0 = p) : IsTubularNeighborhood (fun _ : PointBase => p) Set.univ (pointMap k) where
  isOpen := isOpen_univ
  zero_mem _ := mem_univ _
  fiberwise_starConvex _ := by
    simpa using starConvex_univ (𝕜 := ℝ) (0 : E)
  isOpenEmbedding := hk.comp pointDomainHomeomorph.isOpenEmbedding
  isEmbedding_f := IsEmbedding.of_subsingleton _
  map_zeroSection x := by
    change k (pointDomainHomeomorph ⟨zeroSection E (PointFiber E) x, mem_univ _⟩) = p
    have hz : pointDomainHomeomorph ⟨zeroSection E (PointFiber E) x, mem_univ _⟩ = 0 := by
      simp [zeroSection]
    rw [hz, hk0]
  continuous_radial :=
    (continuous_subtypeVal.comp continuous_fst).smul_totalSpace
      (continuous_subtypeVal.comp continuous_snd)

variable [FiniteDimensional ℝ E]

/-- Invariance of domain makes every smooth-isotopy slice an open embedding. -/
theorem isOpenEmbedding_pointSlice {f₀ f₁ : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, E), M⟯}
    (G : SmoothIsotopy f₀ f₁) (t : unitInterval) : IsOpenEmbedding (fun x => G (t, x)) :=
  Continuous.isOpenEmbedding_of_injective (E := E) (F := E) (M := E) (N := M)
    (G.contMDiff.continuous.comp (continuous_const.prodMk continuous_id))
    (G.isSmoothEmbedding t).isEmbedding.injective rfl

/-- Transport a smooth isotopy on the fibre to the whole point-core tubular domain. -/
@[expose] def pointIsotopy {f₀ f₁ : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, E), M⟯}
    (G : SmoothIsotopy f₀ f₁) : unitInterval × PointDomain E → M :=
  fun q => G (q.1, pointDomainHomeomorph q.2)

/-- A smooth isotopy fixing the centre is an isotopy through genuine tubular neighbourhoods. -/
theorem isTubularIsotopy_pointIsotopy {p : M} {f₀ f₁ : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, E), M⟯}
    (G : SmoothIsotopy f₀ f₁) (hG : ∀ t, G (t, 0) = p) :
    IsTubularIsotopy (fun _ : PointBase => p) Set.univ (pointIsotopy G) where
  continuous := G.contMDiff.continuous.comp
    (continuous_fst.prodMk (pointDomainHomeomorph.continuous.comp continuous_snd))
  slice t := isTubularNeighborhood_pointCore (isOpenEmbedding_pointSlice G t) (hG t)

variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **Point-core tubular uniqueness with an explicit linear endpoint comparison.** -/
theorem exists_pointCore_tubularIsotopyLinearComparison
    (f g : SmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ E M) (hcentre : f 0 = g 0)
    (Df Dg : E ≃L[ℝ] E)
    (hf : fderiv ℝ (chartAt E (f 0) ∘ (f : E → M)) 0 = Df.toContinuousLinearMap)
    (hg : fderiv ℝ (chartAt E (f 0) ∘ (g : E → M)) 0 = Dg.toContinuousLinearMap) :
    ∃ I : TubularIsotopyLinearComparison (fun _ : PointBase => f 0) Set.univ
      (pointMap (f : E → M)) (pointMap (g : E → M)),
      I.comparison = pointLinearComparison (Df.trans Dg.symm) := by
  let Φ := Df.trans Dg.symm
  let gΦ := g.compDiffeomorph Φ.toDiffeomorph
  have hgdiff : DifferentiableAt ℝ (chartAt E (f 0) ∘ (g : E → M)) 0 := by
    rw [hcentre]
    exact (g.contMDiff.mdifferentiableAt (by simp)).differentiableAt_chartAt_comp
  have hgΦderiv : fderiv ℝ (chartAt E (f 0) ∘ (gΦ : E → M)) 0 =
      Df.toContinuousLinearMap := by
    rw [show (gΦ : E → M) = (g : E → M) ∘ Φ from
      SmoothEmbedding.coe_compDiffeomorph g Φ.toDiffeomorph]
    change fderiv ℝ ((chartAt E (f 0) ∘ (g : E → M)) ∘ Φ) 0 = Df.toContinuousLinearMap
    rw [fderiv_comp 0 (by simpa using hgdiff) Φ.differentiableAt, Φ.map_zero, hg, Φ.fderiv]
    ext x
    simp [Φ]
  have hdet : 0 < (fderiv ℝ (chartAt E (f 0) ∘ (f : E → M)) 0).det *
      (fderiv ℝ (chartAt E (f 0) ∘ (gΦ : E → M)) 0).det := by
    rw [hf, hgΦderiv]
    exact mul_self_pos.mpr Df.toLinearEquiv.isUnit_det'.ne_zero
  have hgΦ0 : gΦ 0 = g 0 := by simp [gΦ]
  obtain ⟨G, hG⟩ := f.exists_smoothIsotopy_of_det_chartAt_mul_pos gΦ
    (by rw [hgΦ0, hcentre]) hdet
  let I : TubularIsotopyLinearComparison (fun _ : PointBase => f 0) Set.univ
      (pointMap (f : E → M)) (pointMap (g : E → M)) :=
    { H := pointIsotopy G
      isTubularIsotopy := isTubularIsotopy_pointIsotopy G hG
      comparison := pointLinearComparison Φ
      mapsTo _ _ := mem_univ _
      mapsTo_symm _ _ := mem_univ _
      endpoint_zero u := G.apply_zero (pointDomainHomeomorph u)
      endpoint_one u := by
        change G (1, pointDomainHomeomorph u) =
          g (pointDomainHomeomorph ((pointLinearComparison Φ).restrict (fun _ _ => mem_univ _) u))
        have hΦ : pointDomainHomeomorph
            ((pointLinearComparison Φ).restrict (fun _ _ => mem_univ _) u) =
            Φ (pointDomainHomeomorph u) := by
          change pointTotalHomeomorph ((pointLinearComparison Φ).toHomeomorph u.val) =
            Φ u.val.snd
          rw [(pointLinearComparison Φ).apply_eq]
          rfl
        rw [G.apply_one, hΦ]
        exact SmoothEmbedding.compDiffeomorph_apply g Φ.toDiffeomorph (pointDomainHomeomorph u) }
  exact ⟨I, rfl⟩

end TauCeti
