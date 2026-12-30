/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Bordism.Trans
import Mathlib.Topology.Instances.Shrink
import TauCeti.Geometry.Manifold.Bordism.Small
import TauCeti.Geometry.Manifold.Boundary.Diffeomorph
import TauCeti.Geometry.Manifold.ModelWithCorners.Small
import TauCeti.Geometry.Manifold.PullbackGroupoid

/-!
# Bordant cycles in different universes

A cycle over `X` consists of a closed manifold in some universe and a map to `X`. It has a
diffeomorphic copy over `X` in every universe (`TauCeti.BordismCycle.exists_diffeomorph_comp_eq`),
and two cycles are bordant if and only if copies of them are
(`TauCeti.Bordant.of_diffeomorph`, applied in both directions).
-/

public section

noncomputable section

open scoped Manifold ContDiff

universe u u' v

namespace TauCeti

variable {n : ℕ} {X : Type v} [TopologicalSpace X]

/-- Every cycle over `X` is diffeomorphic over `X` to one in any given universe. -/
theorem BordismCycle.exists_diffeomorph_comp_eq (s : BordismCycle.{u} n X) :
    ∃ (t : BordismCycle.{u'} n X) (φ : t.M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ s.M), s.f ∘ φ = t.f := by
  obtain ⟨t, φ, h⟩ := s.toSingularManifold.exists_diffeomorph_comp_eq
  exact ⟨{ toSingularManifold := t, t2Space := φ.toHomeomorph.isEmbedding.t2Space }, φ, h⟩

/-- **Being bordant does not depend on the universe.** If `s` and `t` are bordant, and `s'` and `t'`
are cycles, possibly in another universe, that are diffeomorphic over `X` to `s` and `t`, then `s'`
and `t'` are bordant. -/
theorem Bordant.of_diffeomorph {s t : BordismCycle.{u} n X} {s' t' : BordismCycle.{u'} n X}
    (h : Bordant s t) (φ : s'.M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ s.M) (hφ : s.f ∘ φ = s'.f)
    (ψ : t'.M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ t.M) (hψ : t.f ∘ ψ = t'.f) : Bordant s' t' := by
  obtain ⟨B⟩ := bordant_iff.1 h
  have : Small.{u'} B.W := ModelWithCorners.small_of_lindelof.{u'} (𝓡∂ (n + 1)) B.W
  let e := (Shrink.homeomorph.{u'} B.W).symm
  let := e.pullbackChartedSpace (H := EuclideanHalfSpace (n + 1))
  have := e.pullback_isManifold (𝓡∂ (n + 1)) ∞
  have := e.symm.compactSpace
  have := e.isEmbedding.t2Space
  let χ := e.pullbackDiffeomorph (𝓡∂ (n + 1)) ∞
  have hχ (z) :
      χ (χ.restrictBoundary.symm (B.boundaryDiffeomorph z)) = B.boundaryDiffeomorph z := by
    rw [← Diffeomorph.coe_restrictBoundary_apply, Diffeomorph.apply_symm_apply]
  exact Bordism.bordant
    { W := Shrink.{u'} B.W
      F := B.F.comp ⟨χ, χ.continuous⟩
      boundaryDiffeomorph := (φ.sumCongr ψ).trans
        (B.boundaryDiffeomorph.trans χ.restrictBoundary.symm)
      F_inl := fun x ↦ (congrArg B.F (hχ (.inl (φ x)))).trans
        ((B.F_inl _).trans (congrFun hφ x))
      F_inr := fun y ↦ (congrArg B.F (hχ (.inr (ψ y)))).trans
        ((B.F_inr _).trans (congrFun hψ y)) }

end TauCeti
