/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Bordism.Group.Basic
import Mathlib.Topology.Instances.Shrink
import TauCeti.Geometry.Manifold.Bordism.Small
import TauCeti.Geometry.Manifold.Boundary.Diffeomorph
import TauCeti.Geometry.Manifold.Diffeomorph.Small
import TauCeti.Geometry.Manifold.ModelWithCorners.Small
import TauCeti.Geometry.Manifold.PullbackGroupoid

/-!
# The bordism groups are small and do not depend on the universe of the manifolds

The group `TauCeti.BordismGroup.{u} n X` of a space `X : Type v` is made from all manifolds in
`Type u`, so it lies in `Type (max (u + 1) v)`. It has a model in `Type v`, and the groups made from
the manifolds in two universes are isomorphic: compact manifolds, with or without boundary, have
diffeomorphic copies in every universe.

## Main definitions

* `TauCeti.BordismGroup.universeEquiv`: the isomorphism between the bordism groups made from the
  manifolds in two universes. It sends the class of a cycle to that of any diffeomorphic copy.

## Main results

* `TauCeti.BordismGroup.small`: the bordism groups of `X : Type v` are small in `Type v`.
* `TauCeti.Bordant.of_diffeomorph`: being bordant does not depend on the universe.
-/

public section

noncomputable section

open Function
open scoped Manifold ContDiff

universe u u' u'' v w

namespace TauCeti

variable {n : ℕ} {X : Type v} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y]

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

namespace BordismGroup

/-- **The bordism groups are small**, in the universe of `X`. -/
instance small : Small.{v} (BordismGroup.{u} n X) :=
  have : Small.{v} (Quotient (Bordant.setoid.{u} n X)) :=
    ModelWithCorners.small_quotient_of_diffeomorph (𝓡 n) ∞ (fun s : BordismCycle.{u} n X ↦ s.f)
      (Bordant.setoid n X) fun _ _ φ h ↦
        Bordant.setoid_r_iff.2 (Bordism.ofDiffeomorph φ (congrFun h)).bordant
  small_of_surjective
    (f := Quotient.lift mk fun _ _ h ↦ mk_eq_mk_iff.2 (Bordant.setoid_r_iff.1 h))
    fun a ↦ by
      induction a with | _ s
      exact ⟨Quotient.mk _ s, rfl⟩

/-- The map on bordism classes that replaces a cycle in the universe `u` by a diffeomorphic copy in
the universe `u'`. -/
private def copy : BordismGroup.{u} n X → BordismGroup.{u'} n X :=
  lift (fun s ↦ mk s.exists_diffeomorph_comp_eq.choose) fun s t h ↦ by
    obtain ⟨φ, hφ⟩ := s.exists_diffeomorph_comp_eq.choose_spec
    obtain ⟨ψ, hψ⟩ := t.exists_diffeomorph_comp_eq.choose_spec
    exact mk_eq_mk_iff.2 (h.of_diffeomorph φ hφ ψ hψ)

private theorem copy_mk {s : BordismCycle.{u} n X} {t : BordismCycle.{u'} n X}
    (φ : t.M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ s.M) (hφ : s.f ∘ φ = t.f) : copy (mk s) = mk t := by
  obtain ⟨ψ, hψ⟩ := (s.exists_diffeomorph_comp_eq.{u, u'}).choose_spec
  rw [copy, lift_mk]
  exact mk_eq_mk_iff.2 ((Bordant.refl s).of_diffeomorph ψ hψ φ hφ)

private theorem copy_copy (a : BordismGroup.{u} n X) :
    copy.{u', u''} (copy.{u, u'} a) = copy.{u, u''} a := by
  induction a with | _ s
  obtain ⟨t, φ, hφ⟩ := s.exists_diffeomorph_comp_eq.{u, u'}
  obtain ⟨r, ψ, hψ⟩ := t.exists_diffeomorph_comp_eq.{u', u''}
  rw [copy_mk φ hφ, copy_mk ψ hψ, copy_mk (ψ.trans φ)]
  rw [Diffeomorph.coe_trans, ← comp_assoc, hφ, hψ]

private theorem copy_self (a : BordismGroup.{u} n X) : copy.{u, u} a = a := by
  induction a with | _ s
  exact copy_mk (.refl _ _ _) rfl

private theorem copy_add (a b : BordismGroup.{u} n X) :
    copy.{u, u'} (a + b) = copy a + copy b := by
  induction a with | _ s
  induction b with | _ t
  obtain ⟨s', φ, hφ⟩ := s.exists_diffeomorph_comp_eq.{u, u'}
  obtain ⟨t', ψ, hψ⟩ := t.exists_diffeomorph_comp_eq.{u, u'}
  rw [copy_mk φ hφ, copy_mk ψ hψ, ← mk_sum, ← mk_sum]
  exact copy_mk (φ.sumCongr ψ) <| funext <| Sum.rec (congrFun hφ) (congrFun hψ)

variable (n X) in
/-- **Independence of the universe.** The bordism groups of `X` made from the manifolds in `Type u`
and in `Type u'` are isomorphic. The class of a cycle corresponds to that of any cycle in the other
universe that is diffeomorphic to it over `X`: see `universeEquiv_mk`. -/
def universeEquiv : BordismGroup.{u} n X ≃+ BordismGroup.{u'} n X where
  toFun := copy
  invFun := copy
  left_inv a := (copy_copy a).trans (copy_self a)
  right_inv a := (copy_copy a).trans (copy_self a)
  map_add' := copy_add

/-- The class of a cycle `s` corresponds to that of any cycle in the other universe that is
diffeomorphic to `s` over `X`. -/
theorem universeEquiv_mk {s : BordismCycle.{u} n X} {t : BordismCycle.{u'} n X}
    (φ : t.M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ s.M) (hφ : s.f ∘ φ = t.f) : universeEquiv n X (mk s) = mk t :=
  copy_mk φ hφ

/-- The comparison of a universe with itself is the identity. -/
@[simp] theorem universeEquiv_self (a : BordismGroup.{u} n X) : universeEquiv.{u, u} n X a = a :=
  copy_self a

/-- The comparisons of two universes in the two directions are inverse to each other. -/
@[simp] theorem universeEquiv_symm :
    (universeEquiv.{u, u'} n X).symm = universeEquiv.{u', u} n X := (rfl)

/-- The comparisons between three universes are compatible. -/
@[simp] theorem universeEquiv_universeEquiv (a : BordismGroup.{u} n X) :
    universeEquiv.{u', u''} n X (universeEquiv.{u, u'} n X a) = universeEquiv.{u, u''} n X a :=
  copy_copy a

/-- The comparison of universes is natural in the space. -/
theorem map_universeEquiv (g : C(X, Y)) (a : BordismGroup.{u} n X) :
    map g (universeEquiv.{u, u'} n X a) = universeEquiv n Y (map g a) := by
  induction a with | _ s
  obtain ⟨t, φ, hφ⟩ := s.exists_diffeomorph_comp_eq.{u, u'}
  rw [universeEquiv_mk φ hφ, map_mk, map_mk]
  exact (universeEquiv_mk (s := s.map g) (t := t.map g) φ (congrArg (g ∘ ·) hφ)).symm

end BordismGroup

end TauCeti
