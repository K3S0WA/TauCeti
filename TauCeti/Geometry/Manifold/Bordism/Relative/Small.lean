/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Bordism.Relative.Group
import Mathlib.Topology.Instances.Shrink
import TauCeti.Geometry.Manifold.Boundary.Diffeomorph
import TauCeti.Geometry.Manifold.Diffeomorph.Small
import TauCeti.Geometry.Manifold.ModelWithCorners.Small
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-!
# The bordism groups of a pair are small and do not depend on the universe of the manifolds

The group `TauCeti.RelBordismGroup.{u} n X A` of a pair `(X, A)` with `X : Type v` is made from all
compact manifolds in `Type u`, so it lies in `Type (max (u + 1) v)`. It has a model in `Type v`, and
the groups made from the manifolds in two universes are isomorphic. This is the relative version of
`TauCeti.BordismGroup.small` and `TauCeti.BordismGroup.universeEquiv`.

## Main definitions

* `TauCeti.RelBordismGroup.universeEquiv`: the isomorphism between the bordism groups of a pair made
  from the manifolds in two universes. It sends the class of a relative cycle to that of any
  diffeomorphic copy.

## Main results

* `TauCeti.RelBordismGroup.small`: the bordism groups of `(X, A)`, for `X : Type v`, are small in
  `Type v`.
* `TauCeti.RelBordant.of_diffeomorph`: being relatively bordant does not depend on the universe.
-/

public section

noncomputable section

open Function Set
open scoped Manifold ContDiff

universe u u' u'' v w

namespace TauCeti

variable {n : ℕ} {X : Type v} [TopologicalSpace X] {A : Set X}
  {Y : Type w} [TopologicalSpace Y] {B : Set Y}

/-- Every relative cycle for `(X, A)` is diffeomorphic over `X` to one in any given universe. -/
theorem RelBordismCycle.exists_diffeomorph_comp_eq (s : RelBordismCycle.{u} n X A) :
    ∃ (t : RelBordismCycle.{u'} n X A) (φ : t.M ≃ₘ^∞⟮borderedModel n, borderedModel n⟯ s.M),
      s.f ∘ φ = t.f := by
  have : Small.{u'} s.M := ModelWithCorners.small_of_lindelof.{u'} (borderedModel n) s.M
  let e := (Shrink.homeomorph.{u'} s.M).symm
  let := e.pullbackChartedSpace (H := BorderedModelSpace n)
  have := e.pullback_isManifold (borderedModel n) ∞
  have := e.symm.compactSpace
  have := e.isEmbedding.t2Space
  refine ⟨{ M := Shrink.{u'} s.M
            f := s.f.comp ⟨e, e.continuous⟩
            mapsTo_boundary := fun x hx ↦ s.mapsTo_boundary ?_ },
    e.pullbackDiffeomorph (borderedModel n) ∞,
    congrArg (s.f ∘ ·) (e.coe_pullbackDiffeomorph (borderedModel n) ∞)⟩
  by_contra h
  rw [← ModelWithCorners.compl_interior, notMem_compl_iff] at h
  rw [← ModelWithCorners.compl_interior] at hx
  exact hx ((e.isInteriorPoint_iff (borderedModel n) x).1 h)

/-- **Being relatively bordant does not depend on the universe.** If `s` and `t` are relatively
bordant, and `s'` and `t'` are relative cycles, possibly in another universe, that are diffeomorphic
over `X` to `s` and `t`, then `s'` and `t'` are relatively bordant. -/
theorem RelBordant.of_diffeomorph {s t : RelBordismCycle.{u} n X A}
    {s' t' : RelBordismCycle.{u'} n X A} (h : RelBordant s t)
    (φ : s'.M ≃ₘ^∞⟮borderedModel n, borderedModel n⟯ s.M) (hφ : s.f ∘ φ = s'.f)
    (ψ : t'.M ≃ₘ^∞⟮borderedModel n, borderedModel n⟯ t.M) (hψ : t.f ∘ ψ = t'.f) :
    RelBordant s' t' := by
  obtain ⟨b⟩ := relBordant_iff.1 h
  have : Small.{u'} b.W := ModelWithCorners.small_of_lindelof.{u'} (𝓡∂ (n + 1)) b.W
  let e := (Shrink.homeomorph.{u'} b.W).symm
  let := e.pullbackChartedSpace (H := EuclideanHalfSpace (n + 1))
  have := e.pullback_isManifold (𝓡∂ (n + 1)) ∞
  have := e.symm.compactSpace
  have := e.isEmbedding.t2Space
  have := isManifold_boundary (n := n) (k := ∞) b.W
  have := isManifold_boundary (n := n) (k := ∞) (Shrink.{u'} b.W)
  let χ := e.pullbackDiffeomorph (𝓡∂ (n + 1)) ∞
  have hχ (z : ↥((𝓡∂ (n + 1)).boundary b.W)) : χ (χ.restrictBoundary.symm z) = z := by
    rw [← Diffeomorph.coe_restrictBoundary_apply, Diffeomorph.apply_symm_apply]
  exact RelBordism.relBordant
    { W := Shrink.{u'} b.W
      F := b.F.comp ⟨χ, χ.continuous⟩
      incl := χ.restrictBoundary.symm ∘ b.incl ∘ φ.sumCongr ψ
      isSmoothEmbedding_incl := by
        exact isSmoothEmbedding_diffeomorph_comp
          (isSmoothEmbedding_comp_diffeomorph (φ.sumCongr ψ) b.isSmoothEmbedding_incl)
          χ.restrictBoundary.symm
      F_inl := fun x ↦ (congrArg b.F (hχ (b.incl (.inl (φ x))))).trans
        ((b.F_inl _).trans (congrFun hφ x))
      F_inr := fun y ↦ (congrArg b.F (hχ (b.incl (.inr (ψ y))))).trans
        ((b.F_inr _).trans (congrFun hψ y))
      F_mem := fun z hz ↦ mem_of_eq_of_mem
        (congrArg b.F (Diffeomorph.coe_restrictBoundary_apply χ z).symm) <|
          b.F_mem (χ.restrictBoundary z) fun ⟨x, hx⟩ ↦ hz ⟨(φ.sumCongr ψ).symm x, by
            rw [comp_apply, comp_apply, Diffeomorph.apply_symm_apply, hx,
              Diffeomorph.symm_apply_apply]⟩ }

namespace RelBordismGroup

/-- **The bordism groups of a pair are small**, in the universe of the space. -/
instance small : Small.{v} (RelBordismGroup.{u} n X A) :=
  have : Small.{v} (Quotient (RelBordant.setoid.{u} n X A)) :=
    ModelWithCorners.small_quotient_of_diffeomorph (borderedModel n) ∞
      (fun s : RelBordismCycle.{u} n X A ↦ s.f) (RelBordant.setoid n X A) fun s t φ h ↦
        RelBordant.setoid_r_iff.2 (mk_eq_mk_iff.1 (mk_eq_mk_of_diffeomorph φ (congrFun h)))
  small_of_surjective
    (f := Quotient.lift mk fun _ _ h ↦ mk_eq_mk_iff.2 (RelBordant.setoid_r_iff.1 h))
    fun a ↦ by
      induction a with | _ s
      exact ⟨Quotient.mk _ s, rfl⟩

/-- The map on classes that replaces a relative cycle in the universe `u` by a diffeomorphic copy in
the universe `u'`. -/
private def copy : RelBordismGroup.{u} n X A → RelBordismGroup.{u'} n X A :=
  lift (fun s ↦ mk s.exists_diffeomorph_comp_eq.choose) fun s t h ↦ by
    obtain ⟨φ, hφ⟩ := s.exists_diffeomorph_comp_eq.choose_spec
    obtain ⟨ψ, hψ⟩ := t.exists_diffeomorph_comp_eq.choose_spec
    exact mk_eq_mk_iff.2 (h.of_diffeomorph φ hφ ψ hψ)

private theorem copy_mk {s : RelBordismCycle.{u} n X A} {t : RelBordismCycle.{u'} n X A}
    (φ : t.M ≃ₘ^∞⟮borderedModel n, borderedModel n⟯ s.M) (hφ : s.f ∘ φ = t.f) :
    copy (mk s) = mk t := by
  obtain ⟨ψ, hψ⟩ := (s.exists_diffeomorph_comp_eq.{u, u'}).choose_spec
  rw [copy, lift_mk]
  exact mk_eq_mk_iff.2 ((mk_eq_mk_iff.1 rfl : RelBordant s s).of_diffeomorph ψ hψ φ hφ)

private theorem copy_copy (a : RelBordismGroup.{u} n X A) :
    copy.{u', u''} (copy.{u, u'} a) = copy.{u, u''} a := by
  induction a with | _ s
  obtain ⟨t, φ, hφ⟩ := s.exists_diffeomorph_comp_eq.{u, u'}
  obtain ⟨r, ψ, hψ⟩ := t.exists_diffeomorph_comp_eq.{u', u''}
  rw [copy_mk φ hφ, copy_mk ψ hψ, copy_mk (ψ.trans φ)]
  rw [Diffeomorph.coe_trans, ← comp_assoc, hφ, hψ]

private theorem copy_self (a : RelBordismGroup.{u} n X A) : copy.{u, u} a = a := by
  induction a with | _ s
  exact copy_mk (.refl _ _ _) rfl

private theorem copy_add (a b : RelBordismGroup.{u} n X A) :
    copy.{u, u'} (a + b) = copy a + copy b := by
  induction a with | _ s
  induction b with | _ t
  obtain ⟨s', φ, hφ⟩ := s.exists_diffeomorph_comp_eq.{u, u'}
  obtain ⟨t', ψ, hψ⟩ := t.exists_diffeomorph_comp_eq.{u, u'}
  rw [copy_mk φ hφ, copy_mk ψ hψ, ← mk_sum, ← mk_sum]
  exact copy_mk (φ.sumCongr ψ) <| funext <| Sum.rec (congrFun hφ) (congrFun hψ)

variable (n A) in
/-- **Independence of the universe.** The bordism groups of `(X, A)` made from the manifolds in
`Type u` and in `Type u'` are isomorphic. The class of a relative cycle corresponds to that of any
relative cycle in the other universe that is diffeomorphic to it over `X`: see
`universeEquiv_mk`. -/
def universeEquiv : RelBordismGroup.{u} n X A ≃+ RelBordismGroup.{u'} n X A where
  toFun := copy
  invFun := copy
  left_inv a := (copy_copy a).trans (copy_self a)
  right_inv a := (copy_copy a).trans (copy_self a)
  map_add' := copy_add

/-- The class of a relative cycle `s` corresponds to that of any relative cycle in the other
universe that is diffeomorphic to `s` over `X`. -/
theorem universeEquiv_mk {s : RelBordismCycle.{u} n X A} {t : RelBordismCycle.{u'} n X A}
    (φ : t.M ≃ₘ^∞⟮borderedModel n, borderedModel n⟯ s.M) (hφ : s.f ∘ φ = t.f) :
    universeEquiv n A (mk s) = mk t :=
  copy_mk φ hφ

/-- The comparison of a universe with itself is the identity. -/
@[simp] theorem universeEquiv_self (a : RelBordismGroup.{u} n X A) :
    universeEquiv.{u, u} n A a = a := copy_self a

/-- The comparisons of two universes in the two directions are inverse to each other. -/
@[simp] theorem universeEquiv_symm :
    (universeEquiv.{u, u'} n A).symm = universeEquiv.{u', u} n A := (rfl)

/-- The comparisons between three universes are compatible. -/
@[simp] theorem universeEquiv_universeEquiv (a : RelBordismGroup.{u} n X A) :
    universeEquiv.{u', u''} n A (universeEquiv.{u, u'} n A a) = universeEquiv.{u, u''} n A a :=
  copy_copy a

/-- The comparison of universes is natural in the pair. -/
theorem map_universeEquiv (g : C(X, Y)) (hg : MapsTo g A B) (a : RelBordismGroup.{u} n X A) :
    map g hg (universeEquiv.{u, u'} n A a) = universeEquiv n B (map g hg a) := by
  induction a with | _ s
  obtain ⟨t, φ, hφ⟩ := s.exists_diffeomorph_comp_eq.{u, u'}
  rw [universeEquiv_mk φ hφ, map_mk, map_mk]
  exact (universeEquiv_mk (s := s.map g hg) (t := t.map g hg) φ (congrArg (g ∘ ·) hφ)).symm

end RelBordismGroup

end TauCeti
