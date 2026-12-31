/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import TauCeti.Geometry.Manifold.Bordism.Relative.Group
import TauCeti.Geometry.Manifold.Bordism.Relative.Boundary
import TauCeti.Geometry.Manifold.Boundary.Diffeomorph

/-!
# The exact bordism sequence of a pair

For any subset `A` of a space `X` the sequence of unoriented bordism groups

`⋯ → 𝔑ₙ₊₁(X) → 𝔑ₙ₊₁(X, A) → 𝔑ₙ(A) → 𝔑ₙ(X) → 𝔑ₙ(X, A) → ⋯ → 𝔑₀(X, A) → 0`

is exact, and it is natural for maps of pairs. No condition on the inclusion of `A` is needed.

## Main definitions

* `TauCeti.RelBordismGroup.boundary`: the boundary homomorphism, which takes the class of a relative
  cycle to the class of its boundary.
* `TauCeti.RelBordismGroup.emptyEquiv`: the bordism groups of `(X, ∅)` are those of `X`.

## Main results

* `TauCeti.RelBordismGroup.boundary_map`: the boundary homomorphism is natural. The naturality of
  the other two homomorphisms is `TauCeti.BordismGroup.map_comp` and
  `TauCeti.RelBordismGroup.map_ofAbsolute`.
* `TauCeti.RelBordismGroup.exact_map_ofAbsolute`,
  `TauCeti.RelBordismGroup.exact_ofAbsolute_boundary`,
  `TauCeti.RelBordismGroup.exact_boundary_map`: exactness at `𝔑ₙ(X)`, `𝔑ₙ₊₁(X, A)` and `𝔑ₙ(A)`.
* `TauCeti.RelBordismGroup.ofAbsolute_surjective`: the end of the sequence.

## References

* P. E. Conner, E. E. Floyd, *Differentiable Periodic Maps*, Springer (1964), Chapter I,
  (5.6), pp. 12–13, for the oriented version and §8, p. 18, for unoriented bordism.
-/

public section

noncomputable section

open Function Set Topology
open scoped Manifold ContDiff

universe u v w

namespace TauCeti

variable {n : ℕ} {X : Type v} [TopologicalSpace X] {A : Set X}
  {Y : Type w} [TopologicalSpace Y] {B : Set Y}

/-- The boundary of a disjoint union has the sum of the classes of the boundaries. -/
private theorem mk_boundary_sum (s t : RelBordismCycle.{u} (n + 1) X A) :
    BordismGroup.mk (s.sum t).boundary = .mk s.boundary + .mk t.boundary := by
  rw [← BordismGroup.mk_sum]
  refine (BordismGroup.mk_eq_mk_of_diffeomorph (s := s.boundary.sum t.boundary)
    (t := (s.sum t).boundary) (boundarySumDiffeomorph (n := n) (k := ∞) s.M t.M) ?_).symm
  rintro (x | x)
  · exact Subtype.ext (congrArg (Sum.elim s.f t.f) (coe_boundarySumDiffeomorph_inl x))
  · exact Subtype.ext (congrArg (Sum.elim s.f t.f) (coe_boundarySumDiffeomorph_inr x))

/-- The boundaries of relatively bordant relative cycles for `(X, A)` are bordant over `A`. -/
theorem RelBordant.boundary {s t : RelBordismCycle.{u} (n + 1) X A}
    (h : RelBordant s t) : Bordant s.boundary t.boundary := by
  obtain ⟨b⟩ := relBordant_iff.1 h
  have h0 : BordismGroup.mk (s.sum t).boundary = 0 := by
    rw [← BordismGroup.mk_empty, BordismGroup.mk_eq_mk_iff]
    exact b.toEmpty.bordant_boundary_empty
  rw [mk_boundary_sum, add_eq_zero_iff_eq_neg, BordismGroup.neg_eq] at h0
  exact BordismGroup.mk_eq_mk_iff.1 h0

namespace RelBordismGroup

/-- The **boundary homomorphism** from the bordism group of `(X, A)` to that of `A`, in one
dimension less. The class of a relative cycle goes to the class of its boundary. -/
def boundary : RelBordismGroup.{u} (n + 1) X A →+ BordismGroup.{u} n A :=
  AddMonoidHom.mk' (lift (fun s ↦ .mk s.boundary) fun _ _ h ↦
    BordismGroup.mk_eq_mk_iff.2 h.boundary) fun a b ↦ by
    induction a with | _ s
    induction b with | _ t
    rw [← mk_sum, lift_mk, lift_mk, lift_mk, mk_boundary_sum]

/-- The boundary homomorphism sends the class of a relative cycle to the class of its boundary. -/
@[simp] theorem boundary_mk (s : RelBordismCycle.{u} (n + 1) X A) :
    boundary (mk s) = .mk s.boundary := lift_mk _ _ s

/-- **The boundary homomorphism is natural** for maps of pairs. -/
theorem boundary_map (g : C(X, Y)) (hg : MapsTo g A B) (a : RelBordismGroup.{u} (n + 1) X A) :
    boundary (map g hg a) =
      BordismGroup.map ⟨hg.restrict g A B, g.continuous.restrict hg⟩ (boundary a) := by
  induction a with | _ s
  simp

/-! ### Exactness -/

/-- **Exactness at the bordism group of `X`.** A closed manifold over `X` is a relative boundary for
`(X, A)` exactly when it is bordant to a closed manifold over `A`. -/
theorem exact_map_ofAbsolute :
    Exact (BordismGroup.map.{u} (n := n) (.subtypeVal A)) (ofAbsolute n A) := by
  refine fun a ↦ ⟨fun h ↦ ?_, ?_⟩
  · induction a with | _ s
    rw [ofAbsolute_mk, mk_eq_zero_iff] at h
    obtain ⟨t, ht⟩ := h.elim fun b ↦ b.exists_bordant_map
    exact ⟨.mk t, (BordismGroup.map_mk _ _).trans (BordismGroup.mk_eq_mk_iff.2 ht).symm⟩
  · rintro ⟨b, rfl⟩
    exact ofAbsolute_map_subtypeVal b

/-- **Exactness at the bordism group of `(X, A)`.** A relative cycle is relatively bordant to a
closed manifold over `X` exactly when its boundary is null-bordant over `A`. -/
theorem exact_ofAbsolute_boundary :
    Exact (ofAbsolute.{u} (n + 1) A) (boundary (n := n)) := by
  refine fun a ↦ ⟨fun h ↦ ?_, ?_⟩
  · induction a with | _ s
    rw [boundary_mk, ← BordismGroup.mk_empty, BordismGroup.mk_eq_mk_iff] at h
    obtain ⟨q, hq⟩ := s.exists_relBordant_ofBordismCycle h
    exact ⟨.mk q, (ofAbsolute_mk q).trans (mk_eq_mk_iff.2 hq).symm⟩
  · rintro ⟨b, rfl⟩
    induction b with | _ s
    rw [ofAbsolute_mk, boundary_mk, BordismGroup.mk_eq_zero_of_isEmpty]

/-- **Exactness at the bordism group of `A`.** A closed manifold over `A` is null-bordant over `X`
exactly when it is bordant to the boundary of a relative cycle for `(X, A)`. -/
theorem exact_boundary_map :
    Exact (boundary.{u} (n := n) (A := A)) (BordismGroup.map (.subtypeVal A)) := by
  refine fun a ↦ ⟨fun h ↦ ?_, ?_⟩
  · induction a with | _ s
    rw [BordismGroup.map_mk, BordismGroup.mk_eq_zero_iff] at h
    obtain ⟨W, _, _, _, _, _, F, φ, hF⟩ := h
    let r : RelBordismCycle.{u} (n + 1) X A :=
      { M := W
        f := F
        mapsTo_boundary := fun x hx ↦ by
          obtain ⟨y, hy⟩ := φ.surjective ⟨x, hx⟩
          exact mem_of_eq_of_mem ((congrArg (fun z ↦ F z.val) hy).symm.trans (hF y))
            (s.f y).property }
    exact ⟨mk r, (boundary_mk r).trans
      (BordismGroup.mk_eq_mk_of_diffeomorph (t := r.boundary) φ fun x ↦ Subtype.ext (hF x)).symm⟩
  · rintro ⟨b, rfl⟩
    induction b with | _ r
    rw [boundary_mk, BordismGroup.map_mk, BordismGroup.mk_eq_zero_iff]
    exact ⟨r.M, _, _, inferInstance, inferInstance, inferInstance, r.f, .refl _ _ _, fun _ ↦ rfl⟩

/-- **The end of the sequence.** Every class in dimension zero comes from a closed manifold. -/
theorem ofAbsolute_surjective : Surjective (ofAbsolute.{u} 0 A) := by
  intro a
  induction a with | _ s
  let t : BordismCycle.{u} 0 X := { M := s.M, f := s.f, hf := s.f.continuous, t2Space := s.t2Space }
  exact ⟨.mk t, (ofAbsolute_mk t).trans <| mk_eq_mk_of_diffeomorph
    (RelBordismCycle.ofBordismCycleDiffeomorph A t)
    fun x ↦ (RelBordismCycle.ofBordismCycle_f_apply A t x).symm⟩

/-! ### The empty subset -/

variable (n X) in
/-- The bordism groups of the pair `(X, ∅)` are the bordism groups of `X`. -/
def emptyEquiv : BordismGroup.{u} n X ≃+ RelBordismGroup.{u} n X ∅ :=
  .ofBijective (ofAbsolute n ∅) <| by
    have (m : ℕ) : Subsingleton (BordismGroup.{u} m (∅ : Set X)) :=
      subsingleton_of_forall_eq 0 <| BordismGroup.ind fun s ↦
        have : IsEmpty s.M := ⟨fun x ↦ (s.f x).property⟩
        BordismGroup.mk_eq_zero_of_isEmpty s
    refine ⟨(injective_iff_map_eq_zero _).2 fun a ha ↦ ?_, ?_⟩
    · obtain ⟨b, rfl⟩ := (exact_map_ofAbsolute a).1 ha
      rw [Subsingleton.elim b 0, map_zero]
    · cases n with
      | zero => exact ofAbsolute_surjective
      | succ n => exact fun a ↦ (exact_ofAbsolute_boundary a).1 (Subsingleton.elim _ _)

/-- The isomorphism regards a closed manifold as a relative cycle. -/
@[simp] theorem emptyEquiv_apply (a : BordismGroup.{u} n X) :
    emptyEquiv n X a = ofAbsolute n ∅ a := (rfl)

end RelBordismGroup

end TauCeti
