/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Bordism.Group.Zero
public import TauCeti.Geometry.Manifold.Bordism.Relative.Exact
import TauCeti.Topology.PathComponent

/-!
# Unoriented bordism groups of pairs in dimension zero

The zeroth unoriented bordism group of a pair `(X, A)` is the quotient of that of `X` by the image
of that of `A`. So it is the free `ℤ/2`-module on the path components of `X` that do not meet `A`.

## Main definitions

* `TauCeti.RelBordismGroup.zeroEquiv`: the isomorphism of the zeroth bordism group of `(X, A)` with
  the free `ℤ/2`-module on the path components of `X` that do not meet `A`.

## Main results

* `TauCeti.RelBordismGroup.zeroEquiv_ofAbsolute`: a class of `X` goes to its components at the path
  components that do not meet `A`.
* `TauCeti.RelBordismGroup.subsingleton_zero_iff`: the group is trivial exactly when `A` meets every
  path component.

## References

* P. E. Conner, E. E. Floyd, *Differentiable Periodic Maps*, Springer (1964), Chapter I,
  (5.6), pp. 12–13, for the exact sequence of a pair.
-/

public section

noncomputable section

open Function Set

universe u v

namespace TauCeti

variable {X : Type v} [TopologicalSpace X] {A : Set X}

namespace RelBordismGroup

/-- Forgetting the components at the path components that meet `A` kills exactly the classes that
come from `A`. -/
private theorem subtypeDomain_zeroEquiv_eq_zero_iff (a : BordismGroup.{u} 0 X) :
    (BordismGroup.zeroEquiv X a).subtypeDomain (fun c ↦ ∀ x ∈ A, ZerothHomotopy.mk x ≠ c) = 0 ↔
      ofAbsolute 0 A a = 0 := by
  rw [exact_map_ofAbsolute a]
  constructor
  · intro h
    rw [← (BordismGroup.zeroEquiv X).symm_apply_apply a]
    generalize BordismGroup.zeroEquiv X a = f at h ⊢
    rw [← AddMonoidHom.coe_range, SetLike.mem_coe, ← f.sum_single,
      Finsupp.sum, map_sum]
    refine sum_mem fun c hc ↦ ?_
    have hcA : ¬ ∀ x ∈ A, ZerothHomotopy.mk x ≠ c := fun hcA ↦
      Finsupp.mem_support_iff.1 hc (DFunLike.congr_fun h ⟨c, hcA⟩)
    push Not at hcA
    obtain ⟨x, hx, rfl⟩ := hcA
    have hz : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    refine ⟨.point ⟨x, hx⟩, ?_⟩
    rw [BordismGroup.map_point, hz _ (Finsupp.mem_support_iff.1 hc), AddEquiv.eq_symm_apply]
    exact BordismGroup.zeroEquiv_point x
  · rintro ⟨b, rfl⟩
    induction b with | _ s
    have := Fintype.ofFinite s.M
    rw [BordismGroup.mk_eq_sum_point, map_sum, map_sum, Finsupp.subtypeDomain_sum]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [BordismGroup.map_point, BordismGroup.zeroEquiv_point]
    ext c
    exact Finsupp.single_eq_of_ne (c.property _ (s.f x).property).symm

variable (A) in
/-- **The zeroth unoriented bordism group of a pair** `(X, A)` is the free `ℤ/2`-module on the path
components of `X` that do not meet `A`. -/
def zeroEquiv : RelBordismGroup.{u} 0 X A ≃+
    ({c : ZerothHomotopy X // ∀ x ∈ A, ZerothHomotopy.mk x ≠ c} →₀ ZMod 2) :=
  let f := Finsupp.subtypeDomainAddMonoidHom.comp (BordismGroup.zeroEquiv.{u} X).toAddMonoidHom
  have hf : Surjective f := by
    classical
    exact LeftInverse.surjective (g := fun v ↦ (BordismGroup.zeroEquiv X).symm v.extendDomain)
      fun v ↦ (congrArg (Finsupp.subtypeDomain _) (AddEquiv.apply_symm_apply _ _)).trans
        (Finsupp.subtypeDomain_extendDomain v)
  (QuotientAddGroup.quotientKerEquivOfSurjective _ ofAbsolute_surjective).symm.trans <|
    (QuotientAddGroup.quotientAddEquivOfEq <| AddSubgroup.ext fun a ↦
      (subtypeDomain_zeroEquiv_eq_zero_iff a).symm).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective f hf)

/-- The isomorphism `zeroEquiv` sends a class of `X` to its components at the path components of `X`
that do not meet `A`. -/
@[simp] theorem zeroEquiv_ofAbsolute (a : BordismGroup.{u} 0 X) :
    zeroEquiv A (ofAbsolute 0 A a) = (BordismGroup.zeroEquiv X a).subtypeDomain _ := by
  have h : (QuotientAddGroup.quotientKerEquivOfSurjective (ofAbsolute.{u} 0 A)
      ofAbsolute_surjective).symm (ofAbsolute 0 A a) = a := by
    rw [AddEquiv.symm_apply_eq]
    rfl
  rw [zeroEquiv, AddEquiv.trans_apply, h]
  rfl

/-- The zeroth unoriented bordism group of `(X, A)` is trivial exactly when `A` meets every path
component of `X`. -/
theorem subsingleton_zero_iff :
    Subsingleton (RelBordismGroup.{u} 0 X A) ↔ ∀ x : X, ∃ a ∈ A, Joined a x := by
  rw [(zeroEquiv A).toEquiv.subsingleton_congr]
  constructor
  · intro h x
    by_contra! hx
    let c : {c : ZerothHomotopy X // ∀ a ∈ A, ZerothHomotopy.mk a ≠ c} :=
      ⟨.mk x, fun a ha h ↦ hx a ha (ZerothHomotopy.mk_eq_mk_iff.1 h)⟩
    exact one_ne_zero (α := ZMod 2)
      (Finsupp.single_eq_zero.1 (Subsingleton.elim (Finsupp.single c (1 : ZMod 2)) 0))
  · intro h
    have : IsEmpty {c : ZerothHomotopy X // ∀ a ∈ A, ZerothHomotopy.mk a ≠ c} := by
      refine ⟨fun ⟨c, hc⟩ ↦ ?_⟩
      induction c with | _ x
      obtain ⟨a, ha, hax⟩ := h x
      exact hc a ha (ZerothHomotopy.mk_eq_mk_iff.2 hax)
    infer_instance

end RelBordismGroup

end TauCeti
