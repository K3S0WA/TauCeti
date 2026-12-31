/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Bordism.Relative.Group
import TauCeti.Geometry.Manifold.Bordism.Relative.Cut

/-!
# Excision for unoriented bordism

If a space `X` is the union of the interiors of `A` and `B`, then the inclusion of `B` induces an
isomorphism from the bordism groups of the pair `(B, A ∩ B)` to those of `(X, A)`. For `B = X \ U`
this is excision of a set `U` with closure in the interior of `A`. There is no condition on `X`. In
Lean the subset `A ∩ B` of the space `B` is the preimage of `A` in `B`, and the homomorphism is
`TauCeti.RelBordismGroup.mapSubtype B A`.

## Main definitions

* `TauCeti.RelBordismGroup.excisionEquiv`: the excision isomorphism.

## Main results

* `TauCeti.RelBordismGroup.mapSubtype_bijective`: excision, for two subsets whose interiors cover.
* `TauCeti.RelBordismGroup.mapSubtype_compl_bijective`: excision of a subset.

## References

* P. E. Conner, E. E. Floyd, *Differentiable Periodic Maps*, Springer (1964), Chapter I,
  (5.7), p. 13, for oriented bordism and §8, p. 18, for unoriented bordism.
-/

public section

noncomputable section

open Function Set

universe u v w

namespace TauCeti

variable {n : ℕ} {X : Type v} [TopologicalSpace X] {A B : Set X}

namespace RelBordismGroup

private theorem mapSubtype_surjective (h : interior A ∪ interior B = univ) :
    Surjective (mapSubtype.{u} (n := n) B A) := fun a ↦ by
  induction a with | _ s
  obtain ⟨t, ht⟩ := s.exists_relBordant_map h
  exact ⟨mk t, (mapSubtype_mk t).trans (mk_eq_mk_iff.2 ht).symm⟩

/-- Injectivity in excision. The cycles need not go to the interior of `B`. So one passes to the
part `X'` of `X × [0, 1]` over `0` or over `B`, in which `B × {1}` is in the interior of the part
over `B`. -/
private theorem mapSubtype_injective (h : interior A ∪ interior B = univ) :
    Injective (mapSubtype.{u} (n := n) B A) := by
  let X' : Set (X × unitInterval) := {p | p.2 = 0 ∨ p.1 ∈ B}
  let π : C(X', X) := ⟨fun p ↦ p.val.1, by fun_prop⟩
  let A' : Set X' := π ⁻¹' A
  let B' : Set X' := π ⁻¹' B
  let i : C(B, B') := ⟨fun b ↦ ⟨⟨(b, 1), .inr b.property⟩, b.property⟩, by fun_prop⟩
  let q : C(B', B) := ⟨fun p ↦ ⟨π p, p.property⟩, by fun_prop⟩
  let i₀ : C(X, X') := ⟨fun x ↦ ⟨(x, 0), .inl rfl⟩, by fun_prop⟩
  have h' : interior A' ∪ interior B' = univ := by
    refine eq_univ_of_forall fun p ↦ ?_
    exact (h.ge (mem_univ (π p))).imp (preimage_interior_subset_interior_preimage π.continuous ·)
      (preimage_interior_subset_interior_preimage π.continuous ·)
  have hi (b : B) : (i b : X') ∈ interior B' := by
    refine mem_interior.2 ⟨{p | p.val.2 ≠ 0}, fun p hp ↦ p.property.resolve_left hp,
      isOpen_ne_fun (by fun_prop) continuous_const, one_ne_zero (α := unitInterval)⟩
  -- the inclusions of `B` in `X'` over `0` and `1` are homotopic
  let H : (i₀.comp (.subtypeVal B)).Homotopy ((ContinuousMap.subtypeVal B').comp i) :=
    { toFun := fun p ↦ ⟨(p.2, p.1), .inr p.2.property⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun _ ↦ rfl }
  have hiA : MapsTo i (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' A') := fun _ hx ↦ hx
  have hqA : MapsTo q (Subtype.val ⁻¹' A') (Subtype.val ⁻¹' A) := fun _ hx ↦ hx
  have hi₀A : MapsTo i₀ A A' := fun _ hx ↦ hx
  have hmap (x : RelBordismGroup.{u} n B (Subtype.val ⁻¹' A)) :
      mapSubtype B' A' (map i hiA x) = map i₀ hi₀A (mapSubtype B A x) := by
    have hv : MapsTo (ContinuousMap.subtypeVal B) (Subtype.val ⁻¹' A) A := fun _ hx ↦ hx
    have hv' : MapsTo (ContinuousMap.subtypeVal B') (Subtype.val ⁻¹' A') A' := fun _ hx ↦ hx
    have hH := map_eq_of_homotopy.{u} (n := n) (A := (Subtype.val ⁻¹' A : Set B)) (B := A')
      (fun _ hx ↦ hx) (fun _ hx ↦ hx) H fun _ _ hx ↦ hx
    rw [mapSubtype_apply, mapSubtype_apply]
    exact (DFunLike.congr_fun ((map_comp _ hi₀A _ hv).symm.trans
      (hH.trans (map_comp _ hv' _ hiA))) x).symm
  have hq (x : RelBordismGroup.{u} n B (Subtype.val ⁻¹' A)) : map q hqA (map i hiA x) = x := by
    induction x with | _ s
    exact (congrArg _ (map_mk i hiA s)).trans (map_mk q hqA _)
  intro x y hxy
  have hxy' := (hmap x).trans ((congrArg _ hxy).trans (hmap y).symm)
  suffices h₁ : map i hiA x = map i hiA y by rw [← hq x, h₁, hq y]
  induction x with | _ s
  induction y with | _ t
  rw [map_mk, map_mk] at hxy' ⊢
  rw [mapSubtype_mk, mapSubtype_mk, mk_eq_mk_iff] at hxy'
  obtain ⟨b⟩ := relBordant_iff.1 hxy'
  exact mk_eq_mk_iff.2 (b.relBordant_of_mapsTo_interior h' (fun _ ↦ hi _) fun _ ↦ hi _)

/-- **Excision.** If `X` is the union of the interiors of `A` and `B`, then the homomorphism from
the bordism group of `(B, A ∩ B)` to that of `(X, A)` is bijective. -/
theorem mapSubtype_bijective (h : interior A ∪ interior B = univ) :
    Bijective (mapSubtype.{u} (n := n) B A) :=
  ⟨mapSubtype_injective h, mapSubtype_surjective h⟩

/-- **Excision** of a subset `U` with closure in the interior of `A`: the homomorphism from the
bordism group of `(X \ U, A \ U)` to that of `(X, A)` is bijective. -/
theorem mapSubtype_compl_bijective {U : Set X} (h : closure U ⊆ interior A) :
    Bijective (mapSubtype.{u} (n := n) Uᶜ A) :=
  mapSubtype_bijective <| eq_univ_of_forall fun x ↦ by
    rw [interior_compl]; exact (em (x ∈ closure U)).imp (h ·) id

/-- The **excision isomorphism** from the bordism group of `(B, A ∩ B)` to that of `(X, A)`. -/
def excisionEquiv (h : interior A ∪ interior B = univ) :
    RelBordismGroup.{u} n B (Subtype.val ⁻¹' A) ≃+ RelBordismGroup.{u} n X A :=
  .ofBijective (mapSubtype B A) (mapSubtype_bijective h)

/-- The excision isomorphism is the homomorphism induced by the inclusion. -/
@[simp] theorem excisionEquiv_apply (h : interior A ∪ interior B = univ)
    (x : RelBordismGroup.{u} n B (Subtype.val ⁻¹' A)) :
    excisionEquiv h x = mapSubtype B A x := (rfl)

end RelBordismGroup

end TauCeti
