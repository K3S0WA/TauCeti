/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Bordism.Relative.Exact
public import TauCeti.Geometry.Manifold.Bordism.Relative.Excision

/-!
# The Mayer–Vietoris sequence for unoriented bordism

Let `A` and `B` be subsets of a space `X` that satisfy excision: in every dimension the homomorphism
from the unoriented bordism group of `(B, A ∩ B)` to that of `(X, A)` is bijective. Then the
sequence of unoriented bordism groups

`⋯ → 𝔑ₙ₊₁(X) → 𝔑ₙ(A ∩ B) → 𝔑ₙ(A) × 𝔑ₙ(B) → 𝔑ₙ(X) → ⋯ → 𝔑₀(X) → 0`

is exact, and it is natural. The condition holds if `X` is the union of the interiors of `A` and
`B`, by `TauCeti.RelBordismGroup.mapSubtype_bijective`. Each theorem assumes excision only in the
dimensions that it needs.

## Main definitions

* `TauCeti.BordismGroup.interToProd`: the homomorphism `c ↦ (c, c)`.
* `TauCeti.BordismGroup.prodToSpace`: the homomorphism `(a, b) ↦ a - b`.
* `TauCeti.BordismGroup.mayerVietorisBoundary`: the connecting homomorphism
  `𝔑ₙ₊₁(X) → 𝔑ₙ₊₁(X, A) ≃ 𝔑ₙ₊₁(B, A ∩ B) → 𝔑ₙ(A ∩ B)`. It cuts a closed manifold over `X` along a
  hypersurface over `A ∩ B` and takes the boundary of the piece over `B`.

## Main results

* `TauCeti.BordismGroup.exact_mayerVietorisBoundary_interToProd`,
  `TauCeti.BordismGroup.exact_interToProd_prodToSpace`,
  `TauCeti.BordismGroup.exact_prodToSpace_mayerVietorisBoundary`,
  `TauCeti.BordismGroup.prodToSpace_surjective`: exactness.
* `TauCeti.BordismGroup.mayerVietorisBoundary_eq`: the connecting homomorphism as the boundary of a
  class of `(B, A ∩ B)`.
* `TauCeti.BordismGroup.mayerVietorisBoundary_map`: the connecting homomorphism is natural.

## Implementation notes

With the piece over `A` instead of `B` one gets the opposite connecting homomorphism. For unoriented
bordism they are equal, by `TauCeti.BordismGroup.neg_eq`.

## References

* P. E. Conner, E. E. Floyd, *Differentiable Periodic Maps*, Springer (1964), Chapter I,
  (5.6) and (5.7), pp. 12–13, for the exact sequence of a pair and excision, from which this
  sequence follows.
-/

public section

noncomputable section

open Function Set

universe u v w

namespace TauCeti

variable {n : ℕ} {X : Type v} [TopologicalSpace X] {A B : Set X}

open RelBordismGroup

/-- The identity of `A ∩ B`, from a subset of the space `B` to a subset of `X`. -/
private def preimageToInter (A B : Set X) : C((Subtype.val ⁻¹' A : Set B), (A ∩ B : Set X)) :=
  ⟨fun x ↦ ⟨x.val.val, x.property, x.val.property⟩, by fun_prop⟩

namespace BordismGroup

/-- The bordism groups of `A ∩ B` as a subset of the space `B`, and as a subset of `X`. -/
private def interEquiv (A B : Set X) :
    BordismGroup.{u} n (Subtype.val ⁻¹' A : Set B) ≃+ BordismGroup.{u} n (A ∩ B : Set X) :=
  congr
    { toFun := preimageToInter A B
      invFun := ⟨fun x ↦ ⟨⟨x, x.property.2⟩, x.property.1⟩, by fun_prop⟩
      left_inv := .refl _
      right_inv := .refl _ }

private theorem interEquiv_apply (c : BordismGroup.{u} n (Subtype.val ⁻¹' A : Set B)) :
    interEquiv A B c = map (preimageToInter A B) c := congr_apply _ c

variable (A B) in
/-- The homomorphism `c ↦ (c, c)` from the bordism group of `A ∩ B` to the product of those of `A`
and `B`. -/
def interToProd :
    BordismGroup.{u} n (A ∩ B : Set X) →+ BordismGroup.{u} n A × BordismGroup.{u} n B :=
  (map (.inclusion inter_subset_left)).prod (map (.inclusion inter_subset_right))

/-- Both components of `interToProd` are induced by inclusions. -/
theorem interToProd_apply (c : BordismGroup.{u} n (A ∩ B : Set X)) :
    interToProd A B c =
      (map (.inclusion inter_subset_left) c, map (.inclusion inter_subset_right) c) := (rfl)

variable (A B) in
/-- The homomorphism `(a, b) ↦ a - b` from the product of the bordism groups of `A` and `B` to that
of `X`. -/
def prodToSpace : BordismGroup.{u} n A × BordismGroup.{u} n B →+ BordismGroup.{u} n X :=
  (map (.subtypeVal _)).coprod (-map (.subtypeVal _))

/-- The homomorphism `prodToSpace` is the difference of the homomorphisms induced by the
inclusions. -/
theorem prodToSpace_apply (a : BordismGroup.{u} n A) (b : BordismGroup.{u} n B) :
    prodToSpace A B (a, b) = map (.subtypeVal _) a - map (.subtypeVal _) b :=
  (sub_eq_add_neg _ _).symm

/-- The **Mayer–Vietoris connecting homomorphism** from the bordism group of `X` to that of
`A ∩ B`, in one dimension less. -/
def mayerVietorisBoundary (h : Bijective (mapSubtype.{u} (n := n + 1) B A)) :
    BordismGroup.{u} (n + 1) X →+ BordismGroup.{u} n (A ∩ B : Set X) :=
  (interEquiv A B).toAddMonoidHom.comp <|
    boundary.comp <| (AddEquiv.ofBijective _ h).symm.toAddMonoidHom.comp
      (ofAbsolute (n + 1) A)

/-- The connecting homomorphism is computed by any class of `(B, A ∩ B)` with the same image in the
bordism group of `(X, A)`. -/
private theorem mayerVietorisBoundary_aux (h : Bijective (mapSubtype.{u} (n := n + 1) B A))
    {w : BordismGroup.{u} (n + 1) X} {x : RelBordismGroup.{u} (n + 1) B (Subtype.val ⁻¹' A)}
    (hx : mapSubtype B A x = ofAbsolute (n + 1) A w) :
    mayerVietorisBoundary h w = interEquiv A B (boundary x) :=
  congrArg (fun y ↦ interEquiv A B (boundary y))
    ((AddEquiv.ofBijective _ h).symm_apply_eq.2 hx.symm)

/-- **The connecting homomorphism as a boundary.** If a class `x` of `(B, A ∩ B)` and a class `w` of
`X` have the same image in the bordism group of `(X, A)`, then the connecting homomorphism sends `w`
to the boundary of `x`. -/
theorem mayerVietorisBoundary_eq (h : Bijective (mapSubtype.{u} (n := n + 1) B A))
    {w : BordismGroup.{u} (n + 1) X} {x : RelBordismGroup.{u} (n + 1) B (Subtype.val ⁻¹' A)}
    (hx : mapSubtype B A x = ofAbsolute (n + 1) A w) :
    mayerVietorisBoundary h w =
      map (⟨fun y ↦ ⟨y.val.val, y.property, y.val.property⟩, by fun_prop⟩ :
        C((Subtype.val ⁻¹' A : Set B), (A ∩ B : Set X))) (boundary x) :=
  (mayerVietorisBoundary_aux h hx).trans (interEquiv_apply _)

/-- **The connecting homomorphism is natural.** -/
theorem mayerVietorisBoundary_map {Y : Type w} [TopologicalSpace Y] {A' B' : Set Y}
    (h : Bijective (mapSubtype.{u} (n := n + 1) B A))
    (h' : Bijective (mapSubtype.{u} (n := n + 1) B' A')) (g : C(X, Y))
    (hA : MapsTo g A A') (hB : MapsTo g B B') (w : BordismGroup.{u} (n + 1) X) :
    mayerVietorisBoundary h' (map g w) =
      map ⟨(hA.inter_inter hB).restrict g _ _, g.continuous.restrict (hA.inter_inter hB)⟩
        (mayerVietorisBoundary h w) := by
  obtain ⟨x, hx⟩ := h.2 (ofAbsolute (n + 1) A w)
  rw [mayerVietorisBoundary_aux h hx, mayerVietorisBoundary_aux h' (x := RelBordismGroup.map
    ⟨hB.restrict g B B', g.continuous.restrict hB⟩ (fun _ hx ↦ hA hx) x)
      ((mapSubtype_map g hB hA x).trans ((congrArg _ hx).trans (map_ofAbsolute g hA w)))]
  refine (congrArg _ (boundary_map _ _ x)).trans ?_
  generalize boundary x = c
  rw [interEquiv_apply, interEquiv_apply, ← AddMonoidHom.comp_apply, ← map_comp,
    ← AddMonoidHom.comp_apply, ← map_comp]
  rfl

private theorem map_inter_right (c : BordismGroup.{u} n (Subtype.val ⁻¹' A : Set B)) :
    map (.inclusion inter_subset_right) (interEquiv A B c) = map (.subtypeVal _) c := by
  rw [interEquiv_apply, ← AddMonoidHom.comp_apply, ← map_comp]
  rfl

private theorem map_inter_left (x : RelBordismGroup.{u} (n + 1) B (Subtype.val ⁻¹' A)) :
    map (.inclusion inter_subset_left) (interEquiv A B (boundary x)) =
      boundary (mapSubtype B A x) := by
  rw [interEquiv_apply, ← AddMonoidHom.comp_apply, ← map_comp]
  induction x with | _ s
  rw [mapSubtype_mk, boundary_mk, boundary_mk, map_mk]
  rfl

private theorem map_map_inter (c : BordismGroup.{u} n (A ∩ B : Set X)) :
    map (.subtypeVal A) (map (.inclusion inter_subset_left) c) =
      map (.subtypeVal B) (map (.inclusion inter_subset_right) c) := by
  rw [← AddMonoidHom.comp_apply, ← map_comp, ← AddMonoidHom.comp_apply, ← map_comp]
  rfl

/-! ### Exactness -/

/-- **Exactness of the Mayer–Vietoris sequence at the group of `A ∩ B`.** -/
theorem exact_mayerVietorisBoundary_interToProd (h : Bijective (mapSubtype.{u} (n := n + 1) B A)) :
    Exact (mayerVietorisBoundary.{u} (n := n) h) (interToProd A B) := by
  refine fun c ↦ ⟨fun hc ↦ ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := (interEquiv A B).surjective c
    obtain ⟨hA, hB⟩ := Prod.ext_iff.1 hc
    obtain ⟨x, rfl⟩ := (exact_boundary_map c).1 ((map_inter_right c).symm.trans hB)
    obtain ⟨w, hw⟩ := (exact_ofAbsolute_boundary _).1 ((map_inter_left x).symm.trans hA)
    exact ⟨w, mayerVietorisBoundary_aux h hw.symm⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨x, hx⟩ := h.2 (ofAbsolute (n + 1) A w)
    rw [mayerVietorisBoundary_aux h hx]
    refine Prod.ext ((map_inter_left x).trans ?_) ((map_inter_right _).trans ?_)
    · rw [hx]; exact (exact_ofAbsolute_boundary _).2 ⟨w, rfl⟩
    · exact (exact_boundary_map _).2 ⟨x, rfl⟩

/-- **Exactness of the Mayer–Vietoris sequence at the product.** -/
theorem exact_interToProd_prodToSpace (h : Injective (mapSubtype.{u} (n := n) B A))
    (h' : Surjective (mapSubtype.{u} (n := n + 1) B A)) :
    Exact (interToProd.{u} (n := n) A B) (prodToSpace A B) := by
  rintro ⟨a, b⟩
  rw [prodToSpace_apply, sub_eq_zero]
  refine ⟨fun hab ↦ ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := (exact_map_ofAbsolute b).1 <| h <|
      (mapSubtype_ofAbsolute b).trans ((congrArg _ hab.symm).trans
        ((ofAbsolute_map_subtypeVal a).trans (map_zero _).symm))
    set c' := interEquiv A B c with hc'
    obtain ⟨y, hy⟩ := (exact_boundary_map (a - map (.inclusion inter_subset_left) c')).1 (by
      rw [map_sub, map_map_inter, map_inter_right, hab, sub_self])
    obtain ⟨x, rfl⟩ := h' y
    refine ⟨c' + interEquiv A B (boundary x), Prod.ext ?_ ?_⟩
    · rw [interToProd_apply, map_add, map_inter_left, hy, add_sub_cancel]
    · refine (map_add _ _ _).trans ?_
      rw [hc', map_inter_right, map_inter_right, (exact_boundary_map _).2 ⟨x, rfl⟩, add_zero]
  · rintro ⟨c, hc⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hc
    exact map_map_inter c

/-- **Exactness of the Mayer–Vietoris sequence at the group of `X`.** -/
theorem exact_prodToSpace_mayerVietorisBoundary (h : Bijective (mapSubtype.{u} (n := n + 1) B A)) :
    Exact (prodToSpace.{u} (n := n + 1) A B) (mayerVietorisBoundary h) := by
  refine fun w ↦ ⟨fun hw ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := h.2 (ofAbsolute (n + 1) A w)
    rw [mayerVietorisBoundary_aux h hx, map_eq_zero_iff _ (interEquiv A B).injective] at hw
    obtain ⟨b, rfl⟩ := (exact_ofAbsolute_boundary x).1 hw
    obtain ⟨a, ha⟩ := (exact_map_ofAbsolute (A := A) (w - map (.subtypeVal B) b)).1 (by
      rw [map_sub, ← hx, mapSubtype_ofAbsolute, sub_self])
    exact ⟨(a, -b), by rw [prodToSpace_apply, ha, map_neg, sub_neg_eq_add, sub_add_cancel]⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    rw [mayerVietorisBoundary_aux h (x := -ofAbsolute _ _ b), map_neg,
      (exact_ofAbsolute_boundary _).2 ⟨b, rfl⟩, neg_zero, map_zero]
    rw [prodToSpace_apply, map_sub, ofAbsolute_map_subtypeVal, zero_sub, map_neg,
      mapSubtype_ofAbsolute]

/-- **The end of the Mayer–Vietoris sequence.** -/
theorem prodToSpace_surjective (h : Surjective (mapSubtype.{u} (n := 0) B A)) :
    Surjective (prodToSpace.{u} (n := 0) A B) := fun w ↦ by
  obtain ⟨x, hx⟩ := h (ofAbsolute 0 A w)
  obtain ⟨b, rfl⟩ := ofAbsolute_surjective x
  obtain ⟨a, ha⟩ := (exact_map_ofAbsolute (A := A) (w - map (.subtypeVal B) b)).1 (by
    rw [map_sub, ← hx, mapSubtype_ofAbsolute, sub_self])
  exact ⟨(a, -b), by rw [prodToSpace_apply, ha, map_neg, sub_neg_eq_add, sub_add_cancel]⟩

end BordismGroup

end TauCeti
