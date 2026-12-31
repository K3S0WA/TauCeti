/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Bordism.Relative.Exact

/-!
# The exact bordism sequence of a triple

For subsets `B ⊆ A` of a space `X` the sequence of unoriented bordism groups

`⋯ → 𝔑ₙ₊₁(X, B) → 𝔑ₙ₊₁(X, A) → 𝔑ₙ(A, B) → 𝔑ₙ(X, B) → 𝔑ₙ(X, A) → ⋯ → 𝔑₀(X, A) → 0`

is exact. In Lean `𝔑ₙ(A, B)` is the group of the pair of the space `A` and the preimage of `B`
in `A`, and the homomorphism from it to `𝔑ₙ(X, B)` is `TauCeti.RelBordismGroup.mapSubtype`. The
proof uses only the exact sequences of the pairs `(X, A)`, `(X, B)` and `(A, B)`.

## Main definitions

* `TauCeti.RelBordismGroup.mapOfSubset`: the homomorphism from the group of `(X, B)` to that of
  `(X, A)`.
* `TauCeti.RelBordismGroup.tripleBoundary`: the connecting homomorphism. It is the boundary
  homomorphism of `(X, A)`, followed by the homomorphism from the group of `A` to that of `(A, B)`.

## Main results

* `TauCeti.RelBordismGroup.exact_tripleBoundary_mapSubtype`,
  `TauCeti.RelBordismGroup.exact_mapSubtype_mapOfSubset`,
  `TauCeti.RelBordismGroup.exact_mapOfSubset_tripleBoundary`,
  `TauCeti.RelBordismGroup.mapOfSubset_surjective`: exactness.
* `TauCeti.RelBordismGroup.tripleBoundary_map`: the connecting homomorphism is natural.

## References

* P. E. Conner, E. E. Floyd, *Differentiable Periodic Maps*, Springer (1964), Chapter I,
  (5.6), pp. 12–13, for the sequence of a pair, from which this sequence follows.
-/

public section

noncomputable section

open Function Set

universe u v w

namespace TauCeti

variable {n : ℕ} {X : Type v} [TopologicalSpace X] {A B : Set X}

namespace RelBordismGroup

/-- The homomorphism from the bordism group of `(X, B)` to that of `(X, A)` for `B ⊆ A`. -/
def mapOfSubset (h : B ⊆ A) : RelBordismGroup.{u} n X B →+ RelBordismGroup.{u} n X A :=
  map (.id X) h

/-- The homomorphism `mapOfSubset` on the class of a relative cycle. -/
@[simp] theorem mapOfSubset_mk (h : B ⊆ A) (s : RelBordismCycle.{u} n X B) :
    mapOfSubset h (mk s) = mk (s.map (.id X) h) := map_mk _ _ s

variable (A B) in
/-- The connecting homomorphism from the bordism group of `(X, A)` to that of `(A, A ∩ B)`. -/
def tripleBoundary :
    RelBordismGroup.{u} (n + 1) X A →+ RelBordismGroup.{u} n A (Subtype.val ⁻¹' B) :=
  (ofAbsolute n _).comp boundary

/-- The connecting homomorphism takes the boundary, and regards it as a relative cycle. -/
theorem tripleBoundary_apply (a : RelBordismGroup.{u} (n + 1) X A) :
    tripleBoundary A B a = ofAbsolute n _ (boundary a) := (rfl)

/-- The connecting homomorphism of a triple is natural. -/
theorem tripleBoundary_map {Y : Type w} [TopologicalSpace Y] {A' B' : Set Y} (g : C(X, Y))
    (hA : MapsTo g A A') (hB : MapsTo g B B') (a : RelBordismGroup.{u} (n + 1) X A) :
    tripleBoundary A' B' (map g hA a) =
      map ⟨hA.restrict g A A', g.continuous.restrict hA⟩ (fun _ hx ↦ hB hx)
        (tripleBoundary A B a) :=
  (congrArg _ (boundary_map g hA a)).trans (map_ofAbsolute _ _ _).symm

private theorem mapOfSubset_ofAbsolute (h : B ⊆ A) (a : BordismGroup.{u} n X) :
    mapOfSubset h (ofAbsolute n B a) = ofAbsolute n A a :=
  (map_ofAbsolute _ _ a).trans (congrArg _ (DFunLike.congr_fun BordismGroup.map_id a))

/-- The inclusion of `B` in `A`, with values in the preimage of `B` in `A`. -/
private def toPreimage (h : B ⊆ A) : C(B, (Subtype.val ⁻¹' B : Set A)) :=
  ⟨fun x ↦ ⟨⟨x, h x.property⟩, x.property⟩, by fun_prop⟩

/-- The bordism groups of `B`, and of `B` as a subset of the space `A`, are the same. -/
private def preimageEquiv (h : B ⊆ A) :
    BordismGroup.{u} n B ≃+ BordismGroup.{u} n (Subtype.val ⁻¹' B : Set A) :=
  BordismGroup.congr
    { toFun := toPreimage h
      invFun := ⟨fun x ↦ ⟨x.val.val, x.property⟩, by fun_prop⟩
      left_inv := .refl _
      right_inv := .refl _ }

/-- The same class of `B`, included in `X` through `A`. -/
private theorem map_preimageEquiv (h : B ⊆ A) (b : BordismGroup.{u} n B) :
    BordismGroup.map (.subtypeVal A) (BordismGroup.map (.subtypeVal _) (preimageEquiv h b)) =
      BordismGroup.map (.subtypeVal B) b := by
  induction b with | _ s
  simp only [preimageEquiv, BordismGroup.congr_apply, BordismGroup.map_mk, ← BordismCycle.map_comp]
  rfl

private theorem preimageEquiv_boundary_mapSubtype (h : B ⊆ A)
    (x : RelBordismGroup.{u} (n + 1) A (Subtype.val ⁻¹' B)) :
    preimageEquiv h (boundary (mapSubtype A B x)) = boundary x := by
  induction x with | _ s
  simp only [preimageEquiv, BordismGroup.congr_apply, mapSubtype_mk, boundary_mk,
    BordismGroup.map_mk]
  rfl

private theorem map_preimageEquiv_boundary (h : B ⊆ A) (x : RelBordismGroup.{u} (n + 1) X B) :
    BordismGroup.map (.subtypeVal _) (preimageEquiv h (boundary x)) =
      boundary (mapOfSubset h x) := by
  induction x with | _ s
  simp only [preimageEquiv, BordismGroup.congr_apply, mapOfSubset_mk, boundary_mk,
    BordismGroup.map_mk]
  rfl

/-! ### Exactness -/

/-- **Exactness of the sequence of a triple at the group of `(A, B)`.** -/
theorem exact_tripleBoundary_mapSubtype (h : B ⊆ A) :
    Exact (tripleBoundary.{u} (n := n) A B) (mapSubtype A B) := by
  refine fun x ↦ ⟨fun hx ↦ ?_, ?_⟩
  · -- the class is absolute, since its boundary is zero
    obtain ⟨a, rfl⟩ : ∃ a, ofAbsolute n _ a = x := by
      cases n with
      | zero => exact ofAbsolute_surjective x
      | succ n =>
        refine (exact_ofAbsolute_boundary x).1 ?_
        rw [← preimageEquiv_boundary_mapSubtype h, hx, map_zero, map_zero]
    rw [mapSubtype_ofAbsolute] at hx
    obtain ⟨b, hb⟩ := (exact_map_ofAbsolute _).1 hx
    obtain ⟨y, hy⟩ := (exact_boundary_map
      (a - BordismGroup.map (.subtypeVal _) (preimageEquiv h b))).1
      (by rw [map_sub, ← hb]; exact sub_eq_zero.2 (map_preimageEquiv h b).symm)
    refine ⟨y, ?_⟩
    rw [tripleBoundary_apply, hy, map_sub, (exact_map_ofAbsolute _).2 ⟨_, rfl⟩, sub_zero]
  · rintro ⟨y, rfl⟩
    rw [tripleBoundary_apply, mapSubtype_ofAbsolute, (exact_boundary_map _).2 ⟨y, rfl⟩, map_zero]

/-- The composition is zero, since a relative cycle for `(A, B)` goes to `A`. -/
private theorem mapOfSubset_mapSubtype_eq_zero (h : B ⊆ A)
    (x : RelBordismGroup.{u} n A (Subtype.val ⁻¹' B)) :
    mapOfSubset h (mapSubtype A B x) = 0 := by
  induction x with | _ s
  rw [mapSubtype_mk, mapOfSubset_mk]
  exact mk_eq_zero_of_forall_mem _ fun x ↦ (s.f x).property

/-- **Exactness of the sequence of a triple at the group of `(X, B)`.** -/
theorem exact_mapSubtype_mapOfSubset (h : B ⊆ A) :
    Exact (mapSubtype.{u} (n := n) A B) (mapOfSubset h) := by
  refine fun z ↦ ⟨fun hz ↦ ?_, ?_⟩
  · -- subtract a class of `(A, B)` with the same boundary
    obtain ⟨x, w, hw⟩ : ∃ x w, ofAbsolute n B w = z - mapSubtype A B x := by
      cases n with
      | zero =>
        obtain ⟨w, hw⟩ := ofAbsolute_surjective z
        exact ⟨0, w, by rw [hw, map_zero, sub_zero]⟩
      | succ n =>
        obtain ⟨x, hx⟩ := (exact_boundary_map (preimageEquiv h (boundary z))).1 (by
          rw [map_preimageEquiv_boundary, hz, map_zero])
        refine ⟨x, (exact_ofAbsolute_boundary _).1 ((preimageEquiv h).injective ?_)⟩
        rw [map_sub, map_sub, preimageEquiv_boundary_mapSubtype, hx, sub_self, map_zero]
    obtain ⟨a, ha⟩ := (exact_map_ofAbsolute (A := A) w).1 (by
      rw [← mapOfSubset_ofAbsolute h, hw, map_sub, hz, zero_sub, neg_eq_zero]
      exact mapOfSubset_mapSubtype_eq_zero h x)
    refine ⟨x + ofAbsolute n _ a, ?_⟩
    rw [map_add, mapSubtype_ofAbsolute, ha, hw, add_sub_cancel]
  · rintro ⟨x, rfl⟩
    exact mapOfSubset_mapSubtype_eq_zero h x

/-- **Exactness of the sequence of a triple at the group of `(X, A)`.** -/
theorem exact_mapOfSubset_tripleBoundary (h : B ⊆ A) :
    Exact (mapOfSubset.{u} (n := n + 1) h) (tripleBoundary A B) := by
  refine fun y ↦ ⟨fun hy ↦ ?_, ?_⟩
  · obtain ⟨b', hb'⟩ := (exact_map_ofAbsolute _).1 hy
    obtain ⟨b, rfl⟩ := (preimageEquiv h).surjective b'
    obtain ⟨z, rfl⟩ := (exact_boundary_map b).1 (by
      rw [← map_preimageEquiv h, hb']; exact (exact_boundary_map _).2 ⟨y, rfl⟩)
    obtain ⟨w, hw⟩ := (exact_ofAbsolute_boundary (y - mapOfSubset h z)).1 (by
      rw [map_sub, ← hb', map_preimageEquiv_boundary, sub_self])
    exact ⟨z + ofAbsolute _ B w, by rw [map_add, mapOfSubset_ofAbsolute, hw, add_sub_cancel]⟩
  · rintro ⟨z, rfl⟩
    rw [tripleBoundary_apply, ← map_preimageEquiv_boundary]
    exact (exact_map_ofAbsolute _).2 ⟨_, rfl⟩

/-- **The end of the sequence of a triple.** -/
theorem mapOfSubset_surjective (h : B ⊆ A) : Surjective (mapOfSubset.{u} (n := 0) h) := fun a ↦ by
  obtain ⟨b, rfl⟩ := ofAbsolute_surjective a
  exact ⟨ofAbsolute 0 B b, mapOfSubset_ofAbsolute h b⟩

end RelBordismGroup

end TauCeti
