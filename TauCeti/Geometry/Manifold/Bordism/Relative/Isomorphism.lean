/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Bordism.Relative.Exact
import Mathlib.Algebra.FiveLemma

/-!
# Maps of pairs that induce isomorphisms of bordism groups

By the exact sequence of a pair and the five lemma, a map of pairs `(X, A) → (Y, B)` that induces
isomorphisms on the unoriented bordism groups of `X` and of `A` induces isomorphisms on those of the
pairs. In particular this holds if the maps `X → Y` and `A → B` are homotopy equivalences. The two
homotopy inverses need not be compatible with each other.

## Main results

* `TauCeti.RelBordismGroup.ofAbsolute_bijective`: the group of `X` is that of `(X, A)` if `A` is
  empty.
* `TauCeti.RelBordismGroup.map_bijective`: the five lemma for the exact sequences of two pairs.
* `TauCeti.RelBordismGroup.map_bijective_of_homotopyEquiv`: the case of homotopy equivalences.
* `TauCeti.RelBordismGroup.homeomorphEquiv`: the isomorphism induced by a homeomorphism of pairs.

## References

* P. E. Conner, E. E. Floyd, *Differentiable Periodic Maps*, Springer (1964), Chapter I,
  (5.6), pp. 12–13, for the exact sequence of a pair.
-/

public section

noncomputable section

open Function Set

universe u v w

namespace TauCeti

variable {n : ℕ} {X : Type v} [TopologicalSpace X] {A : Set X}
  {Y : Type w} [TopologicalSpace Y] {B : Set Y}

/-- A homotopy equivalence induces a bijection of bordism groups. The isomorphism is
`TauCeti.BordismGroup.congr`. -/
theorem BordismGroup.map_bijective (e : ContinuousMap.HomotopyEquiv X Y) :
    Bijective (map.{u} (n := n) e.toFun) :=
  (funext (congr_apply e) : ⇑(congr e) = _) ▸ (congr e).bijective

namespace RelBordismGroup

/-- If `A` is empty, then the homomorphism from the bordism group of `X` to that of `(X, A)` is
bijective. For `A = ∅` the isomorphism is `TauCeti.RelBordismGroup.emptyEquiv`. -/
theorem ofAbsolute_bijective (hA : A = ∅) : Bijective (ofAbsolute.{u} n A) := by
  subst hA
  exact (funext emptyEquiv_apply : ⇑(emptyEquiv.{u} n X) = _) ▸ (emptyEquiv.{u} n X).bijective

/-- **Five lemma.** A map of pairs `(X, A) → (Y, B)` that induces isomorphisms from the bordism
groups of `X` to those of `Y` and from those of `A` to those of `B` induces isomorphisms from the
bordism groups of `(X, A)` to those of `(Y, B)`. -/
theorem map_bijective (g : C(X, Y)) (hg : MapsTo g A B)
    (hX : ∀ m, Bijective (BordismGroup.map.{u} (n := m) g))
    (hA : ∀ m, Bijective (BordismGroup.map.{u} (n := m)
      ⟨hg.restrict g A B, g.continuous.restrict hg⟩)) :
    Bijective (map.{u} (n := n) g hg) := by
  let i : C(A, X) := .subtypeVal _
  let j : C(B, Y) := .subtypeVal _
  let r : C(A, B) := ⟨hg.restrict g A B, g.continuous.restrict hg⟩
  have h₁ (m : ℕ) : (BordismGroup.map.{u} (n := m) j).comp (BordismGroup.map r) =
      (BordismGroup.map g).comp
        (BordismGroup.map i) := (BordismGroup.map_comp j r).symm.trans (BordismGroup.map_comp g i)
  have h₂ (m : ℕ) : (ofAbsolute.{u} m B).comp (BordismGroup.map g) =
      (map g hg).comp (ofAbsolute m A) :=
    AddMonoidHom.ext fun a ↦ (map_ofAbsolute g hg a).symm
  cases n with
  | zero =>
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact _ _ _ _ _ _ _ (h₁ 0)
      (h₂ 0) exact_map_ofAbsolute exact_map_ofAbsolute (hA 0).2 (hX 0) ofAbsolute_surjective
      ofAbsolute_surjective
  | succ n =>
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective _ _ _ _ _ _ _
      _ _ _ _ _ _ (h₁ _) (h₂ _) (AddMonoidHom.ext fun a ↦ boundary_map g hg a) (h₁ n)
      exact_map_ofAbsolute exact_ofAbsolute_boundary exact_boundary_map exact_map_ofAbsolute
      exact_ofAbsolute_boundary exact_boundary_map (hA _).2 (hX _) (hA n) (hX n).1

/-- A map of pairs `(X, A) → (Y, B)` for which `X → Y` and `A → B` are homotopy equivalences induces
isomorphisms of bordism groups. -/
theorem map_bijective_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y)
    (e' : ContinuousMap.HomotopyEquiv A B) (h : ∀ a, (e'.toFun a : Y) = e.toFun a) :
    Bijective (map.{u} (n := n) (A := A) (B := B) e.toFun fun a ha ↦
      mem_of_eq_of_mem (h ⟨a, ha⟩).symm (e'.toFun ⟨a, ha⟩).property) := by
  refine map_bijective _ _ (fun m ↦ BordismGroup.map_bijective e) fun m ↦ ?_
  convert BordismGroup.map_bijective.{u} (n := m) e'
  exact funext fun a ↦ Subtype.ext (h a).symm

/-- The isomorphism of bordism groups induced by a homeomorphism of pairs. -/
def homeomorphEquiv (e : X ≃ₜ Y) (h : ∀ x, e x ∈ B ↔ x ∈ A) :
    RelBordismGroup.{u} n X A ≃+ RelBordismGroup.{u} n Y B :=
  .ofBijective (map ⟨e, e.continuous⟩ fun x hx ↦ (h x).2 hx) <|
    map_bijective_of_homotopyEquiv e.toHomotopyEquiv
      (e.subtype fun x ↦ (h x).symm).toHomotopyEquiv fun _ ↦ rfl

/-- The isomorphism of a homeomorphism of pairs is induced by it. -/
@[simp] theorem homeomorphEquiv_apply (e : X ≃ₜ Y) (h : ∀ x, e x ∈ B ↔ x ∈ A)
    (a : RelBordismGroup.{u} n X A) :
    homeomorphEquiv e h a = map ⟨e, e.continuous⟩ (fun x hx ↦ (h x).2 hx) a := (rfl)

end RelBordismGroup

end TauCeti
