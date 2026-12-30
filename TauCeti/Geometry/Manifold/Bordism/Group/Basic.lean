/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.Geometry.Manifold.Bordism.Trans

/-!
# The unoriented bordism groups of a space

The `n`-th unoriented bordism group `TauCeti.BordismGroup n X` of a space `X` is the set of closed
smooth `n`-manifolds with a continuous map to `X`, up to bordism. It is an abelian group under
disjoint union in which every element is its own inverse, and a homotopy functor of `X`.

The manifolds, and the bordisms between them, range over all those in a universe `Type u`. For
`X : Type v` the group therefore lies in `Type (max (u + 1) v)`. It is not proved here that it has a
model in `Type v` that does not depend on `u`.

## Main definitions

* `TauCeti.BordismGroup`, with the class `TauCeti.BordismGroup.mk` of a cycle.
* `TauCeti.BordismGroup.map`: the homomorphism induced by a continuous map.
* `TauCeti.BordismGroup.congr`: the isomorphism induced by a homotopy equivalence.

## Main results

* `TauCeti.BordismGroup.mk_eq_zero_iff`: the class of `M` is zero exactly when `M` is the boundary
  of a compact manifold, compatibly with the maps to `X`.
* `TauCeti.BordismGroup.add_self`: twice any class is zero.
* `TauCeti.BordismGroup.map_eq_of_homotopic`: homotopic maps induce the same homomorphism.

## References

* J. Milnor, J. Stasheff, *Characteristic Classes*, §17, pp. 200–203, for the groups without a
  map to a space.
* P. E. Conner, E. E. Floyd, *Differentiable Periodic Maps*, Springer (1964), Chapter I, §4 for
  oriented bordism groups of a space and §8 for unoriented ones.
* M. Rothgang, *(unoriented) bordism groups*, a proposal for Mathlib,
  https://github.com/leanprover-community/mathlib4/pull/31350, defines this group as
  `uBordismClass`, with addition by disjoint union, the cycle itself as its negative, and induced
  maps. Some of the group laws, and the composition of bordisms, are left open there.
-/

public section

noncomputable section

open Set Topology
open scoped Manifold ContDiff

universe u v w

namespace TauCeti

variable {n : ℕ} {X : Type v} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y]

variable (n X) in
/-- The `n`-th **unoriented bordism group** of `X`: closed smooth `n`-manifolds in `Type u` with a
continuous map to `X`, up to bordism. -/
def BordismGroup : Type (max (u + 1) v) := Quotient (Bordant.setoid.{u} n X)

namespace BordismGroup

/-- The bordism class of a cycle. -/
def mk (s : BordismCycle.{u} n X) : BordismGroup.{u} n X := Quotient.mk _ s

/-- Two cycles have the same class exactly when they are bordant. -/
theorem mk_eq_mk_iff {s t : BordismCycle.{u} n X} : mk s = mk t ↔ Bordant s t :=
  Quotient.eq.trans Bordant.setoid_r_iff

/-- Every bordism class is the class of a cycle. -/
@[elab_as_elim, induction_eliminator]
theorem ind {p : BordismGroup.{u} n X → Prop} (h : ∀ s, p (mk s)) (a : BordismGroup.{u} n X) :
    p a :=
  Quotient.ind h a

/-- A function on cycles that takes the same value on bordant cycles gives a function on bordism
classes. -/
def lift {α : Sort*} (f : BordismCycle.{u} n X → α) (h : ∀ s t, Bordant s t → f s = f t)
    (a : BordismGroup.{u} n X) : α :=
  Quotient.lift f (fun s t hst ↦ h s t (Bordant.setoid_r_iff.1 hst)) a

/-- The value of a lifted function on the class of a cycle. -/
@[simp] theorem lift_mk {α : Sort*} (f : BordismCycle.{u} n X → α)
    (h : ∀ s t, Bordant s t → f s = f t) (s : BordismCycle.{u} n X) : lift f h (mk s) = f s :=
  (rfl)

/-- Cycles that are diffeomorphic over `X` have the same class. -/
theorem mk_eq_mk_of_diffeomorph {s t : BordismCycle.{u} n X} (h : s.M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ t.M)
    (hf : ∀ x, t.f (h x) = s.f x) : mk s = mk t :=
  mk_eq_mk_iff.2 (Bordism.ofDiffeomorph h hf).bordant

/-! ### The group structure -/

/-- The zero class is the class of the empty manifold. -/
@[no_expose] instance : Zero (BordismGroup.{u} n X) := ⟨mk (.empty n X)⟩

/-- The sum of two classes is the class of the disjoint union. -/
@[no_expose] instance : Add (BordismGroup.{u} n X) :=
  ⟨Quotient.map₂ BordismCycle.sum fun _ _ h _ _ h' ↦
    Bordant.setoid_r_iff.2 ((Bordant.setoid_r_iff.1 h).sum (Bordant.setoid_r_iff.1 h'))⟩

/-- Every class is its own negative. -/
@[no_expose] instance : Neg (BordismGroup.{u} n X) := ⟨id⟩

variable (n X) in
/-- The class of the empty cycle is zero. -/
theorem mk_empty : mk (.empty n X) = (0 : BordismGroup.{u} n X) := (rfl)

/-- The class of a disjoint union is the sum of the classes. -/
@[simp] theorem mk_sum (s t : BordismCycle.{u} n X) : mk (s.sum t) = mk s + mk t := (rfl)

/-- Every unoriented bordism class is its own negative. -/
@[simp] protected theorem neg_eq (a : BordismGroup.{u} n X) : -a = a := (rfl)

/-- The class of a cycle whose manifold is empty is zero. -/
@[simp] theorem mk_eq_zero_of_isEmpty (s : BordismCycle.{u} n X) [IsEmpty s.M] : mk s = 0 :=
  mk_eq_mk_of_diffeomorph (t := .empty n X)
    ⟨Equiv.equivOfIsEmpty _ _, isEmptyElim, isEmptyElim⟩ isEmptyElim

/-- **Twice any unoriented bordism class is zero**: the cylinder on a cycle has two copies of the
cycle as its boundary. -/
@[simp] protected theorem add_self (a : BordismGroup.{u} n X) : a + a = 0 := by
  induction a with | _ s
  rw [← mk_sum, ← mk_empty, mk_eq_mk_iff]
  exact (Bordism.refl s).toEmpty.bordant

private theorem add_comm' (a b : BordismGroup.{u} n X) : a + b = b + a := by
  induction a with | _ s
  induction b with | _ t
  rw [← mk_sum, ← mk_sum]
  exact mk_eq_mk_of_diffeomorph (.sumComm _ _ _ _) (Sum.rec (fun _ ↦ rfl) fun _ ↦ rfl)

private theorem add_zero' (a : BordismGroup.{u} n X) : a + 0 = a := by
  induction a with | _ s
  rw [← mk_empty, ← mk_sum]
  exact mk_eq_mk_of_diffeomorph (.sumEmpty _ _ _) (Sum.rec (fun _ ↦ rfl) isEmptyElim)

private theorem add_assoc' (a b c : BordismGroup.{u} n X) : a + b + c = a + (b + c) := by
  induction a with | _ r
  induction b with | _ s
  induction c with | _ t
  rw [← mk_sum, ← mk_sum, ← mk_sum, ← mk_sum]
  exact mk_eq_mk_of_diffeomorph (.sumAssoc _ _ _ _ _)
    (Sum.rec (Sum.rec (fun _ ↦ rfl) fun _ ↦ rfl) fun _ ↦ rfl)

-- The body is exposed, unlike those of the instances above, so that the zero, the sum and the
-- negative of this structure are seen to be those of the lemmas above.
/-- Unoriented bordism classes form an abelian group under disjoint union. -/
instance : AddCommGroup (BordismGroup.{u} n X) where
  add_assoc := by exact add_assoc'
  zero_add := by exact fun a ↦ (add_comm' 0 a).trans (add_zero' a)
  add_zero := by exact add_zero'
  add_comm := by exact add_comm'
  neg_add_cancel := by exact BordismGroup.add_self
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The class of a cycle `M → X` is zero exactly when the cycle bounds: `M` is diffeomorphic to the
boundary of a compact smooth Hausdorff manifold `W` with a map to `X` that extends that of `M`. -/
theorem mk_eq_zero_iff {s : BordismCycle.{u} n X} : mk s = 0 ↔
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace (n + 1)) W)
      (_ : IsManifold (𝓡∂ (n + 1)) ∞ W) (_ : CompactSpace W) (_ : T2Space W) (F : C(W, X))
      (φ : s.M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ ↥((𝓡∂ (n + 1)).boundary W)), ∀ x, F (φ x) = s.f x := by
  rw [← mk_empty, mk_eq_mk_iff, bordant_iff]
  constructor
  · rintro ⟨B⟩
    exact ⟨B.W, _, _, B.isManifold, B.compactSpace, B.t2Space, B.F,
      (Diffeomorph.sumEmpty (𝓡 n) s.M ∞).symm.trans B.boundaryDiffeomorph, B.F_inl⟩
  · rintro ⟨W, _, _, _, _, _, F, φ, h⟩
    exact ⟨{ W, F
             boundaryDiffeomorph := (Diffeomorph.sumEmpty (𝓡 n) s.M ∞).trans φ
             F_inl := h
             F_inr := isEmptyElim }⟩

/-- The bordism groups of the empty space are zero. -/
instance [IsEmpty X] : Subsingleton (BordismGroup.{u} n X) :=
  subsingleton_of_forall_eq 0 fun a ↦ by
    induction a with | _ s
    have := Function.isEmpty s.f
    exact mk_eq_zero_of_isEmpty s

/-! ### Functoriality -/

/-- The homomorphism of bordism groups induced by a continuous map. -/
def map (g : C(X, Y)) : BordismGroup.{u} n X →+ BordismGroup.{u} n Y where
  toFun := Quotient.map (BordismCycle.map g) fun _ _ h ↦
    Bordant.setoid_r_iff.2 ((Bordant.setoid_r_iff.1 h).map g)
  map_zero' := congrArg mk (BordismCycle.map_empty g)
  map_add' a b := by
    induction a with | _ s
    induction b with | _ t
    exact congrArg mk (BordismCycle.map_sum g s t)

/-- The induced homomorphism sends the class of `f : M → X` to the class of `g ∘ f`. -/
@[simp] theorem map_mk (g : C(X, Y)) (s : BordismCycle.{u} n X) : map g (mk s) = mk (s.map g) :=
  (rfl)

/-- The identity induces the identity. -/
@[simp] theorem map_id : map (.id X) = AddMonoidHom.id (BordismGroup.{u} n X) := by
  ext a
  induction a with | _ s
  simp

/-- A composite of continuous maps induces the composite of the homomorphisms. -/
theorem map_comp {Z : Type*} [TopologicalSpace Z] (h : C(Y, Z)) (g : C(X, Y)) :
    map (h.comp g) = (map h).comp (map g : BordismGroup.{u} n X →+ _) := by
  ext a
  induction a with | _ s
  simp [BordismCycle.map_comp]

/-- **Homotopy invariance.** Homotopic maps induce the same homomorphism of bordism groups. -/
theorem map_eq_of_homotopic {g h : C(X, Y)} (H : g.Homotopic h) :
    (map g : BordismGroup.{u} n X →+ _) = map h := by
  ext a
  induction a with | _ s
  rw [map_mk, map_mk, mk_eq_mk_iff]
  exact H.elim fun H ↦ (Bordism.ofMapHomotopy H s).bordant

/-- A homotopy equivalence induces an isomorphism of bordism groups. -/
def congr (e : ContinuousMap.HomotopyEquiv X Y) : BordismGroup.{u} n X ≃+ BordismGroup.{u} n Y :=
  (map e.toFun).toAddEquiv (map e.invFun)
    (by rw [← map_comp, map_eq_of_homotopic e.left_inv, map_id])
    (by rw [← map_comp, map_eq_of_homotopic e.right_inv, map_id])

/-- The isomorphism of a homotopy equivalence is induced by its map. -/
@[simp] theorem congr_apply (e : ContinuousMap.HomotopyEquiv X Y) (a : BordismGroup.{u} n X) :
    congr e a = map e.toFun a := (rfl)

/-- The inverse isomorphism of a homotopy equivalence is induced by its homotopy inverse. -/
@[simp] theorem congr_symm_apply (e : ContinuousMap.HomotopyEquiv X Y)
    (b : BordismGroup.{u} n Y) : (congr e).symm b = map e.invFun b := (rfl)

end BordismGroup

end TauCeti
