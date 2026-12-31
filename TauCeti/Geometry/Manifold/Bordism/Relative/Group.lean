/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Bordism.Group.Basic
public import TauCeti.Geometry.Manifold.Bordism.Relative.Trans
import TauCeti.Geometry.Manifold.Bordism.Relative.Cylinder

/-!
# The unoriented bordism groups of a pair

The `n`-th unoriented bordism group `TauCeti.RelBordismGroup n X A` of a pair `(X, A)` is the set of
compact smooth `n`-manifolds with boundary with a map of pairs to `(X, A)`, up to relative bordism.
Here `A` is any subset of the space `X`. The group is abelian under disjoint union, every element is
its own inverse, and it is a homotopy functor of the pair.

As for `TauCeti.BordismGroup`, the manifolds and the relative bordisms range over those in a
universe `Type u`, and the group lies in `Type (max (u + 1) v)` for `X : Type v`.

## Main definitions

* `TauCeti.RelBordismGroup`, with the class `TauCeti.RelBordismGroup.mk` of a relative cycle.
* `TauCeti.RelBordismGroup.map`: the homomorphism induced by a map of pairs.
* `TauCeti.RelBordismGroup.mapSubtype`: the homomorphism induced by the inclusion of a subspace.
* `TauCeti.RelBordismGroup.ofAbsolute`: the homomorphism from the bordism group of `X` to that of
  `(X, A)`, which regards a closed manifold as a relative cycle.

## Main results

* `TauCeti.RelBordismGroup.add_self`: twice any class is zero.
* `TauCeti.RelBordismGroup.map_eq_of_homotopy`: maps of pairs that are homotopic through maps of
  pairs induce the same homomorphism.
* `TauCeti.RelBordismGroup.mk_eq_zero_of_forall_mem`: a relative cycle that goes to `A` has class
  zero. So the group of `(X, X)` is trivial, and the composition of the homomorphisms from the
  bordism group of `A` to those of `X` and of `(X, A)` is zero.

## References

* P. E. Conner, E. E. Floyd, *Differentiable Periodic Maps*, Springer (1964), Chapter I,
  §4, pp. 10–11, for the oriented bordism groups of a pair and §8, p. 18, for the unoriented ones.
-/

public section

noncomputable section

open Set Topology
open scoped Manifold ContDiff

universe u v w

namespace TauCeti

variable {n : ℕ} {X : Type v} [TopologicalSpace X] {A : Set X}
  {Y : Type w} [TopologicalSpace Y] {B : Set Y}

variable (n X A) in
/-- The `n`-th **unoriented bordism group** of the pair `(X, A)`: compact smooth `n`-manifolds with
boundary in `Type u` with a map of pairs to `(X, A)`, up to relative bordism. -/
def RelBordismGroup : Type (max (u + 1) v) := Quotient (RelBordant.setoid.{u} n X A)

namespace RelBordismGroup

/-- The class of a relative cycle. -/
def mk (s : RelBordismCycle.{u} n X A) : RelBordismGroup.{u} n X A := Quotient.mk _ s

/-- Two relative cycles have the same class exactly when they are relatively bordant. -/
theorem mk_eq_mk_iff {s t : RelBordismCycle.{u} n X A} : mk s = mk t ↔ RelBordant s t :=
  Quotient.eq.trans RelBordant.setoid_r_iff

/-- Every class is the class of a relative cycle. -/
@[elab_as_elim, induction_eliminator]
theorem ind {p : RelBordismGroup.{u} n X A → Prop} (h : ∀ s, p (mk s))
    (a : RelBordismGroup.{u} n X A) : p a :=
  Quotient.ind h a

/-- A function on relative cycles that takes the same value on relatively bordant ones gives a
function on their classes. -/
def lift {α : Sort*} (f : RelBordismCycle.{u} n X A → α) (h : ∀ s t, RelBordant s t → f s = f t)
    (a : RelBordismGroup.{u} n X A) : α :=
  Quotient.lift f (fun s t hst ↦ h s t (RelBordant.setoid_r_iff.1 hst)) a

/-- The value of a lifted function on the class of a relative cycle. -/
@[simp] theorem lift_mk {α : Sort*} (f : RelBordismCycle.{u} n X A → α)
    (h : ∀ s t, RelBordant s t → f s = f t) (s : RelBordismCycle.{u} n X A) :
    lift f h (mk s) = f s :=
  (rfl)

/-- Relative cycles that are diffeomorphic over `X` have the same class. -/
theorem mk_eq_mk_of_diffeomorph {s t : RelBordismCycle.{u} n X A}
    (h : s.M ≃ₘ^∞⟮borderedModel n, borderedModel n⟯ t.M) (hf : ∀ x, t.f (h x) = s.f x) :
    mk s = mk t :=
  mk_eq_mk_iff.2 (relBordant_iff.2 (RelBordism.nonempty_of_diffeomorph h hf))

/-! ### The group structure -/

/-- The zero class is the class of the empty manifold. -/
@[no_expose] instance : Zero (RelBordismGroup.{u} n X A) := ⟨mk (.empty n A)⟩

/-- The sum of two classes is the class of the disjoint union. -/
@[no_expose] instance : Add (RelBordismGroup.{u} n X A) :=
  ⟨Quotient.map₂ RelBordismCycle.sum fun _ _ h _ _ h' ↦
    RelBordant.setoid_r_iff.2 ((RelBordant.setoid_r_iff.1 h).sum (RelBordant.setoid_r_iff.1 h'))⟩

/-- Every class is its own negative. -/
@[no_expose] instance : Neg (RelBordismGroup.{u} n X A) := ⟨id⟩

variable (n A) in
/-- The class of the empty relative cycle is zero. -/
theorem mk_empty : mk (.empty n A) = (0 : RelBordismGroup.{u} n X A) := (rfl)

/-- The class of a disjoint union is the sum of the classes. -/
@[simp] theorem mk_sum (s t : RelBordismCycle.{u} n X A) : mk (s.sum t) = mk s + mk t := (rfl)

/-- Every unoriented relative bordism class is its own negative. -/
@[simp] protected theorem neg_eq (a : RelBordismGroup.{u} n X A) : -a = a := (rfl)

/-- The class of a relative cycle whose manifold is empty is zero. -/
@[simp] theorem mk_eq_zero_of_isEmpty (s : RelBordismCycle.{u} n X A) [IsEmpty s.M] : mk s = 0 :=
  mk_eq_mk_of_diffeomorph (t := .empty n A)
    ⟨Equiv.equivOfIsEmpty _ _, isEmptyElim, isEmptyElim⟩ isEmptyElim

/-- The class of a relative cycle is zero exactly when there is a relative bordism from it to the
empty cycle. -/
theorem mk_eq_zero_iff (s : RelBordismCycle.{u} n X A) :
    mk s = 0 ↔ Nonempty (RelBordism s (.empty n A)) := by
  rw [← mk_empty, mk_eq_mk_iff, relBordant_iff]

/-- **Twice any unoriented relative bordism class is zero.** -/
@[simp] protected theorem add_self (a : RelBordismGroup.{u} n X A) : a + a = 0 := by
  induction a with | _ s
  rw [← mk_sum, mk_eq_zero_iff]
  exact (RelBordism.nonempty_refl s).map (·.toEmpty)

private theorem add_comm' (a b : RelBordismGroup.{u} n X A) : a + b = b + a := by
  induction a with | _ s
  induction b with | _ t
  rw [← mk_sum, ← mk_sum]
  exact mk_eq_mk_of_diffeomorph (.sumComm _ _ _ _) (Sum.rec (fun _ ↦ rfl) fun _ ↦ rfl)

private theorem add_zero' (a : RelBordismGroup.{u} n X A) : a + 0 = a := by
  induction a with | _ s
  rw [← mk_empty, ← mk_sum]
  exact mk_eq_mk_of_diffeomorph (.sumEmpty _ _ _) (Sum.rec (fun _ ↦ rfl) isEmptyElim)

private theorem add_assoc' (a b c : RelBordismGroup.{u} n X A) : a + b + c = a + (b + c) := by
  induction a with | _ r
  induction b with | _ s
  induction c with | _ t
  rw [← mk_sum, ← mk_sum, ← mk_sum, ← mk_sum]
  exact mk_eq_mk_of_diffeomorph (.sumAssoc _ _ _ _ _)
    (Sum.rec (Sum.rec (fun _ ↦ rfl) fun _ ↦ rfl) fun _ ↦ rfl)

-- The body is exposed, unlike those of the instances above, so that the zero, the sum and the
-- negative of this structure are seen to be those of the lemmas above.
/-- Unoriented relative bordism classes form an abelian group under disjoint union. -/
instance : AddCommGroup (RelBordismGroup.{u} n X A) where
  add_assoc := by exact add_assoc'
  zero_add := by exact fun a ↦ (add_comm' 0 a).trans (add_zero' a)
  add_zero := by exact add_zero'
  add_comm := by exact add_comm'
  neg_add_cancel := by exact RelBordismGroup.add_self
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- A relative cycle all of which goes to `A` has class zero. -/
theorem mk_eq_zero_of_forall_mem (s : RelBordismCycle.{u} n X A) (hs : ∀ x, s.f x ∈ A) :
    mk s = 0 :=
  (mk_eq_zero_iff s).2 ((RelBordism.nonempty_refl s).map (·.absorbRight hs))

/-- For `A = X` every relative bordism group is trivial. -/
instance : Subsingleton (RelBordismGroup.{u} n X univ) :=
  subsingleton_of_forall_eq 0 <| ind fun s ↦ mk_eq_zero_of_forall_mem s fun _ ↦ mem_univ _

/-! ### Functoriality -/

/-- The homomorphism of relative bordism groups induced by a map of pairs. -/
def map (g : C(X, Y)) (hg : MapsTo g A B) :
    RelBordismGroup.{u} n X A →+ RelBordismGroup.{u} n Y B where
  toFun := lift (fun s ↦ mk (s.map g hg)) fun _ _ h ↦ mk_eq_mk_iff.2 (h.map g hg)
  map_zero' := by rw [← mk_empty, lift_mk, RelBordismCycle.map_empty, mk_empty]
  map_add' a b := by
    induction a with | _ s
    induction b with | _ t
    rw [← mk_sum, lift_mk, lift_mk, lift_mk, RelBordismCycle.map_sum, mk_sum]

/-- The homomorphism induced by a map of pairs sends the class of `M → X` to that of
`M → X → Y`. -/
@[simp] theorem map_mk (g : C(X, Y)) (hg : MapsTo g A B) (s : RelBordismCycle.{u} n X A) :
    map g hg (mk s) = mk (s.map g hg) := (rfl)

/-- The identity induces the identity. -/
@[simp] theorem map_id (hg : MapsTo (ContinuousMap.id X) A A) :
    map (.id X) hg = .id (RelBordismGroup.{u} n X A) := by
  ext a
  induction a with | _ s
  rw [map_mk, RelBordismCycle.map_id, AddMonoidHom.id_apply]

/-- A composition of maps of pairs induces the composition of the induced homomorphisms. -/
theorem map_comp {Z : Type*} [TopologicalSpace Z] {C : Set Z} (h : C(Y, Z)) (hh : MapsTo h B C)
    (g : C(X, Y)) (hg : MapsTo g A B) :
    map (h.comp g) (hh.comp hg) = (map h hh).comp (map.{u} (n := n) g hg) := by
  ext a
  induction a with | _ s
  simp [RelBordismCycle.map_comp h hh g hg]

/-- Applying two induced homomorphisms in turn is applying the homomorphism induced by any map of
pairs that agrees with the composition. -/
theorem map_map {Z : Type*} [TopologicalSpace Z] {C : Set Z} {h : C(Y, Z)} {hh : MapsTo h B C}
    {g : C(X, Y)} {hg : MapsTo g A B} {k : C(X, Z)} {hk : MapsTo k A C} (e : ∀ x, h (g x) = k x)
    (a : RelBordismGroup.{u} n X A) : map h hh (map g hg a) = map k hk a := by
  obtain rfl : h.comp g = k := ContinuousMap.ext e
  exact (DFunLike.congr_fun (map_comp h hh g hg) a).symm

/-- The homomorphism from the bordism group of `(S, S ∩ A)` to that of `(X, A)` induced by the
inclusion of `S`. In Lean the subset `S ∩ A` of the space `S` is the preimage of `A` in `S`. -/
def mapSubtype (S A : Set X) :
    RelBordismGroup.{u} n S (Subtype.val ⁻¹' A) →+ RelBordismGroup.{u} n X A :=
  map (.subtypeVal S) fun _ hx ↦ hx

/-- The homomorphism `mapSubtype` is induced by the inclusion, as a map of pairs. -/
theorem mapSubtype_apply {S : Set X} (a : RelBordismGroup.{u} n S (Subtype.val ⁻¹' A)) :
    mapSubtype S A a = map (.subtypeVal S) (fun _ hx ↦ hx) a := (rfl)

/-- The homomorphism `mapSubtype` on the class of a relative cycle. -/
@[simp] theorem mapSubtype_mk {S : Set X} (s : RelBordismCycle.{u} n S (Subtype.val ⁻¹' A)) :
    mapSubtype S A (mk s) = mk (s.map (.subtypeVal S) fun _ hx ↦ hx) :=
  map_mk _ _ s

/-- The homomorphism `mapSubtype` is natural. -/
theorem mapSubtype_map {S : Set X} {T : Set Y} (g : C(X, Y)) (hS : MapsTo g S T)
    (hg : MapsTo g A B) (a : RelBordismGroup.{u} n S (Subtype.val ⁻¹' A)) :
    mapSubtype T B (map ⟨hS.restrict g S T, g.continuous.restrict hS⟩ (fun _ hx ↦ hg hx) a) =
      map g hg (mapSubtype S A a) := by
  induction a with | _ s
  exact (congrArg _ (map_mk _ _ s)).trans <| (mapSubtype_mk _).trans <|
    (map_mk g hg _).symm.trans (congrArg _ (mapSubtype_mk s).symm)

/-- **Homotopy invariance.** Maps of pairs that are homotopic through maps of pairs induce the same
homomorphism. -/
theorem map_eq_of_homotopy {g h : C(X, Y)} (hg : MapsTo g A B) (hh : MapsTo h A B)
    (H : g.Homotopy h) (hH : ∀ τ : unitInterval, ∀ x ∈ A, H (τ, x) ∈ B) :
    map.{u} (n := n) g hg = map h hh := by
  ext a
  induction a with | _ s
  rw [map_mk, map_mk, mk_eq_mk_iff, relBordant_iff]
  exact RelBordism.nonempty_of_homotopy (.refl _ _ _) (H.comp (.refl s.f))
    fun τ x hx ↦ hH τ _ (s.mapsTo_boundary hx)

/-! ### Closed manifolds as relative cycles -/

/-- The disjoint union of two closed manifolds, as a relative cycle, has the sum of their
classes. -/
private theorem mk_ofBordismCycle_sum (s t : BordismCycle.{u} n X) :
    mk (.ofBordismCycle A (s.sum t)) = mk (.ofBordismCycle A s) + mk (.ofBordismCycle A t) := by
  let e := RelBordismCycle.ofBordismCycleDiffeomorph A (s.sum t)
  let es := RelBordismCycle.ofBordismCycleDiffeomorph A s
  let et := RelBordismCycle.ofBordismCycleDiffeomorph A t
  have h : ContMDiff (𝓡 n) (borderedModel n) ∞ (Sum.map es.symm et.symm) :=
    (ContMDiff.inl.comp es.symm.contMDiff).sumElim (ContMDiff.inr.comp et.symm.contMDiff)
  have h' : ContMDiff (borderedModel n) (𝓡 n) ∞ (Sum.map es et) :=
    (ContMDiff.inl.comp es.contMDiff).sumElim (ContMDiff.inr.comp et.contMDiff)
  rw [← mk_sum]
  refine mk_eq_mk_of_diffeomorph
    ⟨e.toEquiv.trans (es.toEquiv.sumCongr et.toEquiv).symm, h.comp e.contMDiff,
      e.symm.contMDiff.comp h'⟩ fun x ↦ ?_
  rw [RelBordismCycle.ofBordismCycle_f_apply]
  suffices ∀ y, Sum.elim (RelBordismCycle.ofBordismCycle A s).f
      (RelBordismCycle.ofBordismCycle A t).f
      (Sum.map es.symm et.symm y) = (s.sum t).f y from this (e x)
  rintro (y | y) <;> simp [es, et]

variable (n A) in
/-- The homomorphism from the bordism group of `X` to that of `(X, A)`. It regards a closed manifold
as a relative cycle, with empty boundary. -/
def ofAbsolute : BordismGroup.{u} n X →+ RelBordismGroup.{u} n X A :=
  AddMonoidHom.mk' (BordismGroup.lift (fun s ↦ mk (.ofBordismCycle A s)) fun _ _ h ↦
      mk_eq_mk_iff.2 ((bordant_iff.1 h).elim fun b ↦ (RelBordism.ofBordism A b).relBordant))
    fun a b ↦ by
    induction a with | _ s
    induction b with | _ t
    rw [← BordismGroup.mk_sum, BordismGroup.lift_mk, BordismGroup.lift_mk, BordismGroup.lift_mk]
    exact mk_ofBordismCycle_sum s t

/-- The class of a closed manifold in the bordism group of `(X, A)`. -/
@[simp] theorem ofAbsolute_mk (s : BordismCycle.{u} n X) :
    ofAbsolute n A (.mk s) = mk (.ofBordismCycle A s) := BordismGroup.lift_mk _ _ s

/-- Regarding closed manifolds as relative cycles is natural in the pair. -/
theorem map_ofAbsolute (g : C(X, Y)) (hg : MapsTo g A B) (a : BordismGroup.{u} n X) :
    map g hg (ofAbsolute n A a) = ofAbsolute n B (BordismGroup.map g a) := by
  induction a with | _ s
  simp [RelBordismCycle.map_ofBordismCycle]

/-- The homomorphism `mapSubtype` on the class of a closed manifold over `S`. -/
@[simp] theorem mapSubtype_ofAbsolute {S : Set X} (a : BordismGroup.{u} n S) :
    mapSubtype S A (ofAbsolute n _ a) = ofAbsolute n A (BordismGroup.map (.subtypeVal S) a) :=
  map_ofAbsolute _ _ a

/-- The image in the bordism group of `(X, A)` of a class that comes from `A` is zero. -/
@[simp] theorem ofAbsolute_map_subtypeVal (a : BordismGroup.{u} n A) :
    ofAbsolute n A (BordismGroup.map (.subtypeVal A) a) = 0 := by
  induction a with | _ s
  rw [BordismGroup.map_mk, ofAbsolute_mk]
  exact mk_eq_zero_of_forall_mem _ fun x ↦ by
    rw [RelBordismCycle.ofBordismCycle_f_apply]; exact Subtype.property _

end RelBordismGroup

end TauCeti
