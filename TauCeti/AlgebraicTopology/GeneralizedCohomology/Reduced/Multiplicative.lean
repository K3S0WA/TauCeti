/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GeneralizedCohomology.Reduced.CohomologyTheory
public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.SmashMonoidal
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Ring.NegOnePow

/-!
# Multiplicative reduced cohomology theories

A **multiplicative structure** on a reduced cohomology theory `E` with values in abelian groups
(`TauCeti.ReducedCohomologyTheory.MultiplicativeStructure`) consists of natural biadditive external
products `Eᵖ(X) × E^q(Y) → E^{p+q}(X ∧ Y)` which are associative, unital, graded commutative and
compatible with suspension. The product is indexed by a proof of `p + q = n`, so that no statement
contains a transport along an equality of degrees.

## Signs

Write `λ : ΣX ∧ Y ≅ Σ(X ∧ Y)` and `ρ : X ∧ ΣY ≅ Σ(X ∧ Y)` for the isomorphisms which move the
suspension coordinate out (`TauCeti.PointedCWHomotopyCat.suspTensorIso`,
`TauCeti.PointedCWHomotopyCat.tensorSuspIso`), `τ` for the exchange of factors, and `σ` for the
suspension isomorphism. For `a` of degree `p` and `b` of degree `q` the laws are

* `a × b = (-1)^{pq} τ^*(b × a)`,
* `σ(a) × b = λ^* σ(a × b)`,
* `a × σ(b) = (-1)^p ρ^* σ(a × b)`.

The third follows from the first two, since `ρ` is `λ` conjugated by `τ` and
`p (q + 1) + p q ≡ p` modulo `2`. It is therefore not a field of the structure but the theorem
`TauCeti.ReducedCohomologyTheory.MultiplicativeStructure.cross_suspension`. Computing
`σ(a) × σ(b)` in two ways, the exchange of the two suspension coordinates acts by `-1` on
`σσ(a × b)`; this is where the sign `(-1)^p` comes from.

## Main declarations

In the namespace `TauCeti.ReducedCohomologyTheory`:

* `pull` and `susp`: the pullback and the suspension isomorphism on elements;
* `MultiplicativeStructure`: a multiplicative structure;
* `MultiplicativeStructure.cross_one`: the right unit law;
* `MultiplicativeStructure.cross_suspension`: the suspension law in the second variable;
* `MultiplicativeStructure.interchange`: `(a × b) × (c × d) = (-1)^{qr} (a × c) × (b × d)`;
* `MultiplicativeStructure.pull_suspensionSwap_susp_susp_cross`: the exchange of two suspension
  coordinates acts by `-1` on `σσ(a × b)`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.E (reduced
  cohomology theories on pointed CW complexes) and Section 3.2 (cross products).
-/

public section

noncomputable section

universe u v

open CategoryTheory Limits Opposite MonoidalCategory

namespace TauCeti.ReducedCohomologyTheory

open PointedCWHomotopyCat

variable (E : ReducedCohomologyTheory.{u} AddCommGrpCat.{v})

/-- The value `Eⁿ(X)` of a theory with values in abelian groups. -/
abbrev Coh (n : ℤ) (X : PointedCWHomotopyCat.{u}) : Type v := (E.E n).obj (op X)

variable {E} in
/-- The pullback `f^* : Eⁿ(Y) → Eⁿ(X)`. -/
@[expose] def pull {n : ℤ} {X Y : PointedCWHomotopyCat.{u}} (f : X ⟶ Y) :
    E.Coh n Y →+ E.Coh n X := ((E.E n).map f.op).hom

/-- The suspension isomorphism `σ : Eⁿ(X) ≃ Eⁿ⁺¹(ΣX)` on elements. -/
@[expose] def susp {n : ℤ} {X : PointedCWHomotopyCat.{u}} :
    E.Coh n X ≃+ E.Coh (n + 1) (reducedSuspension.obj X) :=
  ((E.suspensionIso n).app (op X)).addCommGroupIsoToAddEquiv

variable {E}

/-- Pullback along the identity is the identity. -/
@[simp]
lemma pull_id {n : ℤ} {X : PointedCWHomotopyCat.{u}} (a : E.Coh n X) : pull (𝟙 X) a = a := by
  simp [pull]

/-- Pullback is contravariantly functorial. -/
lemma pull_pull {n : ℤ} {X Y Z : PointedCWHomotopyCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (a : E.Coh n Z) : pull f (pull g a) = pull (f ≫ g) a := by
  simp [pull]

/-- The suspension isomorphism is natural. -/
lemma susp_pull {n : ℤ} {X Y : PointedCWHomotopyCat.{u}} (f : X ⟶ Y) (a : E.Coh n Y) :
    E.susp (pull f a) = pull (reducedSuspension.map f) (E.susp a) :=
  congr($((E.suspensionIso n).hom.naturality f.op).hom a)

private lemma map_units_smul' {A B : Type*} [AddCommGroup A] [AddCommGroup B] {F : Type*}
    [FunLike F A B] [AddMonoidHomClass F A B] (f : F) (u : ℤˣ) (a : A) : f (u • a) = u • f a := by
  simp [Units.smul_def, map_zsmul]

private lemma units_smul_apply {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (u : ℤˣ) (a : A) : (u • f) a = u • f a := by
  simp [Units.smul_def]

variable (E) in
/-- A **multiplicative structure** on a reduced cohomology theory with values in abelian groups:
natural biadditive external products `Eᵖ(X) × E^q(Y) → Eⁿ(X ∧ Y)` for `p + q = n`, associative,
unital, graded commutative and compatible with the suspension isomorphisms. -/
structure MultiplicativeStructure where
  /-- The external product `a × b`. -/
  cross {p q n : ℤ} (h : p + q = n) {X Y : PointedCWHomotopyCat.{u}} :
    E.Coh p X →+ E.Coh q Y →+ E.Coh n (X ⊗ Y)
  /-- The unit, an element of `E⁰(S⁰)`. -/
  one : E.Coh 0 (𝟙_ PointedCWHomotopyCat.{u})
  /-- Naturality in both variables. -/
  cross_pull {p q n : ℤ} (h : p + q = n) {X X' Y Y' : PointedCWHomotopyCat.{u}} (f : X ⟶ X')
    (g : Y ⟶ Y') (a : E.Coh p X') (b : E.Coh q Y') :
    cross h (pull f a) (pull g b) = pull (f ⊗ₘ g) (cross h a b)
  /-- Associativity. -/
  cross_assoc {p q r m k n : ℤ} (hm : p + q = m) (hn : m + r = n) (hk : q + r = k)
    (hn' : p + k = n) {X Y Z : PointedCWHomotopyCat.{u}} (a : E.Coh p X) (b : E.Coh q Y)
    (c : E.Coh r Z) :
    cross hn (cross hm a b) c = pull (α_ X Y Z).hom (cross hn' a (cross hk b c))
  /-- The left unit law. -/
  one_cross {q : ℤ} {X : PointedCWHomotopyCat.{u}} (a : E.Coh q X) :
    cross (zero_add q) one a = pull (λ_ X).hom a
  /-- Graded commutativity, with the Koszul sign. -/
  cross_comm {p q n : ℤ} (h : p + q = n) (h' : q + p = n) {X Y : PointedCWHomotopyCat.{u}}
    (a : E.Coh p X) (b : E.Coh q Y) :
    cross h a b = (p * q).negOnePow • pull (β_ X Y).hom (cross h' b a)
  /-- The suspension law in the first variable, `σ(a) × b = σ(a × b)`. -/
  suspension_cross {p q n : ℤ} (h : p + q = n) (h' : p + 1 + q = n + 1)
    {X Y : PointedCWHomotopyCat.{u}} (a : E.Coh p X) (b : E.Coh q Y) :
    cross h' (E.susp a) b = pull (suspTensorIso X Y).hom (E.susp (cross h a b))

namespace MultiplicativeStructure

variable (M : E.MultiplicativeStructure) {X Y Z : PointedCWHomotopyCat.{u}}

/-- The right unit law, `a × 1 = a` along `X ∧ S⁰ ≅ X`. -/
lemma cross_one {p : ℤ} (a : E.Coh p X) :
    M.cross (add_zero p) a M.one = pull (ρ_ X).hom a := by
  rw [M.cross_comm _ (zero_add p), M.one_cross, pull_pull, braiding_leftUnitor]
  simp

/-- Naturality of the external product in the first variable. -/
lemma cross_pull_left {p q n : ℤ} (h : p + q = n) (f : X ⟶ Y) (a : E.Coh p Y) (b : E.Coh q Z) :
    M.cross h (pull f a) b = pull (f ▷ Z) (M.cross h a b) := by
  simpa using M.cross_pull h f (𝟙 Z) a b

/-- Naturality of the external product in the second variable. -/
lemma cross_pull_right {p q n : ℤ} (h : p + q = n) (f : X ⟶ Y) (a : E.Coh p Z) (b : E.Coh q Y) :
    M.cross h a (pull f b) = pull (Z ◁ f) (M.cross h a b) := by
  simpa using M.cross_pull h (𝟙 Z) f a b

/-- Associativity of the external product, read from right to left. -/
lemma cross_assoc_symm {p q r m k n : ℤ} (hm : p + q = m) (hn : m + r = n) (hk : q + r = k)
    (hn' : p + k = n) (a : E.Coh p X) (b : E.Coh q Y) (c : E.Coh r Z) :
    M.cross hn' a (M.cross hk b c) = pull (α_ X Y Z).inv (M.cross hn (M.cross hm a b) c) := by
  rw [M.cross_assoc hm hn hk hn', pull_pull, Iso.inv_hom_id, pull_id]

/-- **The interchange law** `(a × b) × (c × d) = (-1)^{qr} (a × c) × (b × d)`, for `|b| = q` and
`|c| = r`, along the exchange of the two middle factors. -/
theorem interchange {W : PointedCWHomotopyCat.{u}} {p q r s i j k l n : ℤ} (hi : p + q = i)
    (hj : r + s = j) (hn : i + j = n) (hk : p + r = k) (hl : q + s = l) (hn' : k + l = n)
    (a : E.Coh p X) (b : E.Coh q Y) (c : E.Coh r Z) (d : E.Coh s W) :
    M.cross hn (M.cross hi a b) (M.cross hj c d) =
      (q * r).negOnePow • pull (tensorμ X Y Z W) (M.cross hn' (M.cross hk a c)
        (M.cross hl b d)) := by
  rw [M.cross_assoc hi hn (k := q + j) rfl (by lia),
    M.cross_assoc_symm (m := q + r) rfl (by lia) hj rfl, M.cross_comm (n := q + r) rfl
      (add_comm _ _),
    map_units_smul' (M.cross _), units_smul_apply, M.cross_pull_left,
    M.cross_assoc (k := l) _ _ hl (by lia), map_units_smul',
    map_units_smul', map_units_smul', M.cross_pull_right, M.cross_pull_right, M.cross_pull_right,
    M.cross_assoc_symm hk hn' _ _ a c]
  simp only [pull_pull, tensorμ]

/-- **The suspension law in the second variable**, `a × σ(b) = (-1)^p σ(a × b)`. -/
theorem cross_suspension {p q n : ℤ} (h : p + q = n) (h' : p + (q + 1) = n + 1)
    (a : E.Coh p X) (b : E.Coh q Y) :
    M.cross h' a (E.susp b) =
      p.negOnePow • pull (tensorSuspIso X Y).hom (E.susp (M.cross h a b)) := by
  rw [M.cross_comm h' (by lia), M.suspension_cross (n := n) (by lia), M.cross_comm h (by lia),
    map_units_smul', map_units_smul', smul_smul, susp_pull, pull_pull, pull_pull, tensorSuspIso,
    ← Int.negOnePow_add]
  congr 1
  · rw [Int.negOnePow_eq_iff]
    exact ⟨0, by ring⟩
  · simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, ← Functor.map_comp,
      SymmetricCategory.symmetry]
    simp

/-- **Consistency of the two suspension laws.** The exchange of the two coordinates of a double
suspension acts by `-1` on the double suspension of an external product. -/
theorem pull_suspensionSwap_susp_susp_cross {p q n : ℤ} (h : p + q = n)
    (a : E.Coh p X) (b : E.Coh q Y) :
    pull (suspensionSwap (X ⊗ Y)) (E.susp (E.susp (M.cross h a b))) =
      -E.susp (E.susp (M.cross h a b)) := by
  have e₁ : M.cross (n := n + 1 + 1) (by lia) (E.susp a) (E.susp b) = _ :=
    M.suspension_cross (by lia : p + (q + 1) = n + 1) _ a (E.susp b)
  have e₂ : M.cross (n := n + 1 + 1) (by lia) (E.susp a) (E.susp b) = _ :=
    M.cross_suspension (by lia : p + 1 + q = n + 1) _ (E.susp a) b
  rw [M.cross_suspension h, map_units_smul', map_units_smul', susp_pull, pull_pull,
    suspTensorIso_hom_comp_map_tensorSuspIso_hom, ← pull_pull, ← pull_pull] at e₁
  rw [M.suspension_cross h, susp_pull, e₁, Int.negOnePow_succ, Units.neg_smul, ← smul_neg]
    at e₂
  replace e₂ := smul_left_cancel _ e₂
  rw [← map_neg, ← map_neg] at e₂
  have hinj {A B : PointedCWHomotopyCat.{u}} (e : A ≅ B) :
      Function.Injective (pull (E := E) (n := n + 1 + 1) e.hom) := fun x y hxy ↦ by
    simpa [pull_pull] using congrArg (pull e.inv) hxy
  exact hinj (reducedSuspension.mapIso (suspTensorIso X Y)) (hinj _ e₂)

end MultiplicativeStructure

end TauCeti.ReducedCohomologyTheory
