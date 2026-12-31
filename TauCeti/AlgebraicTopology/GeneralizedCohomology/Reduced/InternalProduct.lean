/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GeneralizedCohomology.Reduced.Multiplicative
public import TauCeti.CategoryTheory.Monoidal.Comod.Basic
public import Mathlib.Algebra.DirectSum.Ring
public import Mathlib.Algebra.Module.GradedModule

/-!
# Internal products of a multiplicative reduced cohomology theory

Let `E` be a reduced cohomology theory with a multiplicative structure. If a pointed CW complex `C`
is a comonoid for the smash product, with comultiplication `Δ : C → C ∧ C`, then the products
`a ∪ b = Δ^*(a × b)` make `E*(C)` a graded ring, which is graded commutative if `C` is
cocommutative. If `C` coacts on `N` by `ρ : N → C ∧ N`, then the products `a · x = ρ^*(a × x)`
make `E*(N)` a graded module over `E*(C)`.

For `C = S⁰`, the unit of the smash product, this is the graded ring of coefficients of the theory,
and it acts on `E*(N)` for every `N`
(`TauCeti.ReducedCohomologyTheory.MultiplicativeStructure.coefficientRing`,
`TauCeti.ReducedCohomologyTheory.MultiplicativeStructure.coefficientModule`). Other examples are
an unpointed complex with a disjoint basepoint, with its diagonal, for which `E*(C)` is the
cohomology ring, and its coaction on quotients.

## Main declarations

In the namespace `TauCeti.ReducedCohomologyTheory.MultiplicativeStructure`:

* `act`: the product `Eᵖ(C) × E^q(N) → E^{p+q}(N)` for a comodule `N` over `C`, and `cup`, the case
  `N = C`;
* `gRing`, `gModule`: the graded ring `E*(C)` and the graded module `E*(N)` over it;
* `cup_comm`: graded commutativity;
* `pullRingHom`: a map of comonoids induces a homomorphism of graded rings;
* `Preserves`: multiplicative maps of theories, with `Preserves.map_act`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.2 (the cup product
  as the pullback of the cross product along the diagonal).
-/

public section

noncomputable section

universe u v

open CategoryTheory Limits Opposite MonoidalCategory ComonObj DirectSum

namespace TauCeti

namespace ReducedCohomologyTheory

variable {E : ReducedCohomologyTheory.{u} AddCommGrpCat.{v}}

namespace MultiplicativeStructure

variable (M : E.MultiplicativeStructure) {C D : PointedCWHomotopyCat.{u}} [ComonObj C]
  [ComonObj D]

/-- The product `Eᵖ(C) × E^q(N) → Eⁿ(N)` of a coaction `N → C ∧ N`, for `p + q = n`. -/
@[expose] def act (N : Comod PointedCWHomotopyCat.{u} C) {p q n : ℤ} (h : p + q = n) :
    E.Coh p C →+ E.Coh q N.X →+ E.Coh n N.X :=
  (AddMonoidHom.compHom (pull N.coact)).comp (M.cross h)

lemma act_apply (N : Comod PointedCWHomotopyCat.{u} C) {p q n : ℤ} (h : p + q = n)
    (a : E.Coh p C) (x : E.Coh q N.X) :
    M.act N h a x = pull N.coact (M.cross h a x) := (rfl)

variable (C) in
/-- The unit of `E*(C)`. -/
@[expose] def unit : E.Coh 0 C := pull ε[C] M.one

/-- The internal product `a ∪ b = Δ^*(a × b)` of `E*(C)`. -/
@[expose] def cup {p q n : ℤ} (h : p + q = n) : E.Coh p C →+ E.Coh q C →+ E.Coh n C :=
  (AddMonoidHom.compHom (pull Δ[C])).comp (M.cross h)

lemma cup_apply {p q n : ℤ} (h : p + q = n) (a : E.Coh p C) (b : E.Coh q C) :
    M.cup h a b = pull Δ[C] (M.cross h a b) := (rfl)

/-- The internal product is the action of `C` on itself. -/
lemma act_regular {p q n : ℤ} (h : p + q = n) (a : E.Coh p C) (b : E.Coh q C) :
    M.act (.regular C) h a b = M.cup h a b := (rfl)

/-- The unit of `E*(C)` acts as the identity. -/
lemma unit_act (N : Comod PointedCWHomotopyCat.{u} C) {q : ℤ} (x : E.Coh q N.X) :
    M.act N (zero_add q) (M.unit C) x = x := by
  have h : N.coact ≫ ε[C] ▷ N.X = (λ_ N.X).inv := N.coact_counit
  rw [act_apply, unit, M.cross_pull_left, M.one_cross, pull_pull, pull_pull, h, Iso.inv_hom_id,
    pull_id]

/-- The action is associative, `(a ∪ b) · x = a · (b · x)`. -/
lemma cup_act (N : Comod PointedCWHomotopyCat.{u} C) {p q r m k n : ℤ} (hm : p + q = m)
    (hn : m + r = n) (hk : q + r = k) (hn' : p + k = n) (a : E.Coh p C) (b : E.Coh q C)
    (x : E.Coh r N.X) : M.act N hn (M.cup hm a b) x = M.act N hn' a (M.act N hk b x) := by
  have h : N.coact ≫ Δ[C] ▷ N.X = N.coact ≫ C ◁ N.coact ≫ (α_ C C N.X).inv := N.coact_comul
  rw [act_apply, act_apply, act_apply, cup_apply, M.cross_pull_left, M.cross_assoc hm hn hk hn',
    M.cross_pull_right, pull_pull, pull_pull, pull_pull, h]
  simp

/-- The left unit law of the internal product. -/
lemma unit_cup {q : ℤ} (a : E.Coh q C) : M.cup (zero_add q) (M.unit C) a = a :=
  M.unit_act (.regular C) a

/-- The right unit law of the internal product. -/
lemma cup_unit {p : ℤ} (a : E.Coh p C) : M.cup (add_zero p) a (M.unit C) = a := by
  rw [cup_apply, unit, M.cross_pull_right, M.cross_one, pull_pull, pull_pull, comul_counit,
    Iso.inv_hom_id, pull_id]

/-- The internal product is associative. -/
lemma cup_assoc {p q r m k n : ℤ} (hm : p + q = m) (hn : m + r = n) (hk : q + r = k)
    (hn' : p + k = n) (a : E.Coh p C) (b : E.Coh q C) (c : E.Coh r C) :
    M.cup hn (M.cup hm a b) c = M.cup hn' a (M.cup hk b c) :=
  M.cup_act (.regular C) hm hn hk hn' a b c

/-- **Graded commutativity** of the internal product, `a ∪ b = (-1)^{pq} b ∪ a`. -/
theorem cup_comm [IsCommComonObj C] {p q n : ℤ} (h : p + q = n) (h' : q + p = n)
    (a : E.Coh p C) (b : E.Coh q C) :
    M.cup h a b = (p * q).negOnePow • M.cup h' b a := by
  rw [cup_apply, cup_apply, M.cross_comm h h', Units.smul_def, map_zsmul, pull_pull,
    IsCommComonObj.comul_comm, ← Units.smul_def]

/-- Pullback along a map of comonoids preserves internal products. -/
lemma pull_cup (f : C ⟶ D) [IsComonHom f] {p q n : ℤ} (h : p + q = n) (a : E.Coh p D)
    (b : E.Coh q D) : pull f (M.cup h a b) = M.cup h (pull f a) (pull f b) := by
  rw [cup_apply, cup_apply, M.cross_pull, pull_pull, pull_pull, IsComonHom.hom_comul]

/-- Pullback along a map of comonoids preserves the unit. -/
lemma pull_unit (f : C ⟶ D) [IsComonHom f] : pull f (M.unit D) = M.unit C := by
  rw [unit, pull_pull, IsComonHom.hom_counit, unit]

/-- Two elements of a graded group of a theory are equal if they agree up to the name of the
degree. -/
private lemma mk_eq {X : PointedCWHomotopyCat.{u}} {n n' : ℤ} (e : n = n')
    (f : ∀ k, n = k → E.Coh k X) :
    GradedMonoid.mk (A := fun n ↦ E.Coh n X) n (f n rfl) = ⟨n', f n' e⟩ := by
  subst e; rfl

variable (C) in
/-- **The graded ring** `E*(C)` of a comonoid `C`. -/
@[reducible] def gRing : GRing fun n ↦ E.Coh n C :=
  letI : GradedMonoid.GMul fun n ↦ E.Coh n C := ⟨fun a b ↦ M.cup rfl a b⟩
  letI : GradedMonoid.GOne fun n ↦ E.Coh n C := ⟨M.unit C⟩
  { mul a b := M.cup rfl a b
    mul_zero a := map_zero _
    zero_mul b := by simp
    mul_add a b c := map_add _ _ _
    add_mul a b c := by simp
    one := M.unit C
    one_mul := fun ⟨q, a⟩ ↦
      (mk_eq (zero_add q) fun _ h ↦ M.cup h _ a).trans (congrArg _ (M.unit_cup a))
    mul_one := fun ⟨p, a⟩ ↦
      (mk_eq (add_zero p) fun _ h ↦ M.cup h a _).trans (congrArg _ (M.cup_unit a))
    mul_assoc := fun ⟨p, a⟩ ⟨q, b⟩ ⟨r, c⟩ ↦
      (mk_eq (add_assoc p q r) fun _ h ↦ M.cup h (M.cup rfl a b) c).trans
        (congrArg _ (M.cup_assoc rfl _ rfl rfl a b c))
    natCast n := n • M.unit C
    natCast_zero := zero_smul _ _
    natCast_succ n := succ_nsmul _ n
    intCast n := n • M.unit C
    intCast_ofNat n := natCast_zsmul _ n
    intCast_negSucc_ofNat n := negSucc_zsmul _ n }

/-- **The graded module** `E*(N)` over `E*(C)` given by a coaction `N → C ∧ N`. -/
@[reducible] def gModule (N : Comod PointedCWHomotopyCat.{u} C) :
    letI := M.gRing C
    Gmodule (fun n ↦ E.Coh n C) fun n ↦ E.Coh n N.X :=
  letI := M.gRing C
  { smul := fun a x ↦ M.act N rfl a x
    one_smul := fun ⟨q, x⟩ ↦
      (mk_eq (zero_add q) fun _ h ↦ M.act N h _ x).trans (congrArg _ (M.unit_act N x))
    mul_smul := fun ⟨p, a⟩ ⟨q, b⟩ ⟨r, x⟩ ↦
      (mk_eq (add_assoc p q r) fun _ h ↦ M.act N h (M.cup rfl a b) x).trans
        (congrArg _ (M.cup_act N rfl _ rfl rfl a b x))
    smul_add := fun a b c ↦ map_add _ _ _
    smul_zero := fun a ↦ map_zero _
    add_smul := fun a b c ↦ by simp
    zero_smul := fun b ↦ by simp }

variable (C) in
/-- The ring `⨁ₙ Eⁿ(C)`. -/
@[reducible] def ring : Ring (⨁ n, E.Coh n C) :=
  letI := M.gRing C
  inferInstance

/-- A map of comonoids induces a homomorphism of graded rings. -/
def pullRingHom (f : C ⟶ D) [IsComonHom f] :
    letI := M.ring C
    letI := M.ring D
    (⨁ n, E.Coh n D) →+* ⨁ n, E.Coh n C :=
  letI := M.gRing C
  letI := M.gRing D
  DirectSum.toSemiring (fun n ↦ (DirectSum.of (fun n ↦ E.Coh n C) n).comp (pull f))
    (congrArg (DirectSum.of (fun n ↦ E.Coh n C) 0) (M.pull_unit f))
    fun a b ↦ (congrArg (DirectSum.of (fun n ↦ E.Coh n C) _) (M.pull_cup f rfl a b)).trans
      (DirectSum.of_mul_of _ _).symm

/-- On a homogeneous element the map of cohomology rings is the pullback. -/
@[simp]
lemma pullRingHom_of (f : C ⟶ D) [IsComonHom f] {n : ℤ} (a : E.Coh n D) :
    M.pullRingHom f (DirectSum.of (fun n ↦ E.Coh n D) n a) =
      DirectSum.of (fun n ↦ E.Coh n C) n (pull f a) :=
  letI := M.gRing C
  letI := M.gRing D
  DirectSum.toSemiring_of _ _ _ _ _

/-- Naturality of the action in both variables: a map `g : N → N'` that is compatible with the
coactions along `f : C → D` satisfies `g^*(a · x) = f^* a · g^* x`. -/
lemma pull_act (N : Comod PointedCWHomotopyCat.{u} C) (N' : Comod PointedCWHomotopyCat.{u} D)
    (f : C ⟶ D) (g : N.X ⟶ N'.X) (hg : g ≫ N'.coact = N.coact ≫ (f ⊗ₘ g)) {p q n : ℤ}
    (h : p + q = n) (a : E.Coh p D) (x : E.Coh q N'.X) :
    pull g (M.act N' h a x) = M.act N h (pull f a) (pull g x) := by
  rw [act_apply, act_apply, M.cross_pull, pull_pull, pull_pull, hg]

/-! ### The coefficient ring -/

attribute [local instance] ComonObj.instTensorUnit in
/-- Every pointed CW complex is a comodule over `S⁰`, by the inverse of `S⁰ ∧ X ≅ X`. -/
@[simps] abbrev unitComod (X : PointedCWHomotopyCat.{u}) :
    Comod PointedCWHomotopyCat.{u} (𝟙_ PointedCWHomotopyCat.{u}) where
  X := X
  coact := (λ_ X).inv

attribute [local instance] ComonObj.instTensorUnit in
/-- The **coefficient ring** `E*(S⁰)` of a multiplicative theory. -/
abbrev coefficientRing : GRing fun n ↦ E.Coh n (𝟙_ PointedCWHomotopyCat.{u}) :=
  M.gRing (𝟙_ _)

attribute [local instance] ComonObj.instTensorUnit in
/-- The unit of the coefficient ring is the unit of the multiplicative structure. -/
lemma unit_tensorUnit : M.unit (𝟙_ PointedCWHomotopyCat.{u}) = M.one :=
  pull_id M.one

attribute [local instance] ComonObj.instTensorUnit in
/-- The reduced cohomology `E*(X)` of a pointed CW complex is a **graded module over the
coefficient ring**. -/
abbrev coefficientModule (X : PointedCWHomotopyCat.{u}) :
    letI := M.coefficientRing
    Gmodule (fun n ↦ E.Coh n (𝟙_ PointedCWHomotopyCat.{u})) fun n ↦ E.Coh n X :=
  M.gModule (unitComod X)

attribute [local instance] ComonObj.instTensorUnit in
/-- Pullback along any map is linear over the coefficient ring. -/
lemma pull_act_unitComod {X Y : PointedCWHomotopyCat.{u}} (f : X ⟶ Y) {p q n : ℤ} (h : p + q = n)
    (c : E.Coh p (𝟙_ PointedCWHomotopyCat.{u})) (y : E.Coh q Y) :
    pull f (M.act (unitComod Y) h c y) = M.act (unitComod X) h c (pull f y) := by
  have hf : f ≫ (unitComod Y).coact = (unitComod X).coact ≫ (𝟙 (𝟙_ _) ⊗ₘ f) :=
    (leftUnitor_inv_naturality f).trans (congrArg (_ ≫ ·) (id_tensorHom _ f).symm)
  exact (M.pull_act (unitComod X) (unitComod Y) (𝟙 _) f hf h c y).trans (by rw [pull_id])

/-! ### Maps of theories -/

/-- A map of theories `φ` **preserves** multiplicative structures if `φ(1) = 1` and
`φ(a × b) = φ(a) × φ(b)`. -/
structure Preserves {F : ReducedCohomologyTheory.{u} AddCommGrpCat.{v}} (φ : E ⟶ F)
    (M : E.MultiplicativeStructure) (M' : F.MultiplicativeStructure) : Prop where
  map_one : ((φ.hom 0).app _).hom M.one = M'.one
  map_cross {p q n : ℤ} (h : p + q = n) {X Y : PointedCWHomotopyCat.{u}} (a : E.Coh p X)
    (b : E.Coh q Y) : ((φ.hom n).app (op (X ⊗ Y))).hom (M.cross h a b) =
      M'.cross h (((φ.hom p).app (op X)).hom a) (((φ.hom q).app (op Y)).hom b)

variable {M} in
/-- A multiplicative map of theories commutes with the products of a coaction, in particular with
cup products and with the coefficient actions. -/
lemma Preserves.map_act {F : ReducedCohomologyTheory.{u} AddCommGrpCat.{v}} {φ : E ⟶ F}
    {M' : F.MultiplicativeStructure} (hφ : Preserves φ M M')
    (N : Comod PointedCWHomotopyCat.{u} C) {p q n : ℤ} (h : p + q = n) (a : E.Coh p C)
    (x : E.Coh q N.X) :
    ((φ.hom n).app (op N.X)).hom (M.act N h a x) =
      M'.act N h (((φ.hom p).app (op C)).hom a) (((φ.hom q).app (op N.X)).hom x) := by
  rw [act_apply, act_apply, ← hφ.map_cross]
  exact congr($((φ.hom n).naturality N.coact.op).hom (M.cross h a x))

end MultiplicativeStructure

end ReducedCohomologyTheory

end TauCeti
