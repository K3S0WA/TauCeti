/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.Algebraic
public import TauCeti.CategoryTheory.MorphismProperty.Realization
public import Mathlib.CategoryTheory.Monad.Algebra

/-!
# The weak factorization system underlying an algebraic one

The left class of an algebraic weak factorization system consists of retracts of arrows carrying
a coalgebra for its first-factor comonad. The right class consists of retracts of arrows carrying
an algebra for its second-factor monad. Forgetting the higher coherence equations identifies
these structures with coalgebras and algebras for the underlying copointed and pointed
endofunctors, so the given functorial factorization realizes a weak factorization system.
-/

public section

namespace CategoryTheory.MorphismProperty.AlgebraicWFS

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  (A : AlgebraicWFS L R)

/-- The underlying left class: retracts of arrows carrying a coalgebra for the first-factor
comonad. -/
@[expose]
def leftClass : MorphismProperty C := fun _ _ f =>
  ∃ c : A.toComonad.Coalgebra, Nonempty (RetractArrow f c.A.hom)

/-- The underlying right class: retracts of arrows carrying an algebra for the second-factor
monad. -/
@[expose]
def rightClass : MorphismProperty C := fun _ _ f =>
  ∃ a : A.toMonad.Algebra, Nonempty (RetractArrow f a.A.hom)

/-- Membership in the underlying left class is a comonad coalgebra together with a retract. -/
lemma mem_leftClass_iff {X Y : C} (f : X ⟶ Y) :
    A.leftClass f ↔ ∃ c : A.toComonad.Coalgebra, Nonempty (RetractArrow f c.A.hom) := Iff.rfl

/-- Membership in the underlying right class is a monad algebra together with a retract. -/
lemma mem_rightClass_iff {X Y : C} (f : X ⟶ Y) :
    A.rightClass f ↔ ∃ a : A.toMonad.Algebra, Nonempty (RetractArrow f a.A.hom) := Iff.rfl

/-- A retract of a comonad coalgebra's underlying arrow belongs to the left class. -/
lemma leftClass_of_retract {X Y : C} {f : X ⟶ Y} (c : A.toComonad.Coalgebra)
    (h : RetractArrow f c.A.hom) : A.leftClass f := ⟨c, ⟨h⟩⟩

/-- A retract of a monad algebra's underlying arrow belongs to the right class. -/
lemma rightClass_of_retract {X Y : C} {f : X ⟶ Y} (a : A.toMonad.Algebra)
    (h : RetractArrow f a.A.hom) : A.rightClass f := ⟨a, ⟨h⟩⟩

/-- Eliminate left-class membership into its coalgebra and retract witnesses. -/
lemma exists_coalgebra_of_mem_leftClass {X Y : C} {f : X ⟶ Y} (hf : A.leftClass f) :
    ∃ c : A.toComonad.Coalgebra, Nonempty (RetractArrow f c.A.hom) := hf

/-- Eliminate right-class membership into its algebra and retract witnesses. -/
lemma exists_algebra_of_mem_rightClass {X Y : C} {f : X ⟶ Y} (hf : A.rightClass f) :
    ∃ a : A.toMonad.Algebra, Nonempty (RetractArrow f a.A.hom) := hf

/-- Forget the coassociativity equation of a comonad coalgebra. -/
@[expose]
def toCopointedCoalgebra (c : A.toComonad.Coalgebra) :
    CopointedEndofunctor.Coalgebra A.lFun A.copoint where
  obj := c.A
  str := c.a
  counit := c.counit

/-- Forget the associativity equation of a monad algebra. -/
@[expose]
def toPointedAlgebra (a : A.toMonad.Algebra) :
    PointedEndofunctor.Algebra A.rFun A.point where
  obj := a.A
  str := a.a
  unit := a.unit

@[simp]
lemma toCopointedCoalgebra_obj (c : A.toComonad.Coalgebra) :
    (toCopointedCoalgebra A c).obj = c.A := rfl

@[simp]
lemma toCopointedCoalgebra_str (c : A.toComonad.Coalgebra) :
    (toCopointedCoalgebra A c).str = c.a := rfl

@[simp]
lemma toPointedAlgebra_obj (a : A.toMonad.Algebra) :
    (toPointedAlgebra A a).obj = a.A := rfl

@[simp]
lemma toPointedAlgebra_str (a : A.toMonad.Algebra) :
    (toPointedAlgebra A a).str = a.a := rfl

/-- The underlying arrow of a comonad coalgebra is a retract of its first factor. -/
@[expose]
def coalgebraRetract (c : A.toComonad.Coalgebra) :
    RetractArrow c.A.hom (A.fact.i.app c.A) where
  i := c.a
  r := A.fact.copoint.app c.A
  retract := c.counit

/-- The underlying arrow of a monad algebra is a retract of its second factor. -/
@[expose]
def algebraRetract (a : A.toMonad.Algebra) :
    RetractArrow a.A.hom (A.fact.p.app a.A) where
  i := A.fact.point.app a.A
  r := a.a
  retract := a.unit

/-- The canonical cofree coalgebra on an arrow, regarded as data on its first factor. -/
@[expose]
def firstFactorCoalgebra (f : Arrow C) : A.toComonad.Coalgebra :=
  A.toComonad.cofree.obj f

/-- The canonical free algebra on an arrow, regarded as data on its second factor. -/
@[expose]
def secondFactorAlgebra (f : Arrow C) : A.toMonad.Algebra :=
  A.toMonad.free.obj f

@[simp]
lemma firstFactorCoalgebra_A (f : Arrow C) :
    (firstFactorCoalgebra A f).A = A.fact.lFun.obj f := rfl

@[simp]
lemma firstFactorCoalgebra_A_hom (f : Arrow C) :
    (firstFactorCoalgebra A f).A.hom = A.fact.i.app f := rfl

@[simp]
lemma secondFactorAlgebra_A (f : Arrow C) :
    (secondFactorAlgebra A f).A = A.fact.rFun.obj f := rfl

@[simp]
lemma secondFactorAlgebra_A_hom (f : Arrow C) :
    (secondFactorAlgebra A f).A.hom = A.fact.p.app f := rfl

/-- The identity retract exhibits a first factor as the underlying cofree-coalgebra arrow. -/
@[expose]
def firstFactorRetract (f : Arrow C) :
    RetractArrow (A.fact.i.app f) (firstFactorCoalgebra A f).A.hom :=
  Retract.refl _

/-- The identity retract exhibits a second factor as the underlying free-algebra arrow. -/
@[expose]
def secondFactorRetract (f : Arrow C) :
    RetractArrow (A.fact.p.app f) (secondFactorAlgebra A f).A.hom :=
  Retract.refl _

/-- Every specified first factor belongs to the underlying left class. -/
lemma leftClass_i (f : Arrow C) : A.leftClass (A.fact.i.app f) :=
  leftClass_of_retract A (firstFactorCoalgebra A f) (firstFactorRetract A f)

/-- Every specified second factor belongs to the underlying right class. -/
lemma rightClass_p (f : Arrow C) : A.rightClass (A.fact.p.app f) :=
  rightClass_of_retract A (secondFactorAlgebra A f) (secondFactorRetract A f)

/-- Every coalgebra's underlying arrow is a retract of a first factor. -/
lemma leftRetracts_of_coalgebra (c : A.toComonad.Coalgebra) :
    A.fact.leftRetracts c.A.hom :=
  A.fact.leftRetracts_of_retract c.A (coalgebraRetract A c)

/-- Every algebra's underlying arrow is a retract of a second factor. -/
lemma rightRetracts_of_algebra (a : A.toMonad.Algebra) :
    A.fact.rightRetracts a.A.hom :=
  A.fact.rightRetracts_of_retract a.A (algebraRetract A a)

/-- The underlying left class is exactly the class of retracts of first factors. -/
theorem leftClass_eq_leftRetracts : A.leftClass = A.fact.leftRetracts := by
  funext X Y f
  apply propext
  constructor
  · rintro ⟨c, ⟨h⟩⟩
    exact A.fact.leftRetracts_of_retract c.A (h.trans (coalgebraRetract A c))
  · intro hf
    obtain ⟨g, hg⟩ := (A.fact.mem_leftRetracts_iff f).mp hf
    exact ⟨firstFactorCoalgebra A g, hg⟩

/-- The underlying right class is exactly the class of retracts of second factors. -/
theorem rightClass_eq_rightRetracts : A.rightClass = A.fact.rightRetracts := by
  funext X Y f
  apply propext
  constructor
  · rintro ⟨a, ⟨h⟩⟩
    exact A.fact.rightRetracts_of_retract a.A (h.trans (algebraRetract A a))
  · intro hf
    obtain ⟨g, hg⟩ := (A.fact.mem_rightRetracts_iff f).mp hf
    exact ⟨secondFactorAlgebra A g, hg⟩

/-- The left-class/retract-class membership equivalence in the forward direction. -/
lemma leftRetracts_of_leftClass {X Y : C} {f : X ⟶ Y} (hf : A.leftClass f) :
    A.fact.leftRetracts f := by
  rw [← leftClass_eq_leftRetracts A]
  exact hf

/-- The left-class/retract-class membership equivalence in the reverse direction. -/
lemma leftClass_of_leftRetracts {X Y : C} {f : X ⟶ Y} (hf : A.fact.leftRetracts f) :
    A.leftClass f := by
  rw [leftClass_eq_leftRetracts A]
  exact hf

/-- The right-class/retract-class membership equivalence in the forward direction. -/
lemma rightRetracts_of_rightClass {X Y : C} {f : X ⟶ Y} (hf : A.rightClass f) :
    A.fact.rightRetracts f := by
  rw [← rightClass_eq_rightRetracts A]
  exact hf

/-- The right-class/retract-class membership equivalence in the reverse direction. -/
lemma rightClass_of_rightRetracts {X Y : C} {f : X ⟶ Y} (hf : A.fact.rightRetracts f) :
    A.rightClass f := by
  rw [rightClass_eq_rightRetracts A]
  exact hf

/-- The given factorization, with its two underlying algebraic classes. -/
@[expose]
def realizedData : FunctorialFactorizationData A.leftClass A.rightClass where
  Z := A.fact.Z
  i := A.fact.i
  p := A.fact.p
  fac := A.fact.fac
  hi := leftClass_i A
  hp := rightClass_p A

@[simp]
lemma realizedData_Z : (realizedData A).Z = A.fact.Z := rfl

@[simp]
lemma realizedData_i : (realizedData A).i = A.fact.i := rfl

@[simp]
lemma realizedData_p : (realizedData A).p = A.fact.p := rfl

@[simp]
lemma realizedData_fac : (realizedData A).fac = A.fact.fac := rfl

@[simp]
lemma realizedData_fac_app (f : Arrow C) :
    (realizedData A).i.app f ≫ (realizedData A).p.app f = f.hom := A.fact.fac_app

/-- Named first-factor membership exhibited by the realized factorization. -/
lemma realizedData_hi (f : Arrow C) : A.leftClass (A.fact.i.app f) :=
  (realizedData A).hi f

/-- Named second-factor membership exhibited by the realized factorization. -/
lemma realizedData_hp (f : Arrow C) : A.rightClass (A.fact.p.app f) :=
  (realizedData A).hp f

/-- Every first factor carries the cofree coalgebra after forgetting coassociativity. -/
theorem hasFirstFactorCoalgebra : A.fact.HasFirstFactorCoalgebra := by
  apply A.fact.hasFirstFactorCoalgebra_of
  intro f
  exact ⟨toCopointedCoalgebra A (firstFactorCoalgebra A f), rfl⟩

/-- Every second factor carries the free algebra after forgetting associativity. -/
theorem hasSecondFactorAlgebra : A.fact.HasSecondFactorAlgebra := by
  apply A.fact.hasSecondFactorAlgebra_of
  intro f
  exact ⟨toPointedAlgebra A (secondFactorAlgebra A f), rfl⟩

/-- The underlying classes of an algebraic weak factorization system form a weak factorization
system, realized by the given functorial factorization. -/
theorem isWeakFactorizationSystem (A : AlgebraicWFS L R) :
    IsWeakFactorizationSystem A.leftClass A.rightClass := by
  rw [leftClass_eq_leftRetracts A, rightClass_eq_rightRetracts A]
  exact A.fact.isWeakFactorizationSystem_realized
    (hasFirstFactorCoalgebra A) (hasSecondFactorAlgebra A)

end CategoryTheory.MorphismProperty.AlgebraicWFS
