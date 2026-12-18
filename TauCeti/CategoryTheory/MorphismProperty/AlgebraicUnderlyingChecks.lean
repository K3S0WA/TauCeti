/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicUnderlying
public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicIdentity

/-!
# Concrete checks for underlying classes

The identity-left algebraic weak factorization system has underlying left class the isomorphisms
and underlying right class all morphisms. On types, the identity on `Bool` is a positive left-class
witness and the unique map from `Bool` to `PUnit` is a positive right-class but negative left-class
witness.
-/

public section

namespace CategoryTheory.MorphismProperty.AlgebraicWFSChecks

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C]

section GenericConsumers

variable {L R : MorphismProperty C} (A : AlgebraicWFS L R)

/-- An arbitrary comonad coalgebra gives a retract of the first factor of its arrow. -/
example (c : A.toComonad.Coalgebra) : RetractArrow c.A.hom (A.fact.i.app c.A) :=
  A.coalgebraRetract c

/-- An arbitrary comonad coalgebra gives left-class membership of its underlying arrow. -/
example (c : A.toComonad.Coalgebra) : A.leftClass c.A.hom :=
  A.leftClass_of_retract c (Retract.refl _)

/-- An arbitrary monad algebra gives a retract of the second factor of its arrow. -/
example (a : A.toMonad.Algebra) : RetractArrow a.A.hom (A.fact.p.app a.A) :=
  A.algebraRetract a

/-- An arbitrary monad algebra gives right-class membership of its underlying arrow. -/
example (a : A.toMonad.Algebra) : A.rightClass a.A.hom :=
  A.rightClass_of_retract a (Retract.refl _)

/-- Every first factor belongs to the left class. -/
example (f : Arrow C) : A.leftClass (A.fact.i.app f) := A.leftClass_i f

/-- Every second factor belongs to the right class. -/
example (f : Arrow C) : A.rightClass (A.fact.p.app f) := A.rightClass_p f

/-- Left-class membership converts to a retract of a first factor. -/
example {X Y : C} {f : X ⟶ Y} (hf : A.leftClass f) : A.fact.leftRetracts f :=
  A.leftRetracts_of_leftClass hf

/-- A retract of a first factor converts to left-class membership. -/
example {X Y : C} {f : X ⟶ Y} (hf : A.fact.leftRetracts f) : A.leftClass f :=
  A.leftClass_of_leftRetracts hf

/-- Right-class membership converts to a retract of a second factor. -/
example {X Y : C} {f : X ⟶ Y} (hf : A.rightClass f) : A.fact.rightRetracts f :=
  A.rightRetracts_of_rightClass hf

/-- A retract of a second factor converts to right-class membership. -/
example {X Y : C} {f : X ⟶ Y} (hf : A.fact.rightRetracts f) : A.rightClass f :=
  A.rightClass_of_rightRetracts hf

end GenericConsumers

/-- The identity-left algebraic system has the isomorphisms as its underlying left class. -/
lemma isomorphismsTopAlgebraicWFS_leftClass :
    (isomorphismsTopAlgebraicWFS (C := C)).leftClass = isomorphisms C := by
  calc
    _ = (isomorphismsTopAlgebraicWFS (C := C)).fact.leftRetracts :=
      (isomorphismsTopAlgebraicWFS (C := C)).leftClass_eq_leftRetracts
    _ = _ := by
      let _ : IsWeakFactorizationSystem (isomorphisms C) ⊤ :=
        isWeakFactorizationSystem_isomorphisms_top
      exact FunctorialFactorizationData.leftRetracts_eq_of_wfs
        (isomorphismsTopAlgebraicWFS (C := C)).fact

/-- The identity-left algebraic system has all morphisms as its underlying right class. -/
lemma isomorphismsTopAlgebraicWFS_rightClass :
    (isomorphismsTopAlgebraicWFS (C := C)).rightClass = ⊤ := by
  calc
    _ = (isomorphismsTopAlgebraicWFS (C := C)).fact.rightRetracts :=
      (isomorphismsTopAlgebraicWFS (C := C)).rightClass_eq_rightRetracts
    _ = _ := by
      let _ : IsWeakFactorizationSystem (isomorphisms C) ⊤ :=
        isWeakFactorizationSystem_isomorphisms_top
      exact FunctorialFactorizationData.rightRetracts_eq_of_wfs
        (isomorphismsTopAlgebraicWFS (C := C)).fact

section TypeZero

local notation "A₀" => isomorphismsTopAlgebraicWFS (C := Type 0)
local notation "f₀" => AccessibleWFSChecks.boolUnitArrow

/-- The realized middle object of the concrete nonidentity arrow is `Bool`. -/
@[simp]
lemma boolUnit_realizedData_Z_obj : (A₀).realizedData.Z.obj f₀ = Bool := rfl

/-- The realized first factor of the concrete nonidentity arrow is the identity on `Bool`. -/
@[simp]
lemma boolUnit_realizedData_i_app : (A₀).realizedData.i.app f₀ = 𝟙 Bool := rfl

/-- The realized second factor of the concrete nonidentity arrow is the original map. -/
@[simp]
lemma boolUnit_realizedData_p_app : (A₀).realizedData.p.app f₀ = (f₀).hom := rfl

/-- The identity on `Bool` is the exhibited first factor, hence belongs to the left class. -/
lemma boolIdentity_leftClass : (A₀).leftClass (𝟙 Bool) :=
  (A₀).realizedData.hi f₀

/-- The unique map from `Bool` to `PUnit` is the exhibited second factor, hence belongs to the
right class. -/
lemma boolUnit_rightClass : (A₀).rightClass (f₀).hom :=
  (A₀).realizedData.hp f₀

/-- The identity function on `Bool` computes at `false`. -/
@[simp]
lemma boolIdentity_hom_false : (𝟙 Bool : Bool ⟶ Bool) false = false := rfl

/-- The identity function on `Bool` computes at `true`. -/
@[simp]
lemma boolIdentity_hom_true : (𝟙 Bool : Bool ⟶ Bool) true = true := rfl

/-- The nonidentity function from `Bool` to `PUnit` computes at `false`. -/
@[simp]
lemma boolUnitArrow_hom_false : (f₀).hom false = PUnit.unit := rfl

/-- The nonidentity function from `Bool` to `PUnit` computes at `true`. -/
@[simp]
lemma boolUnitArrow_hom_true : (f₀).hom true = PUnit.unit := rfl

/-- The unique map from `Bool` to `PUnit` is not an isomorphism, so it does not belong to the
underlying left class of the identity-left algebraic system. -/
theorem boolUnit_not_leftClass : ¬ (A₀).leftClass (f₀).hom := by
  rw [isomorphismsTopAlgebraicWFS_leftClass]
  intro h
  have hb : Function.Bijective (f₀).hom := isIso_iff_bijective (f₀).hom |>.mp h
  have heq : false = true := hb.injective (by rfl)
  exact Bool.false_ne_true heq

/-- Left membership for the concrete nonidentity arrow is equivalent to the false proposition. -/
theorem boolUnit_leftClass_iff_false : (A₀).leftClass (f₀).hom ↔ False :=
  ⟨fun h ↦ boolUnit_not_leftClass h, False.elim⟩

end TypeZero

end CategoryTheory.MorphismProperty.AlgebraicWFSChecks
