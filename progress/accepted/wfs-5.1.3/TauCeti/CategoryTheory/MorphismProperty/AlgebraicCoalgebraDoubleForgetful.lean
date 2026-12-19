/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicCoalgebraDoubleCategory
public import TauCeti.CategoryTheory.DoubleCategory.UnderlyingSquares

/-!
# Forgetting coalgebra structure into commutative squares

For every algebraic weak factorization system, the strict double category of full first-factor
coalgebras has a strict double functor to commutative squares. It is the identity on objects and
horizontal arrows, sends a structured vertical arrow to its underlying morphism, and sends a
compatible cell to its original commutative square. The construction has no coherence,
reconstruction, accessibility, or smallness premise beyond the given algebraic weak factorization
system.
-/

public section

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraArrow

open CategoryTheory
open FunctorialFactorizationData
open TauCeti StrictDoubleCategory DoubleCategoryStruct

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  (A : AlgebraicWFS L R)

/-- Forget the full first-factor coalgebra structures. Objects and horizontal arrows are unchanged,
vertical arrows map to their underlying morphisms, and compatible cells map to their original
commutative squares. -/
@[expose] noncomputable def forgetful :
    StrictDoubleFunctor (doubleCategory A) (commutativeSquares C) :=
  StrictDoubleFunctor.ofUnderlyingSquares _ (fun f ↦ f.hom) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun α ↦ ⟨α.down.w.symm⟩)

@[simp] theorem forgetful_obj (a : C) : (forgetful A).obj a = a := rfl

@[simp] theorem forgetful_hMap {a b : C} (p : a ⟶ b) :
    (forgetful A).hMap p = p := rfl

@[simp] theorem forgetful_vMap {a b : C} (f : CoalgebraArrow A a b) :
    (forgetful A).vMap f = f.hom := rfl

/-- The image of a compatible coalgebra cell is its original commutative square. -/
@[simp] theorem forgetful_cellEquiv
    {a b c d : C} {p : a ⟶ b} {q : c ⟶ d}
    {l : CoalgebraArrow A a c} {r : CoalgebraArrow A b d} (α : Cell A p q l r) :
    commutativeSquares.cellEquiv p q l.hom r.hom
      ((forgetful A).map (show (doubleCategory A).Cell p q l r from ⟨α⟩)) = ⟨α.w.symm⟩ :=
  (commutativeSquares.cellEquiv p q l.hom r.hom).apply_symm_apply ⟨α.w.symm⟩

end CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraArrow
