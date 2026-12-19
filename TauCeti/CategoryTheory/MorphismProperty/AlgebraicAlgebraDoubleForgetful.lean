/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicAlgebraDoubleCategory
public import TauCeti.CategoryTheory.DoubleCategory.UnderlyingSquares

/-!
# The forgetful double functor for algebras of an algebraic weak factorization system

For an algebraic weak factorization system `A`, this functor forgets the full algebra structures
from `AlgebraicWFS.doubleCategory A`. It is the identity on objects and horizontal morphisms, sends
an indexed vertical algebra to its underlying morphism in `C`, and sends an algebra cell to its
original commutative square. No completeness, accessibility, or additional factorization premise
is required.
-/

public section

namespace CategoryTheory.MorphismProperty.AlgebraicWFS

open CategoryTheory
open TauCeti StrictDoubleCategory DoubleCategoryStruct

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  (A : AlgebraicWFS L R)

/-- Forget the full algebra structures from the strict double category associated to `A`.

Objects and horizontal arrows are unchanged, a vertical algebra maps to its underlying morphism,
and an algebra cell maps to its underlying commutative square. The generic constructor supplies
all four cell-preservation equations, including their strict boundary casts. -/
@[expose] noncomputable def forgetful :
    StrictDoubleFunctor (doubleCategory A) (commutativeSquares C) :=
  StrictDoubleFunctor.ofUnderlyingSquares _ (fun f ↦ f.hom) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun α ↦ α.toCommSq)

/-- On an algebra cell, the forgetful functor computes to its original commutative square. -/
@[simp] theorem forgetful_cellEquiv
    {a b c d : C} {p : a ⟶ b} {q : c ⟶ d}
    {l : VerticalAlgebra A a c} {r : VerticalAlgebra A b d} (α : AlgebraCell A p q l r) :
    commutativeSquares.cellEquiv p q l.hom r.hom ((forgetful A).map α) = α.toCommSq :=
  (commutativeSquares.cellEquiv p q l.hom r.hom).apply_symm_apply α.toCommSq

end CategoryTheory.MorphismProperty.AlgebraicWFS
