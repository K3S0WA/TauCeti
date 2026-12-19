/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicAlgebraDoubleForgetful

/-!
# Ordinary-import checks for the algebra forgetful double functor

These examples exercise the exported object, edge and cell maps and every preservation equation,
including the strict boundary transports in the cell-pasting equations.
-/

public section

namespace CategoryTheory.MorphismProperty.AlgebraicWFS

open CategoryTheory
open TauCeti StrictDoubleCategory DoubleCategoryStruct

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  (A : AlgebraicWFS L R)

example (a : C) : (forgetful A).obj a = a := rfl

example {a b : C} (p : a ⟶ b) : (forgetful A).hMap p = p := rfl

example {a b : C} (l : VerticalAlgebra A a b) : (forgetful A).vMap l = l.hom := rfl

example (f : Arrow C) :
    (forgetful A).vMap (freeVerticalAlgebra A f) = A.fact.p.app f := rfl

example (a : C) : (forgetful A).hMap (𝟙 a) = 𝟙 ((forgetful A).obj a) :=
  (forgetful A).hMap_id a

example {a b c : C} (p : a ⟶ b) (q : b ⟶ c) :
    (forgetful A).hMap (p ≫ q) = (forgetful A).hMap p ≫ (forgetful A).hMap q :=
  (forgetful A).hMap_comp p q

example (a : C) :
    (forgetful A).vMap (edgeId (verticalCategory A) a) =
      edgeId (inferInstance : Category.{v} C) ((forgetful A).obj a) :=
  (forgetful A).vMap_id a

example {a b c : C} (l : VerticalAlgebra A a b) (n : VerticalAlgebra A b c) :
    (forgetful A).vMap (edgeComp (verticalCategory A) l n) =
      edgeComp (inferInstance : Category.{v} C) ((forgetful A).vMap l) ((forgetful A).vMap n) :=
  (forgetful A).vMap_comp l n

example {a b c d : C} {p : a ⟶ b} {q : c ⟶ d}
    {l : VerticalAlgebra A a c} {r : VerticalAlgebra A b d} (α : AlgebraCell A p q l r) :
    commutativeSquares.cellEquiv p q l.hom r.hom ((forgetful A).map α) = α.toCommSq :=
  forgetful_cellEquiv A α

example {a b : C} (l : VerticalAlgebra A a b) :
    (forgetful A).map ((doubleCategory A).hId l) =
      ((commutativeSquares C).hId ((forgetful A).vMap l)).cast
        ((forgetful A).hMap_id a).symm ((forgetful A).hMap_id b).symm rfl rfl :=
  (forgetful A).map_hId l

example {a b : C} (p : a ⟶ b) :
    (forgetful A).map ((doubleCategory A).vId p) =
      ((commutativeSquares C).vId ((forgetful A).hMap p)).cast
        rfl rfl ((forgetful A).vMap_id a).symm ((forgetful A).vMap_id b).symm :=
  (forgetful A).map_vId p

example {a b c d e f : C} {p : a ⟶ b} {q : b ⟶ c} {r : d ⟶ e} {t : e ⟶ f}
    {l : VerticalAlgebra A a d} {m : VerticalAlgebra A b e} {n : VerticalAlgebra A c f}
    (α : AlgebraCell A p r l m) (β : AlgebraCell A q t m n) :
    (forgetful A).map ((doubleCategory A).hComp α β) =
      ((commutativeSquares C).hComp ((forgetful A).map α) ((forgetful A).map β)).cast
        ((forgetful A).hMap_comp p q).symm ((forgetful A).hMap_comp r t).symm rfl rfl :=
  (forgetful A).map_hComp α β

example {a b c d e f : C} {p : a ⟶ b} {q : c ⟶ d} {r : e ⟶ f}
    {l : VerticalAlgebra A a c} {m : VerticalAlgebra A b d}
    {n : VerticalAlgebra A c e} {t : VerticalAlgebra A d f}
    (α : AlgebraCell A p q l m) (β : AlgebraCell A q r n t) :
    (forgetful A).map ((doubleCategory A).vComp α β) =
      ((commutativeSquares C).vComp ((forgetful A).map α) ((forgetful A).map β)).cast
        rfl rfl ((forgetful A).vMap_comp l n).symm ((forgetful A).vMap_comp m t).symm :=
  (forgetful A).map_vComp α β

end CategoryTheory.MorphismProperty.AlgebraicWFS
