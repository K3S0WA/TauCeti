/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Functor
public import TauCeti.CategoryTheory.DoubleCategory.CommutativeSquares

/-!
# Strict double functors into commutative squares

This file supplies the common construction of a strict double functor into the double category of
commutative squares. The source has the ordinary horizontal category, while its vertical edges have
an underlying ordinary morphism. On cells, the caller supplies the underlying commutative square;
all four preservation equations then follow from proof irrelevance of commutative squares, including
the boundary transports in `StrictDoubleFunctor`.
-/

@[expose] public section

universe s u v w

namespace TauCeti

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct

variable {C : Type u} [Category.{v} C] {V : Category.{w} C}

/-- Construct a strict double functor into commutative squares from the underlying vertical edge
map and underlying commutative square of every cell. The horizontal edges and objects are preserved
strictly. All premises concern the actual source double category `D`; in particular, `vHom_comp`
uses its actual vertical composition. -/
noncomputable def StrictDoubleFunctor.ofUnderlyingSquares
    (D : StrictDoubleCategory.{s} C (inferInstance : Category.{v} C) V)
    (vHom : {a b : C} → Edge V a b → Edge (inferInstance : Category.{v} C) a b)
    (vHom_id : ∀ a : C, vHom (edgeId V a) = edgeId (inferInstance : Category.{v} C) a)
    (vHom_comp : ∀ {a b c : C} (f : Edge V a b) (g : Edge V b c),
      vHom (edgeComp V f g) = edgeComp (inferInstance : Category.{v} C) (vHom f) (vHom g))
    (square : ∀ {a b c d : C} {p : Edge (inferInstance : Category.{v} C) a b}
      {q : Edge (inferInstance : Category.{v} C) c d} {l : Edge V a c} {r : Edge V b d},
      D.Cell p q l r → CommSq p (vHom l) (vHom r) q) :
    StrictDoubleFunctor D (@commutativeSquares C (inferInstance : Category.{v} C)) where
  obj a := a
  hMap f := f
  hMap_id _ := rfl
  hMap_comp _ _ := rfl
  vMap := vHom
  vMap_id := vHom_id
  vMap_comp := vHom_comp
  map {_a _b _c _d p q l r} α :=
    (commutativeSquares.cellEquiv p q (vHom l) (vHom r)).symm (square α)
  map_hId _ := Subsingleton.elim _ _
  map_vId _ := Subsingleton.elim _ _
  map_hComp _ _ := Subsingleton.elim _ _
  map_vComp _ _ := Subsingleton.elim _ _

namespace StrictDoubleFunctor

variable {D : StrictDoubleCategory.{s} C (inferInstance : Category.{v} C) V}
  {vHom : {a b : C} → Edge V a b → Edge (inferInstance : Category.{v} C) a b}
  {vHom_id : ∀ a : C, vHom (edgeId V a) = edgeId (inferInstance : Category.{v} C) a}
  {vHom_comp : ∀ {a b c : C} (f : Edge V a b) (g : Edge V b c),
    vHom (edgeComp V f g) = edgeComp (inferInstance : Category.{v} C) (vHom f) (vHom g)}
  {square : ∀ {a b c d : C} {p : Edge (inferInstance : Category.{v} C) a b}
    {q : Edge (inferInstance : Category.{v} C) c d} {l : Edge V a c} {r : Edge V b d},
    D.Cell p q l r → CommSq p (vHom l) (vHom r) q}

@[simp] theorem ofUnderlyingSquares_obj (a : C) :
    (ofUnderlyingSquares D vHom vHom_id vHom_comp square).obj a = a := rfl

@[simp] theorem ofUnderlyingSquares_hMap {a b : C}
    (p : Edge (inferInstance : Category.{v} C) a b) :
    (ofUnderlyingSquares D vHom vHom_id vHom_comp square).hMap p = p := rfl

@[simp] theorem ofUnderlyingSquares_vMap {a b : C} (l : Edge V a b) :
    (ofUnderlyingSquares D vHom vHom_id vHom_comp square).vMap l = vHom l := rfl

/-- The cell supplied to `ofUnderlyingSquares` is unchanged by the public `cellEquiv` API. -/
@[simp] theorem ofUnderlyingSquares_cellEquiv
    {a b c d : C} {p : Edge (inferInstance : Category.{v} C) a b}
    {q : Edge (inferInstance : Category.{v} C) c d} {l : Edge V a c} {r : Edge V b d}
    (α : D.Cell p q l r) :
    commutativeSquares.cellEquiv p q (vHom l) (vHom r)
      ((ofUnderlyingSquares D vHom vHom_id vHom_comp square).map α) = square α :=
  (commutativeSquares.cellEquiv p q (vHom l) (vHom r)).apply_symm_apply (square α)

end StrictDoubleFunctor
end TauCeti
