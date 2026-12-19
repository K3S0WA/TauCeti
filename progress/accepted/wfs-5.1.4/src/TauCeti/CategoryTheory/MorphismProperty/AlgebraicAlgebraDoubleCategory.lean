/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicAlgebraLaws
public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicAlgebraDoubleCells
public import TauCeti.CategoryTheory.DoubleCategory.Basic

/-!
# The strict double category of algebras of an algebraic weak factorization system

The horizontal edges are the ordinary morphisms of `C`; vertical edges are indexed full
algebras `VerticalAlgebra A`, composed using Bourke--Garner (2.10). Cells are compatible
algebra squares, with the pastings constructed in `AlgebraicAlgebraDoubleCells`.

The edge data is exposed separately from the laws. The lawful vertical category and the
strict double category are assembled below from the operation-level identity and
associativity equalities of the reconstructed algebras.
-/

public section

namespace CategoryTheory.MorphismProperty.AlgebraicWFS

open CategoryTheory
open TauCeti

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  (A : AlgebraicWFS L R)

/-- The horizontal maps and reconstructed vertical composites forming the edge data of the
algebra double category. -/
@[expose, instance_reducible] def verticalCategoryStruct : CategoryStruct C where
  Hom X Y := VerticalAlgebra A X Y
  id X := CoalgebraLiftOperation.identityVerticalAlgebra (A := A) X
  comp f g := f.comp g

@[simp] lemma verticalCategoryStruct_id (X : C) :
    @CategoryStruct.id C (verticalCategoryStruct A) X =
      CoalgebraLiftOperation.identityVerticalAlgebra (A := A) X := rfl

@[simp] lemma verticalCategoryStruct_comp {X Y Z : C}
    (f : VerticalAlgebra A X Y) (g : VerticalAlgebra A Y Z) :
    @CategoryStruct.comp C (verticalCategoryStruct A) X Y Z f g = f.comp g := rfl

/-- The vertical category whose morphisms are indexed full algebras. Its identity and
associativity laws are the operation-level reconstruction equalities (2.10). -/
@[expose, instance_reducible] def verticalCategory : Category C where
  toCategoryStruct := verticalCategoryStruct A
  id_comp f := VerticalAlgebra.id_comp f
  comp_id f := VerticalAlgebra.comp_id f
  assoc f g h := VerticalAlgebra.comp_assoc f g h

@[simp] lemma verticalCategory_id (X : C) :
    @CategoryStruct.id C (verticalCategory A).toCategoryStruct X =
      CoalgebraLiftOperation.identityVerticalAlgebra (A := A) X := rfl

@[simp] lemma verticalCategory_comp {X Y Z : C}
    (f : VerticalAlgebra A X Y) (g : VerticalAlgebra A Y Z) :
    @CategoryStruct.comp C (verticalCategory A).toCategoryStruct X Y Z f g = f.comp g := rfl

/-- The strict double category of full algebras. Horizontal maps are those in `C`,
vertical maps are full algebras composed by (2.10), and cells are algebra maps.

For fixed boundaries, an algebra cell is unique because its arrow square is determined by
its two horizontal components. Consequently, every strict-double law, including those with
`Cell.cast` at an associativity or unit boundary, holds by that proved cell uniqueness. -/
@[expose] def doubleCategory :
    StrictDoubleCategory C (inferInstance : Category.{v} C) (verticalCategory A) where
  Cell p q l r := AlgebraCell A p q l r
  hId f := AlgebraCell.hId A f
  vId p := AlgebraCell.vId A p
  hComp α β := AlgebraCell.hComp A α β
  vComp α β := AlgebraCell.vComp A α β
  hId_hComp _ := Subsingleton.elim _ _
  hComp_hId _ := Subsingleton.elim _ _
  vId_vComp _ := Subsingleton.elim _ _
  vComp_vId _ := Subsingleton.elim _ _
  hComp_assoc _ _ _ := Subsingleton.elim _ _
  vComp_assoc _ _ _ := Subsingleton.elim _ _
  interchange _ _ _ _ := Subsingleton.elim _ _
  hId_comp _ _ := Subsingleton.elim _ _
  vId_comp _ _ := Subsingleton.elim _ _
  hId_id _ := Subsingleton.elim _ _

@[simp] lemma doubleCategory_hId {X Y : C} (f : VerticalAlgebra A X Y) :
    (doubleCategory A).hId f = AlgebraCell.hId A f := rfl

@[simp] lemma doubleCategory_vId {X Y : C} (p : X ⟶ Y) :
    (doubleCategory A).vId p = AlgebraCell.vId A p := rfl

@[simp] lemma doubleCategory_hComp {a b c d e f : C}
    {p : a ⟶ b} {q : b ⟶ c} {r : d ⟶ e} {t : e ⟶ f}
    {l : VerticalAlgebra A a d} {m : VerticalAlgebra A b e} {n : VerticalAlgebra A c f}
    (α : AlgebraCell A p r l m) (β : AlgebraCell A q t m n) :
    (doubleCategory A).hComp α β = AlgebraCell.hComp A α β := rfl

@[simp] lemma doubleCategory_vComp {a b c d e f : C}
    {p : a ⟶ b} {q : c ⟶ d} {r : e ⟶ f}
    {l : VerticalAlgebra A a c} {m : VerticalAlgebra A b d}
    {n : VerticalAlgebra A c e} {t : VerticalAlgebra A d f}
    (α : AlgebraCell A p q l m) (β : AlgebraCell A q r n t) :
    (doubleCategory A).vComp α β = AlgebraCell.vComp A α β := rfl

end CategoryTheory.MorphismProperty.AlgebraicWFS
