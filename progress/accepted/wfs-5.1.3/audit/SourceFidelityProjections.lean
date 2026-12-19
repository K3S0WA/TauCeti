/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicCoalgebraDoubleForgetful
public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicAlgebraDoubleForgetful

/-!
# Independent source-fidelity projections for WFS §5.1.3

These ordinary-import projections expose the full vertical structures, reconstructed composites,
original commutative squares, and strict cell-preservation equations of both completed double
categories. This is an audit file, not a mathematical implementation module.
-/

public section

namespace CategoryTheory.MorphismProperty.AlgebraicWFS

open CategoryTheory FunctorialFactorizationData
open TauCeti StrictDoubleCategory DoubleCategoryStruct

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  (A : AlgebraicWFS L R)

namespace SourceFidelity

section FullStructures

variable {X Y : C}

example (f : CoalgebraArrow A X Y) : f.str ≫ A.fact.copoint.app f.arrow = 𝟙 f.arrow := f.counit

example (f : CoalgebraArrow A X Y) :
    f.str ≫ A.δ.app f.arrow = f.str ≫ A.fact.lFun.map f.str := f.coassoc

example (f : VerticalAlgebra A X Y) :
    A.fact.point.app f.toArrow ≫ f.str = 𝟙 f.toArrow := f.algebra.unit

example (f : VerticalAlgebra A X Y) :
    A.μ.app f.toArrow ≫ f.str = A.fact.rFun.map f.str ≫ f.str := f.algebra.assoc

end FullStructures

section VerticalCategories

example (X : C) :
    @CategoryStruct.id C (CoalgebraArrow.verticalCategory A).toCategoryStruct X =
      CoalgebraArrow.identityCoalgebra A X := rfl

example {X Y Z : C} (f : CoalgebraArrow A X Y) (g : CoalgebraArrow A Y Z) :
    @CategoryStruct.comp C (CoalgebraArrow.verticalCategory A).toCategoryStruct X Y Z f g =
      CoalgebraArrow.comp A f g := rfl

example {X Y : C} (f : CoalgebraArrow A X Y) :
    @CategoryStruct.comp C (CoalgebraArrow.verticalCategory A).toCategoryStruct X X Y
      (@CategoryStruct.id C (CoalgebraArrow.verticalCategory A).toCategoryStruct X) f = f :=
  @Category.id_comp C (CoalgebraArrow.verticalCategory A) X Y f

example (X : C) :
    @CategoryStruct.id C (verticalCategory A).toCategoryStruct X =
      CoalgebraLiftOperation.identityVerticalAlgebra (A := A) X := rfl

example {X Y Z : C} (f : VerticalAlgebra A X Y) (g : VerticalAlgebra A Y Z) :
    @CategoryStruct.comp C (verticalCategory A).toCategoryStruct X Y Z f g = f.comp g := rfl

example {X Y : C} (f : VerticalAlgebra A X Y) :
    @CategoryStruct.comp C (verticalCategory A).toCategoryStruct X X Y
      (@CategoryStruct.id C (verticalCategory A).toCategoryStruct X) f = f :=
  @Category.id_comp C (verticalCategory A) X Y f

example {X Y Z : C} (f : CoalgebraArrow A X Y) (g : CoalgebraArrow A Y Z) :
    LiftOperation.ofCoalgebraArrow A (CoalgebraArrow.comp A f g) =
      CoalgebraArrow.compOperation A f g :=
  CoalgebraArrow.ofCoalgebraArrow_ofLiftOperation A (CoalgebraArrow.compOperation A f g)
    (CoalgebraArrow.coherentSelf_compOperation A f g)

example {X Y Z : C} (f : VerticalAlgebra A X Y) (g : VerticalAlgebra A Y Z) :
    CoalgebraLiftOperation.ofAlgebra (f.comp g).algebra =
      CoalgebraLiftOperation.compOperation f g :=
  VerticalAlgebra.ofAlgebra_comp f g

end VerticalCategories

section Cells

variable {a b c d : C} {p : a ⟶ b} {q : c ⟶ d}
  {l : CoalgebraArrow A a c} {r : CoalgebraArrow A b d}

example (α : CoalgebraArrow.Cell A p q l r) : CommSq p l.hom r.hom q := ⟨α.w.symm⟩

example (α : CoalgebraArrow.Cell A p q l r) :
    commutativeSquares.cellEquiv p q l.hom r.hom
      ((CoalgebraArrow.forgetful A).map
        (show (CoalgebraArrow.doubleCategory A).Cell p q l r from ⟨α⟩)) = ⟨α.w.symm⟩ :=
  CoalgebraArrow.forgetful_cellEquiv A α

example (α : (CoalgebraArrow.doubleCategory A).Cell p q l r) :
    (CoalgebraArrow.doubleCategory A).hComp ((CoalgebraArrow.doubleCategory A).hId l) α =
      DoubleCategoryStruct.Cell.cast
        (D := (CoalgebraArrow.doubleCategory A).toDoubleCategoryStruct)
        (Category.id_comp p).symm (Category.id_comp q).symm rfl rfl α :=
  (CoalgebraArrow.doubleCategory A).hId_hComp α

end Cells

section AlgebraCells

variable {a b c d : C} {p : a ⟶ b} {q : c ⟶ d}
  {l : VerticalAlgebra A a c} {r : VerticalAlgebra A b d}

example (α : AlgebraCell A p q l r) : p ≫ r.hom = l.hom ≫ q := α.w

example (α : AlgebraCell A p q l r) :
    commutativeSquares.cellEquiv p q l.hom r.hom ((forgetful A).map α) = α.toCommSq :=
  forgetful_cellEquiv A α

example (α : (doubleCategory A).Cell p q l r) :
    (doubleCategory A).hComp ((doubleCategory A).hId l) α =
      DoubleCategoryStruct.Cell.cast (D := (doubleCategory A).toDoubleCategoryStruct)
        (Category.id_comp p).symm (Category.id_comp q).symm rfl rfl α :=
  (doubleCategory A).hId_hComp α

end AlgebraCells

section CoalgebraForgetfulPreservation

local notation "D" => CoalgebraArrow.doubleCategory A
local notation "S" => commutativeSquares C
local notation "F" => CoalgebraArrow.forgetful A

example {a c : C} (l : CoalgebraArrow A a c) :
    (F).map ((D).hId l) =
      ((S).hId ((F).vMap l)).cast ((F).hMap_id a).symm ((F).hMap_id c).symm rfl rfl :=
  (F).map_hId l

example {a b : C} (p : a ⟶ b) :
    (F).map ((D).vId p) = ((S).vId ((F).hMap p)).cast rfl rfl ((F).vMap_id a).symm ((F).vMap_id b).symm :=
  (F).map_vId p

example {a b c d e f : C} {p : a ⟶ b} {q : b ⟶ c} {r : d ⟶ e} {t : e ⟶ f}
    {l : CoalgebraArrow A a d} {m : CoalgebraArrow A b e} {n : CoalgebraArrow A c f}
    (α : (D).Cell p r l m) (β : (D).Cell q t m n) :
    (F).map ((D).hComp α β) =
      ((S).hComp ((F).map α) ((F).map β)).cast
        ((F).hMap_comp p q).symm ((F).hMap_comp r t).symm rfl rfl :=
  (F).map_hComp α β

example {a b c d e f : C} {p : a ⟶ b} {q : c ⟶ d} {r : e ⟶ f}
    {l : CoalgebraArrow A a c} {m : CoalgebraArrow A b d}
    {n : CoalgebraArrow A c e} {t : CoalgebraArrow A d f}
    (α : (D).Cell p q l m) (β : (D).Cell q r n t) :
    (F).map ((D).vComp α β) =
      ((S).vComp ((F).map α) ((F).map β)).cast rfl rfl
        ((F).vMap_comp l n).symm ((F).vMap_comp m t).symm :=
  (F).map_vComp α β

end CoalgebraForgetfulPreservation

section AlgebraForgetfulPreservation

local notation "D" => doubleCategory A
local notation "S" => commutativeSquares C
local notation "F" => forgetful A

example {a c : C} (l : VerticalAlgebra A a c) :
    (F).map ((D).hId l) =
      ((S).hId ((F).vMap l)).cast ((F).hMap_id a).symm ((F).hMap_id c).symm rfl rfl :=
  (F).map_hId l

example {a b : C} (p : a ⟶ b) :
    (F).map ((D).vId p) = ((S).vId ((F).hMap p)).cast rfl rfl ((F).vMap_id a).symm ((F).vMap_id b).symm :=
  (F).map_vId p

example {a b c d e f : C} {p : a ⟶ b} {q : b ⟶ c} {r : d ⟶ e} {t : e ⟶ f}
    {l : VerticalAlgebra A a d} {m : VerticalAlgebra A b e} {n : VerticalAlgebra A c f}
    (α : (D).Cell p r l m) (β : (D).Cell q t m n) :
    (F).map ((D).hComp α β) =
      ((S).hComp ((F).map α) ((F).map β)).cast
        ((F).hMap_comp p q).symm ((F).hMap_comp r t).symm rfl rfl :=
  (F).map_hComp α β

example {a b c d e f : C} {p : a ⟶ b} {q : c ⟶ d} {r : e ⟶ f}
    {l : VerticalAlgebra A a c} {m : VerticalAlgebra A b d}
    {n : VerticalAlgebra A c e} {t : VerticalAlgebra A d f}
    (α : (D).Cell p q l m) (β : (D).Cell q r n t) :
    (F).map ((D).vComp α β) =
      ((S).vComp ((F).map α) ((F).map β)).cast rfl rfl
        ((F).vMap_comp l n).symm ((F).vMap_comp m t).symm :=
  (F).map_vComp α β

end AlgebraForgetfulPreservation

end SourceFidelity

#print CoalgebraArrow.verticalCategory
#print CoalgebraArrow.doubleCategory
#print CoalgebraArrow.forgetful
#print verticalCategory
#print doubleCategory
#print forgetful
#print axioms CoalgebraArrow.verticalCategory
#print axioms CoalgebraArrow.doubleCategory
#print axioms CoalgebraArrow.forgetful
#print axioms CoalgebraArrow.Cell.vComp
#print axioms verticalCategory
#print axioms doubleCategory
#print axioms forgetful
#print axioms AlgebraCell.vComp

end CategoryTheory.MorphismProperty.AlgebraicWFS
