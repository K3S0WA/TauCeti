/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicCoalgebraDoubleCategory

/-!
# Public coalgebra double-category computations

These examples use only the ordinary exported interface. They check the actual vertical identity
and composite, identity and pasting cells, and a strict unit law with its boundary casts.
-/

public section

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraArrow

open CategoryTheory
open TauCeti StrictDoubleCategory DoubleCategoryStruct

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  (A : AlgebraicWFS L R)

example (X : C) : (verticalCategory A).id X = identityCoalgebra A X :=
  verticalCategory_id A X

example {X Y Z : C} (f : CoalgebraArrow A X Y) (g : CoalgebraArrow A Y Z) :
    (verticalCategory A).comp f g = comp A f g :=
  verticalCategory_comp A f g

example {X Y : C} (f : CoalgebraArrow A X Y) :
    comp A (identityCoalgebra A X) f = f := idComp A f

example {X Y : C} (f : CoalgebraArrow A X Y) :
    comp A f (identityCoalgebra A Y) = f := compId A f

example {X Y Z W : C} (f : CoalgebraArrow A X Y) (g : CoalgebraArrow A Y Z)
    (h : CoalgebraArrow A Z W) : comp A (comp A f g) h = comp A f (comp A g h) :=
  assocComp A f g h

example {a b : C} (f : CoalgebraArrow A a b) :
    (doubleCategory A).hId f = ⟨Cell.hId A f⟩ := doubleCategory_hId A f

example {a b : C} (p : a ⟶ b) :
    (doubleCategory A).vId p = ⟨Cell.vId A p⟩ := doubleCategory_vId A p

example {a b c d e f : C} {p : a ⟶ b} {v : b ⟶ c} {u : d ⟶ e} {t : e ⟶ f}
    {l : CoalgebraArrow A a d} {m : CoalgebraArrow A b e} {n : CoalgebraArrow A c f}
    (α : Cell A p u l m) (β : Cell A v t m n) :
    (doubleCategory A).hComp ⟨α⟩ ⟨β⟩ = ⟨Cell.hComp A α β⟩ :=
  doubleCategory_hComp A α β

example {a b c d e f : C} {p : a ⟶ b} {q : c ⟶ d} {r : e ⟶ f}
    {l : CoalgebraArrow A a c} {m : CoalgebraArrow A b d}
    {n : CoalgebraArrow A c e} {t : CoalgebraArrow A d f}
    (α : Cell A p q l m) (β : Cell A q r n t) :
    (doubleCategory A).vComp ⟨α⟩ ⟨β⟩ = ⟨Cell.vComp A α β⟩ :=
  doubleCategory_vComp A α β

/-- The strict left vertical unit law is consumed on the actual assembled cells, including both
vertical boundary transports. -/
example {a b c d : C} {p : a ⟶ b} {q : c ⟶ d}
    {l : CoalgebraArrow A a c} {r : CoalgebraArrow A b d} (α : Cell A p q l r) :
    (doubleCategory A).vComp ((doubleCategory A).vId p)
        (show (doubleCategory A).Cell p q l r from ⟨α⟩) =
      DoubleCategoryStruct.Cell.cast
        (D := (doubleCategory A).toDoubleCategoryStruct) rfl rfl
        (Category.id_comp (self := verticalCategory A) l).symm
        (Category.id_comp (self := verticalCategory A) r).symm
        (show (doubleCategory A).Cell p q l r from ⟨α⟩) :=
  (doubleCategory A).vId_vComp (show (doubleCategory A).Cell p q l r from ⟨α⟩)

/-- Vertical cell associativity uses the reconstructed composite coalgebras on both boundaries. -/
example {a b c d e f g k : C} {p : a ⟶ b} {q : c ⟶ d} {r : e ⟶ f} {t : g ⟶ k}
    {l : CoalgebraArrow A a c} {m : CoalgebraArrow A c e} {n : CoalgebraArrow A e g}
    {l' : CoalgebraArrow A b d} {m' : CoalgebraArrow A d f} {n' : CoalgebraArrow A f k}
    (α : Cell A p q l l') (β : Cell A q r m m') (γ : Cell A r t n n') :
    (doubleCategory A).vComp ((doubleCategory A).vComp ⟨α⟩ ⟨β⟩) ⟨γ⟩ =
      DoubleCategoryStruct.Cell.cast rfl rfl
        (Category.assoc (self := verticalCategory A) l m n).symm
        (Category.assoc (self := verticalCategory A) l' m' n').symm
        ((doubleCategory A).vComp ⟨α⟩ ((doubleCategory A).vComp ⟨β⟩ ⟨γ⟩)) :=
  (doubleCategory A).vComp_assoc ⟨α⟩ ⟨β⟩ ⟨γ⟩

end CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraArrow
