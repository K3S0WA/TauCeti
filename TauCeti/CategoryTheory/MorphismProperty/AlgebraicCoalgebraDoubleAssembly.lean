/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicCoalgebraDoublePasting

/-!
# Strict double-category assembly for coalgebra arrows

Given self-coherence of every two-step operation, the general reconstruction roundtrip, and the
three equalities of indexed vertical composites, this file assembles the indexed vertical category
and its strict double category. Cells are propositions with fixed boundaries, hence all strict
pasting laws follow through the library's `Cell.cast` boundary mechanism.

These are construction helpers, not premises on an AWFS. The final AWFS-specific definitions are
obtained by applying them to the composite-coherence and reconstruction/vertical-law theorems.
-/

public section

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraArrow

open CategoryTheory
open FunctorialFactorizationData
open TauCeti StrictDoubleCategory DoubleCategoryStruct

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  (A : AlgebraicWFS L R)

section Assembly

variable
  (self : ∀ {X Y Z : C} (f : CoalgebraArrow A X Y) (g : CoalgebraArrow A Y Z),
    (compOperation A f g).CoherentSelf)
  (id_comp : ∀ {X Y : C} (f : CoalgebraArrow A X Y),
    compOfCoherent A (identityCoalgebra A X) f (self (identityCoalgebra A X) f) = f)
  (comp_id : ∀ {X Y : C} (f : CoalgebraArrow A X Y),
    compOfCoherent A f (identityCoalgebra A Y) (self f (identityCoalgebra A Y)) = f)
  (assoc : ∀ {X Y Z W : C} (f : CoalgebraArrow A X Y) (g : CoalgebraArrow A Y Z)
    (h : CoalgebraArrow A Z W),
    compOfCoherent A (compOfCoherent A f g (self f g)) h
        (self (compOfCoherent A f g (self f g)) h) =
      compOfCoherent A f (compOfCoherent A g h (self g h))
        (self f (compOfCoherent A g h (self g h))))

/-- The indexed vertical category, using reconstructed two-step coalgebras. -/
@[expose, instance_reducible] def verticalCategoryOf : Category.{v} C where
  Hom X Y := CoalgebraArrow A X Y
  id X := identityCoalgebra A X
  comp f g := compOfCoherent A f g (self f g)
  id_comp := id_comp
  comp_id := comp_id
  assoc := assoc

/-- The strict double category of indexed coalgebra arrows and their compatible cells. -/
@[expose] def doubleCategoryOf
    (roundtrip : ∀ {X Y : C} {hom : X ⟶ Y} (o : LiftOperation A (Arrow.mk hom))
      (h : o.CoherentSelf),
      LiftOperation.ofCoalgebraArrow A (ofLiftOperation A o h) = o) :
    StrictDoubleCategory C (inferInstance : Category.{v} C)
      (verticalCategoryOf A self id_comp comp_id assoc) where
  Cell p q l r := PLift (Cell A p q l r)
  hId f := ⟨Cell.hId A f⟩
  vId f := ⟨Cell.vId A f⟩
  hComp α β := ⟨Cell.hComp A α.down β.down⟩
  vComp α β := ⟨Cell.vCompOfRoundtrip A roundtrip (self _ _) (self _ _) α.down β.down⟩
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

end Assembly

end CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraArrow
