/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import AlgebraicCoalgebraProp4
public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicCoalgebraDoubleCategory
public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicIdentity

/-!
# Concrete consumer of backward coalgebra Proposition 4 reconstruction

The forward coalgebra double category supplies the exact unit, composition, associativity, vertical
pasting, and identity-cell input required by the backward reconstruction.  No new AWFS instance is
used by the construction in `AlgebraicCoalgebraProp4`.  This consumer converts that existing
interface and specializes it to the identity-left AWFS on `Type 0`.
-/

public section

namespace CategoryTheory.MorphismProperty.FunctorialFactorizationData.FactorizationComonad
namespace ForwardAdapter

open CategoryTheory
open FunctorialFactorizationData
open CategoryTheory.MorphismProperty.AlgebraicWFS
open CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraArrow
open FactorizationComonad.VerticalComposition

universe v u

variable {C : Type u} [Category.{v} C] {ℒ ℛ : MorphismProperty C}
  (A : AlgebraicWFS ℒ ℛ)

/-- The raw first-factor comonad of an already existing AWFS. -/
@[expose] def ofAWFS : FactorizationComonad A.fact where
  δ := A.δ
  left_counit := A.left_counit
  right_counit := A.right_counit
  coassoc := A.coassoc

/-- Convert an indexed forward coalgebra to the exact-arrow backward interface. -/
@[expose] def ofIndexed {X Y : C} (f : CoalgebraArrow A X Y) : CoalgebraOn (ofAWFS A) f.hom where
  str := f.str
  counit := f.counit
  coassoc := f.coassoc

/-- Convert an exact-arrow backward coalgebra to the indexed forward presentation. -/
@[expose] def toIndexed {X Y : C} {f : X ⟶ Y} (a : CoalgebraOn (ofAWFS A) f) :
    CoalgebraArrow A X Y where
  hom := f
  str := a.str
  counit := a.counit
  coassoc := a.coassoc

@[simp] lemma toIndexed_ofIndexed {X Y : C} (f : CoalgebraArrow A X Y) :
    toIndexed A (ofIndexed A f) = f := by
  cases f
  rfl

@[simp] lemma ofIndexed_toIndexed {X Y : C} {f : X ⟶ Y} (a : CoalgebraOn (ofAWFS A) f) :
    ofIndexed A (toIndexed A a) = a := by
  cases a
  rfl

/-- Bundle an indexed forward coalgebra as a backward vertical arrow. -/
@[expose] def ofVertical {X Y : C} (f : CoalgebraArrow A X Y) :
    VerticalArrow (ofAWFS A) X Y := ⟨f.hom, ofIndexed A f⟩

/-- Convert a backward cell to a forward coalgebra cell. -/
theorem ofCell {X Y X' Y' : C} {p : X ⟶ X'} {q : Y ⟶ Y'}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {a : CoalgebraOn (ofAWFS A) f}
    {b : CoalgebraOn (ofAWFS A) f'} {w : f ≫ q = p ≫ f'}
    (α : Cell a b (Arrow.homMk p q w.symm)) :
    CoalgebraArrow.Cell A p q (toIndexed A a) (toIndexed A b) where
  w := w
  h := α.h

/-- The distinguished forward source cell, used as the backward source-cell premise. -/
theorem forwardSourceCell {X Y : C} (f : CoalgebraArrow A X Y) :
    CoalgebraArrow.Cell A (𝟙 X) f.hom (identityCoalgebra A X) f where
  w := by simp
  h := by
    apply Arrow.hom_ext
    · simp only [Arrow.comp_left, lFun_map_left, CoalgebraArrow.str_left, Arrow.homMk_left]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    · change (identityCoalgebra A X).sectionMap ≫ A.fact.Z.map
          (Arrow.homMk (f := (identityCoalgebra A X).arrow) (g := f.arrow)
            (𝟙 X) f.hom _) = f.hom ≫ f.sectionMap
      rw [identityCoalgebra_sectionMap]
      calc
        _ = 𝟙 X ≫ A.fact.i.app f.arrow := (A.fact.i.naturality _).symm
        _ = A.fact.i.app f.arrow := Category.id_comp _
        _ = f.hom ≫ f.sectionMap := (CoalgebraArrow.hom_str_right A f).symm

/-- The forward coalgebra double category supplies the exact backward vertical-composition input. -/
@[expose] def vertical : VerticalComposition (ofAWFS A) where
  id X := ofIndexed A (identityCoalgebra A X)
  comp a b := ofIndexed A (CoalgebraArrow.comp A (toIndexed A a) (toIndexed A b))
  id_comp a := congrArg (ofVertical A) (CoalgebraArrow.idComp A (toIndexed A a.coalgebra))
  comp_id a := congrArg (ofVertical A) (CoalgebraArrow.compId A (toIndexed A a.coalgebra))
  assoc a b c := congrArg (ofVertical A)
    (CoalgebraArrow.assocComp A (toIndexed A a.coalgebra) (toIndexed A b.coalgebra)
      (toIndexed A c.coalgebra))
  vComp α β := {
    h := (CoalgebraArrow.Cell.vComp A (ofCell A (w := by assumption) α)
      (ofCell A (w := by assumption) β)).h }
  source a := { h := (forwardSourceCell A (toIndexed A a)).h }
  identityMap f := { h := (CoalgebraArrow.Cell.vId A f).h }

/-- The adapter's composition is literally the original forward coalgebra composition. -/
@[simp] lemma vertical_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (a : CoalgebraOn (ofAWFS A) f) (b : CoalgebraOn (ofAWFS A) g) :
    (vertical A).comp a b =
  ofIndexed A (CoalgebraArrow.comp A (toIndexed A a) (toIndexed A b)) := by
  unfold vertical
  rfl

/-- Concrete nonvacuity: the identity-left AWFS on `Type 0`, after conversion to the backward
input interface. -/
abbrev typeZeroVertical :
  VerticalComposition (ofAWFS (isomorphismsTopAlgebraicWFS (C := Type 0))) :=
  vertical (isomorphismsTopAlgebraicWFS (C := Type 0))

/-- The concrete reconstructed monad on `Arrow (Type 0)`. -/
abbrev typeZeroMonad : Monad (Arrow (Type 0)) := typeZeroVertical.toMonad

/-- Downstream use of the reconstructed natural multiplication and the monad package. -/
example (f : Arrow (Type 0)) : typeZeroMonad.μ.app f = typeZeroVertical.multiplication.app f := by
  change typeZeroVertical.multiplication.app f = typeZeroVertical.multiplication.app f
  rfl

/-- Downstream use of the reconstructed source-square equation. -/
example (f : Arrow (Type 0)) :
    (typeZeroVertical.multiplicationHom f).f ≫
        (ofAWFS (isomorphismsTopAlgebraicWFS (C := Type 0))).toComonad.ε.app f =
      compositeToOriginal f :=
  typeZeroVertical.multiplicationHom_counit f

/-- Downstream use of the reconstructed monad unit proof. -/
example (f : Arrow (Type 0)) :
    (isomorphismsTopFactorizationData (C := Type 0)).point.app
        ((isomorphismsTopFactorizationData (C := Type 0)).rFun.obj f) ≫
      typeZeroVertical.multiplicationSquare f = 𝟙 _ :=
  typeZeroVertical.left_unit f

/-- Downstream use of the other reconstructed unit law. -/
example (f : Arrow (Type 0)) :
    (isomorphismsTopFactorizationData (C := Type 0)).rFun.map
        ((isomorphismsTopFactorizationData (C := Type 0)).point.app f) ≫
      typeZeroVertical.multiplicationSquare f = 𝟙 _ :=
  typeZeroVertical.right_unit f

/-- Downstream use of the reconstructed associativity proof. -/
example (f : Arrow (Type 0)) :
    (isomorphismsTopFactorizationData (C := Type 0)).rFun.map
        (typeZeroVertical.multiplicationSquare f) ≫ typeZeroVertical.multiplicationSquare f =
      typeZeroVertical.multiplicationSquare
          ((isomorphismsTopFactorizationData (C := Type 0)).rFun.obj f) ≫
        typeZeroVertical.multiplicationSquare f :=
  typeZeroVertical.assocMultiplication f

end ForwardAdapter
end CategoryTheory.MorphismProperty.FunctorialFactorizationData.FactorizationComonad
