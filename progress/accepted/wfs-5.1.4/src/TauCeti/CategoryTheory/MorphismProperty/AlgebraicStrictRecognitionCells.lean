/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import MonadicIdentityConnectedData
public import TauCeti.CategoryTheory.DoubleCategory.VerticalArrowCategory

/-!
# Concrete double-categorical cells for strict recognition

This file passes from the original object-identity concrete presentation to the raw codomain
cells consumed by the accepted Prop5 transport.  The two functor equations for a strict
Eilenberg--Moore comparison are retained explicitly.  Horizontal identity is stated up to the
recorded object equalities, rather than silently assuming that `U.hMap` has definitionally
identity endpoints.

The distinguished target cell contains exactly the boundary transports needed when object
identity is propositional.  At reflexive object equalities its top and bottom reduce to the top
and bottom of `TargetIdentitySquare`.
-/

@[expose] public section

universe s v u w

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.StrictRecognition

open CategoryTheory
open TauCeti StrictDoubleCategory DoubleCategoryStruct
open CategoryTheory.Monad

variable {C : Type u} (H : Category.{v} C) (V : Category.{w} C)
  {D : StrictDoubleCategory.{s} C H V}
  (U : StrictDoubleFunctor D (@commutativeSquares C H))

local instance : Category.{max v s} (VerticalArrow D) := verticalArrowCategory (D := D)

abbrev CArrow (_ : Category.{v} C) := @Arrow C ‹Category.{v} C›

abbrev Hid (_ : Category.{v} C) (X : C) : Edge ‹Category.{v} C› X X :=
  @CategoryStruct.id C ‹Category.{v} C›.toCategoryStruct X

abbrev Hcast (_ : Category.{v} C) {X Y : C} (h : X = Y) :
    Edge ‹Category.{v} C› X Y :=
  @eqToHom C ‹Category.{v} C›.toCategoryStruct X Y h

abbrev Hcomp (_ : Category.{v} C) {X Y Z : C}
    (f : Edge ‹Category.{v} C› X Y) (g : Edge ‹Category.{v} C› Y Z) :
    Edge ‹Category.{v} C› X Z :=
  @CategoryStruct.comp C ‹Category.{v} C›.toCategoryStruct X Y Z f g

abbrev identityArrow (H : Category.{v} C) (X : C) : CArrow H :=
  @Arrow.mk C H X X (Hid H X)

abbrev identityArrowMap (H : Category.{v} C) {X Y : C} (f : Edge H X Y) :
    identityArrow H X ⟶ identityArrow H Y :=
  @Arrow.homMk C H (identityArrow H X) (identityArrow H Y) f f (by
    simp [identityArrow, Hid])

abbrev targetArrowMap (H : Category.{v} C) (f : CArrow H) :
    f ⟶ identityArrow H f.right :=
  @Arrow.homMk C H f (identityArrow H f.right) f.hom (Hid H f.right) (by
    simp [identityArrow, Hid])

lemma Hcast_comp_symm {X Y : C} (h : X = Y) :
    @CategoryStruct.comp C H.toCategoryStruct X Y X
      (@eqToHom C H.toCategoryStruct X Y h)
      (@eqToHom C H.toCategoryStruct Y X h.symm) =
    @CategoryStruct.id C H.toCategoryStruct X := by
  cases h
  simp

lemma Hcast_symm_comp_self {X Y : C} (h : X = Y) :
    @CategoryStruct.comp C H.toCategoryStruct Y X Y
      (@eqToHom C H.toCategoryStruct Y X h.symm)
      (@eqToHom C H.toCategoryStruct X Y h) =
    @CategoryStruct.id C H.toCategoryStruct Y := by
  cases h
  simp

/-- The total functor on vertical arrows and squares, with its base categories pinned. -/
abbrev totalArrowFunctor : VerticalArrow D ⥤ CArrow H where
  obj f := @Arrow.mk C H _ _ (U.vMap f.hom)
  map α := @Arrow.homMk C H _ _
    (U.hMap α.top) (U.hMap α.bottom) (commutativeSquares.w (U.map α.cell))
  map_id f := Arrow.hom_ext _ _ (U.hMap_id f.src) (U.hMap_id f.tgt)
  map_comp α β := Arrow.hom_ext _ _ (U.hMap_comp α.top β.top)
    (U.hMap_comp α.bottom β.bottom)

/-- The original concrete, strictly monadic and right-connected presentation. -/
structure Presentation (F : CArrow H ⥤ VerticalArrow D) where
  /-- The object component of the concrete double functor is the identity. -/
  obj_eq (a : C) : U.obj a = a
  /-- Its horizontal component is also the identity, up to those object equalities. -/
  hMap_eq {a b : C} (p : Edge H a b) :
    U.hMap p = Hcomp H (Hcomp H (Hcast H (obj_eq a)) p) (Hcast H (obj_eq b).symm)
  /-- A left adjoint supplies the monad induced on ordinary arrows. -/
  adj : F ⊣ totalArrowFunctor (D := D) H V U
  /-- The strict EM comparison has a strict two-sided inverse. -/
  inverse : StrictEMInverse adj
  /-- The other strict inverse law. -/
  comparison_inverse : Monad.comparison adj ⋙ inverse.inverse = 𝟭 (VerticalArrow D)
  /-- The distinguished target-connected square for every structured vertical arrow. -/
  targetCell (f : VerticalArrow D) :
    D.Cell (Hcomp H (Hcast H (obj_eq f.src).symm) (U.vMap f.hom))
      (Hcast H (obj_eq f.tgt).symm) f.hom (edgeId V (U.obj f.tgt))

namespace Presentation

variable {F : CArrow H ⥤ VerticalArrow D}
  (P : Presentation (D := D) H V U F)

/-- The underlying identity-arrow comparison, including the object-identity transport. -/
def identityIso (X : C) :
    (totalArrowFunctor (D := D) H V U).obj (VerticalArrow.id X) ≅
      identityArrow H X :=
  @Arrow.isoMk C H _ _ (eqToIso (P.obj_eq X)) (eqToIso (P.obj_eq X)) (by
    change Hcomp H (Hcast H (P.obj_eq X)) (Hid H X) =
      Hcomp H (U.vMap (edgeId V X)) (Hcast H (P.obj_eq X))
    rw [U.vMap_id]
    exact (Category.comp_id (self := H) _).trans (Category.id_comp (self := H) _).symm)

/-- The horizontal square on an ordinary map, between vertical identity arrows. -/
def identitySquare {X Y : C} (f : Edge H X Y) :
    Square D (VerticalArrow.id X) (VerticalArrow.id Y) where
  top := f
  bottom := f
  cell := D.vId f

/-- The distinguished target square, packaged as a morphism of total vertical arrows. -/
def targetSquare (f : VerticalArrow D) :
    Square D f (VerticalArrow.id
      ((totalArrowFunctor (D := D) H V U).obj f).right) where
  top := Hcomp H (Hcast H (P.obj_eq f.src).symm) (U.vMap f.hom)
  bottom := Hcast H (P.obj_eq f.tgt).symm
  cell := P.targetCell f

/-- The underlying square of a transported identity square is `(f,f)`. -/
lemma identitySquare_underlying {X Y : C}
    (f : Edge H X Y) :
    (totalArrowFunctor (D := D) H V U).map (identitySquare (D := D) H V f) ≫
        (identityIso (D := D) H V U P Y).hom =
      (identityIso (D := D) H V U P X).hom ≫ identityArrowMap H f := by
  apply Arrow.hom_ext
  · change Hcomp H (U.hMap f) (Hcast H (P.obj_eq Y)) =
      Hcomp H (Hcast H (P.obj_eq X)) f
    rw [P.hMap_eq]
    dsimp only [Hcomp, Hcast, Hid]
    rw [Category.assoc (self := H),
      @Hcast_symm_comp_self C H _ _ (P.obj_eq Y), Category.comp_id (self := H)]
  · change Hcomp H (U.hMap f) (Hcast H (P.obj_eq Y)) =
      Hcomp H (Hcast H (P.obj_eq X)) f
    rw [P.hMap_eq]
    dsimp only [Hcomp, Hcast, Hid]
    rw [Category.assoc (self := H),
      @Hcast_symm_comp_self C H _ _ (P.obj_eq Y), Category.comp_id (self := H)]

/-- The transported target square has the exact underlying square required by Prop5(c). -/
lemma targetSquare_underlying (f : VerticalArrow D) :
    (totalArrowFunctor (D := D) H V U).map (targetSquare (D := D) H V U P f) ≫
        (identityIso (D := D) H V U P ((totalArrowFunctor (D := D) H V U).obj f).right).hom =
      targetArrowMap H ((totalArrowFunctor (D := D) H V U).obj f) := by
  apply Arrow.hom_ext
  · change Hcomp H (U.hMap (Hcomp H (Hcast H (P.obj_eq f.src).symm) (U.vMap f.hom)))
      (Hcast H (P.obj_eq (U.obj f.tgt))) = U.vMap f.hom
    rw [P.hMap_eq]
    dsimp only [Hcomp, Hcast, Hid]
    rw [Category.assoc (self := H), @Hcast_symm_comp_self C H _ _ (P.obj_eq (U.obj f.tgt)),
      Category.comp_id (self := H)]
    rw [← Category.assoc (self := H), @Hcast_comp_symm C H _ _ (P.obj_eq f.src),
      Category.id_comp (self := H)]
  · change Hcomp H (U.hMap (Hcast H (P.obj_eq f.tgt).symm))
      (Hcast H (P.obj_eq (U.obj f.tgt))) = Hid H (U.obj f.tgt)
    rw [P.hMap_eq]
    dsimp only [Hcomp, Hcast, Hid]
    rw [Category.assoc (self := H),
      @Hcast_symm_comp_self C H _ _ (P.obj_eq (U.obj f.tgt))]
    rw [@Hcast_comp_symm C H _ _ (P.obj_eq f.tgt)]
    exact Category.id_comp (self := H) _

/-- Derive the accepted raw Prop5 cells from the original concrete presentation. -/
def rawCodomainCells : RawCodomainCells P.adj where
  identityObj := VerticalArrow.id
  identityIso := identityIso (D := D) H V U P
  identityMap := identitySquare (D := D) H V
  identityMap_underlying := identitySquare_underlying (D := D) H V U P
  targetCell := targetSquare (D := D) H V U P
  targetCell_underlying := targetSquare_underlying (D := D) H V U P

/-- The normalized identity-connected monad data induced by those concrete cells. -/
noncomputable def identityConnectedData : IdentityConnectedData P.adj.toMonad :=
  CategoryTheory.Monad.identityConnectedData P.adj P.rawCodomainCells P.inverse

end Presentation
end CategoryTheory.MorphismProperty.AlgebraicWFS.StrictRecognition
