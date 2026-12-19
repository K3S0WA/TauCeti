/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import ComonadicSourceConnectedData
public import TauCeti.CategoryTheory.DoubleCategory.VerticalArrowCategory

/-!
# The original source-connected strictly comonadic presentation

This is the coalgebra recognition input, stated directly over the original strict double category.
It retains object identity, concrete horizontal maps, the vertical-arrow/square functor, both
strict co-EM inverse laws, and the distinguished identity-on-source cell. The source-normalized
comonad and its comonad isomorphism are derived below. No AWFS is assumed or claimed here.
-/

@[expose] public section

universe s v u w

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition

open CategoryTheory
open CategoryTheory.Comonad
open TauCeti StrictDoubleCategory DoubleCategoryStruct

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

abbrev sourceArrowMap (H : Category.{v} C) (f : CArrow H) :
    identityArrow H f.left ⟶ f :=
  @Arrow.homMk C H (identityArrow H f.left) f (Hid H f.left) f.hom (by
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

/-- The total functor on vertical arrows and squares, not `StrictDoubleFunctor.vFunctor`. -/
abbrev totalArrowFunctor : VerticalArrow D ⥤ CArrow H where
  obj f := @Arrow.mk C H _ _ (U.vMap f.hom)
  map α := @Arrow.homMk C H _ _
    (U.hMap α.top) (U.hMap α.bottom) (commutativeSquares.w (U.map α.cell))
  map_id f := Arrow.hom_ext _ _ (U.hMap_id f.src) (U.hMap_id f.tgt)
  map_comp α β := Arrow.hom_ext _ _ (U.hMap_comp α.top β.top)
    (U.hMap_comp α.bottom β.bottom)

/-- The original concrete, strictly comonadic and left-connected presentation. -/
structure ComonadicPresentation (F : CArrow H ⥤ VerticalArrow D) where
  /-- The object component of the concrete double functor is the identity. -/
  obj_eq (a : C) : U.obj a = a
  /-- Its horizontal component is also the identity, up to those object equalities. -/
  hMap_eq {a b : C} (p : Edge H a b) :
    U.hMap p = Hcomp H (Hcomp H (Hcast H (obj_eq a)) p) (Hcast H (obj_eq b).symm)
  /-- A right adjoint supplies the comonad induced on ordinary arrows. -/
  adj : totalArrowFunctor (D := D) H V U ⊣ F
  /-- The strict co-EM comparison has a strict two-sided inverse. -/
  inverse : StrictCoEMInverse adj
  /-- The other strict inverse law, retained for the later double-category comparison. -/
  comparison_inverse : Comonad.comparison adj ⋙ inverse.inverse = 𝟭 (VerticalArrow D)
  /-- The distinguished identity-on-source square for every structured vertical arrow. -/
  sourceCell (f : VerticalArrow D) :
    D.Cell (Hcast H (obj_eq f.src))
      (Hcomp H (U.vMap f.hom) (Hcast H (obj_eq f.tgt)))
      (edgeId V (U.obj f.src)) f.hom

namespace ComonadicPresentation

variable {F : CArrow H ⥤ VerticalArrow D}
  (P : ComonadicPresentation (D := D) H V U F)

/-- The underlying identity-arrow comparison, including object-identity transport. -/
def identityIso (X : C) :
    (totalArrowFunctor (D := D) H V U).obj (VerticalArrow.id X) ≅ identityArrow H X :=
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

/-- The distinguished source square, packaged as a morphism of total vertical arrows. -/
def sourceSquare (f : VerticalArrow D) :
    Square D (VerticalArrow.id ((totalArrowFunctor (D := D) H V U).obj f).left) f where
  top := Hcast H (P.obj_eq f.src)
  bottom := Hcomp H (U.vMap f.hom) (Hcast H (P.obj_eq f.tgt))
  cell := P.sourceCell f

/-- The transported identity square has precisely the ordinary underlying square `(f,f)`. -/
lemma identitySquare_underlying {X Y : C} (f : Edge H X Y) :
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

/-- The transported source square is exactly the ordinary `(1,f)` square. -/
lemma sourceSquare_underlying (f : VerticalArrow D) :
    (identityIso (D := D) H V U P
      ((totalArrowFunctor (D := D) H V U).obj f).left).inv ≫
        (totalArrowFunctor (D := D) H V U).map (sourceSquare (D := D) H V U P f) =
      sourceArrowMap H ((totalArrowFunctor (D := D) H V U).obj f) := by
  apply Arrow.hom_ext
  · change Hcomp H (Hcast H (P.obj_eq (U.obj f.src)).symm)
      (U.hMap (Hcast H (P.obj_eq f.src))) = Hid H (U.obj f.src)
    rw [P.hMap_eq]
    dsimp only [Hcomp, Hcast, Hid]
    rw [← Category.assoc (self := H)]
    rw [← Category.assoc (self := H)]
    rw [@Hcast_symm_comp_self C H _ _ (P.obj_eq (U.obj f.src)), Category.id_comp (self := H)]
    rw [@Hcast_comp_symm C H _ _ (P.obj_eq f.src)]
  · change Hcomp H (Hcast H (P.obj_eq (U.obj f.src)).symm)
      (U.hMap (Hcomp H (U.vMap f.hom) (Hcast H (P.obj_eq f.tgt)))) = U.vMap f.hom
    rw [P.hMap_eq]
    dsimp only [Hcomp, Hcast, Hid]
    simp only [Category.assoc (self := H)]
    rw [← Category.assoc (self := H),
      @Hcast_symm_comp_self C H _ _ (P.obj_eq (U.obj f.src)),
      Category.id_comp (self := H), @Hcast_comp_symm C H _ _ (P.obj_eq f.tgt),
      Category.comp_id (self := H)]

/-- The raw source cells derived from the original concrete presentation. -/
def rawSourceCells : RawSourceCells P.adj where
  identityObj := VerticalArrow.id
  identityIso := identityIso (D := D) H V U P
  identityMap := identitySquare (D := D) H V
  identityMap_underlying := identitySquare_underlying (D := D) H V U P
  sourceCell := sourceSquare (D := D) H V U P
  sourceCell_underlying := sourceSquare_underlying (D := D) H V U P

/-- Source-connected comonad data obtained by the genuine strict co-EM comparison. -/
noncomputable def sourceConnectedData : ArrowSourceConnected P.adj.toComonad :=
  Comonad.sourceConnectedData P.adj P.rawSourceCells P.inverse

/-- The strict source normalization of the original adjunction comonad. -/
noncomputable abbrev normalizedComonad : Comonad (CArrow H) :=
  P.sourceConnectedData.normalizedComonad

/-- The original adjunction comonad is isomorphic, as a comonad, to its normalization. -/
noncomputable def normalizedComonadIso : P.adj.toComonad ≅ P.normalizedComonad H V U :=
  P.sourceConnectedData.normalizationComonadIso

/-- The normalized comonad strictly preserves sources on counit components. -/
theorem normalizedComonad_counit_left (f : CArrow H) :
    ((P.normalizedComonad H V U).ε.app f).left = Hid H f.left :=
  Comonad.ArrowSourceConnected.normalizedComonad_ε_app_left P.sourceConnectedData f

/-- The normalized factorization, with top classes used only as raw bookkeeping. -/
noncomputable def topSourceFactorizationData :
    @FunctorialFactorizationData C H (⊤ : @MorphismProperty C H.toCategoryStruct) ⊤ :=
  P.sourceConnectedData.factorizationData (fun _ => by trivial) (fun _ => by trivial)

end ComonadicPresentation
end CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition
