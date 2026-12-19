/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import CoalgebraSourceNormalization
public import CoalgebraCarrierIso

/-!
# Source-connected comonad data from a concrete arrow presentation

A presentation supplies identity vertical arrows, their ordinary horizontal squares, and the
left-connected source squares. A strict inverse of the co-Eilenberg--Moore comparison transports
these cells to source-connected comonad data. No factorization or AWFS comparison is asserted.
-/

@[expose] public section

universe v u w z

namespace CategoryTheory.Comonad

open CategoryTheory

variable {C : Type u} [Category.{v} C] {D : Type z} [Category.{w} D]
  {L : D ⥤ Arrow C} {R : Arrow C ⥤ D} (adj : L ⊣ R)

/-- Identity and left-connected source squares for a functor into ordinary arrows. -/
structure RawSourceCells (adj : L ⊣ R) where
  /-- The structured identity arrow at every base object. -/
  identityObj (X : C) : D
  /-- Its underlying ordinary arrow is identified with the ordinary identity. -/
  identityIso (X : C) : L.obj (identityObj X) ≅ Arrow.mk (𝟙 X)
  /-- The structured horizontal square between identity vertical arrows. -/
  identityMap {X Y : C} (f : X ⟶ Y) : identityObj X ⟶ identityObj Y
  /-- The underlying square becomes the prescribed ordinary horizontal square. -/
  identityMap_underlying {X Y : C} (f : X ⟶ Y) :
    L.map (identityMap f) ≫ (identityIso Y).hom =
      (identityIso X).hom ≫
        (Arrow.homMk f f (by simp) : Arrow.mk (𝟙 X) ⟶ Arrow.mk (𝟙 Y))
  /-- The distinguished source-connected square for every structured vertical arrow. -/
  sourceCell (x : D) : identityObj (L.obj x).left ⟶ x
  /-- It maps to the ordinary square from the identity on the source. -/
  sourceCell_underlying (x : D) :
    (identityIso (L.obj x).left).inv ≫ L.map (sourceCell x) =
      (Arrow.homMk (𝟙 (L.obj x).left) (L.obj x).hom (by simp) :
        Arrow.mk (𝟙 (L.obj x).left) ⟶ L.obj x)

/-- Strict right-inverse data for the co-Eilenberg--Moore comparison functor.

Only this one-sided strict inverse, on coalgebra objects and morphisms, is used below. A later
strict-double comparison also needs the other strict inverse law; it is not silently supplied. -/
structure StrictCoEMInverse where
  /-- The chosen lift of EM coalgebras to the structured-arrow category. -/
  inverse : adj.toComonad.Coalgebra ⥤ D
  /-- The inverse followed by comparison is literally the identity functor. -/
  inverse_comparison : inverse ⋙ Comonad.comparison adj = 𝟭 adj.toComonad.Coalgebra

namespace RawSourceCells

/-- The coalgebra on an exact identity arrow obtained from the structured identity arrow. -/
abbrev normalizedIdentityCoalgebra (cells : RawSourceCells adj) (X : C) :
    adj.toComonad.Coalgebra :=
  Coalgebra.ofCarrierIso ((Comonad.comparison adj).obj (cells.identityObj X))
    (cells.identityIso X)

/-- An ordinary horizontal square gives a coalgebra map between normalized identities. -/
def normalizedIdentityMap (cells : RawSourceCells adj) {X Y : C} (f : X ⟶ Y) :
    normalizedIdentityCoalgebra adj cells X ⟶ normalizedIdentityCoalgebra adj cells Y :=
  Coalgebra.mapOfCarrierIso (cells.identityIso X) (cells.identityIso Y)
    ((Comonad.comparison adj).map (cells.identityMap f))

@[simp] lemma normalizedIdentityMap_f (cells : RawSourceCells adj) {X Y : C}
    (f : X ⟶ Y) : (normalizedIdentityMap adj cells f).f =
      (Arrow.homMk f f (by simp) : Arrow.mk (𝟙 X) ⟶ Arrow.mk (𝟙 Y)) := by
  change (cells.identityIso X).inv ≫ L.map (cells.identityMap f) ≫
    (cells.identityIso Y).hom = Arrow.homMk f f (by simp)
  calc
    (cells.identityIso X).inv ≫ L.map (cells.identityMap f) ≫
        (cells.identityIso Y).hom =
        (cells.identityIso X).inv ≫ (cells.identityIso X).hom ≫
          (Arrow.homMk f f (by simp) : Arrow.mk (𝟙 X) ⟶ Arrow.mk (𝟙 Y)) :=
      congrArg (fun q => (cells.identityIso X).inv ≫ q)
        (cells.identityMap_underlying f)
    _ = _ := by rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The coalgebra map between identity coalgebras along an ordinary base morphism. -/
def sourceAdjustment (cells : RawSourceCells adj) {X Y : C} (f : X ⟶ Y) :
    normalizedIdentityCoalgebra adj cells X ⟶ normalizedIdentityCoalgebra adj cells Y :=
  cells.normalizedIdentityMap adj f

@[simp] lemma sourceAdjustment_f (cells : RawSourceCells adj) {X Y : C}
    (f : X ⟶ Y) : (sourceAdjustment adj cells f).f = Arrow.homMk f f (by simp) :=
  cells.normalizedIdentityMap_f adj f

/-- The source-connected coalgebra map into a comparison coalgebra on a structured arrow. -/
def normalizedSource (cells : RawSourceCells adj) (x : D) :
    normalizedIdentityCoalgebra adj cells
      ((Comonad.comparison adj).obj x).A.left ⟶ (Comonad.comparison adj).obj x :=
  (Coalgebra.isoOfCarrierIso ((Comonad.comparison adj).obj
    (cells.identityObj ((Comonad.comparison adj).obj x).A.left))
      (cells.identityIso ((Comonad.comparison adj).obj x).A.left)).inv ≫
        (Comonad.comparison adj).map (cells.sourceCell x)

@[simp] lemma normalizedSource_f (cells : RawSourceCells adj) (x : D) :
    (normalizedSource adj cells x).f = sourceSquare ((Comonad.comparison adj).obj x).A := by
  change (cells.identityIso (L.obj x).left).inv ≫ L.map (cells.sourceCell x) = _
  exact cells.sourceCell_underlying x

end RawSourceCells

namespace StrictCoEMInverse

lemma comparison_inverse_obj (inverse : StrictCoEMInverse adj) (a : adj.toComonad.Coalgebra) :
    (Comonad.comparison adj).obj (inverse.inverse.obj a) = a := by
  exact congrArg (fun K : adj.toComonad.Coalgebra ⥤ adj.toComonad.Coalgebra => K.obj a)
    inverse.inverse_comparison

end StrictCoEMInverse

/-- The underlying ordinary-arrow iso from an EM object to its strict comparison preimage. -/
def inverseArrowIso (inverse : StrictCoEMInverse adj) (a : adj.toComonad.Coalgebra) :
    a.A ≅ ((Comonad.comparison adj).obj (inverse.inverse.obj a)).A := by
  simpa only [Comonad.forget_obj] using
    adj.toComonad.forget.mapIso
      (eqToIso (inverse.comparison_inverse_obj adj a)).symm

/-- The source-connected coalgebra map obtained from the strictly inverted comparison. -/
noncomputable def normalizedSourceViaInverse (cells : RawSourceCells adj)
    (inverse : StrictCoEMInverse adj) (a : adj.toComonad.Coalgebra) :
    cells.normalizedIdentityCoalgebra adj a.A.left ⟶ a :=
  cells.sourceAdjustment adj (inverseArrowIso adj inverse a).hom.left ≫
    cells.normalizedSource adj (inverse.inverse.obj a) ≫
    (eqToIso (inverse.comparison_inverse_obj adj a)).hom

@[simp] lemma normalizedSourceViaInverse_f (cells : RawSourceCells adj)
    (inverse : StrictCoEMInverse adj) (a : adj.toComonad.Coalgebra) :
    (normalizedSourceViaInverse adj cells inverse a).f =
      (Arrow.homMk (𝟙 a.A.left) a.A.hom (by simp) :
        Arrow.mk (𝟙 a.A.left) ⟶ a.A) := by with_unfolding_all
  let bridge := inverseArrowIso adj inverse a
  have hb : (eqToHom (inverse.comparison_inverse_obj adj a)).f = bridge.inv := rfl
  dsimp [normalizedSourceViaInverse]
  simp only [RawSourceCells.sourceAdjustment_f, RawSourceCells.normalizedSource_f]
  apply Arrow.hom_ext
  · change bridge.hom.left ≫ 𝟙 _ ≫ bridge.inv.left = 𝟙 a.A.left
    rw [Category.id_comp]
    exact congrArg Arrow.Hom.left bridge.hom_inv_id
  · change bridge.hom.left ≫
      ((Comonad.comparison adj).obj (inverse.inverse.obj a)).A.hom ≫
        bridge.inv.right = a.A.hom
    rw [← Category.assoc, Arrow.w]
    have h := congrArg Arrow.Hom.right bridge.hom_inv_id
    simp only [Arrow.comp_right, Arrow.id_right] at h
    rw [Category.assoc, h, Category.comp_id]

/-- Proposition 5 source data induced by a concrete presentation and a strict co-EM inverse. -/
noncomputable def sourceConnectedData (cells : RawSourceCells adj)
    (inverse : StrictCoEMInverse adj) : ArrowSourceConnected adj.toComonad where
  idStr X := (cells.normalizedIdentityCoalgebra adj X).a
  idStr_counit X := (cells.normalizedIdentityCoalgebra adj X).counit
  idStr_coassoc X := (cells.normalizedIdentityCoalgebra adj X).coassoc
  idMap_h f := by
    have h := (cells.normalizedIdentityMap adj f).h
    rw [cells.normalizedIdentityMap_f adj f] at h
    exact h
  source_h a := by
    have h := (normalizedSourceViaInverse adj cells inverse a).h
    rw [normalizedSourceViaInverse_f] at h
    exact h

end CategoryTheory.Comonad
