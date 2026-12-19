/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import AlgebraCarrierIso
public import CodomainRecognition
public import Mathlib.CategoryTheory.Monad.Monadicity

/-!
# Identity-connected monad data from a concrete arrow presentation

A presentation supplies identity vertical arrows, their ordinary horizontal squares, and the
right-connected squares. A strict inverse of the Eilenberg--Moore comparison transports these
cells to Bourke--Garner's identity-connected monad data. The presentation is the ordinary arrow
abstraction of the cells obtained from a concrete double category after its comparison transports.
This file does not construct those comparison transports or an algebraic weak factorization system.
-/

public section

universe v u w z

namespace CategoryTheory.Monad

open CategoryTheory

variable {C : Type u} [Category.{v} C] {D : Type z} [Category.{w} D]
  {R : D ⥤ Arrow C} {F : Arrow C ⥤ D} (adj : F ⊣ R)

/-- Identity and right-connected squares for a functor into the category of ordinary arrows. -/
structure RawCodomainCells (adj : F ⊣ R) where
  /-- The structured identity arrow at every base object. -/
  identityObj (X : C) : D
  /-- Its underlying ordinary arrow is identified with the ordinary identity. -/
  identityIso (X : C) : R.obj (identityObj X) ≅ Arrow.mk (𝟙 X)
  /-- The structured horizontal square between identity vertical arrows. -/
  identityMap {X Y : C} (f : X ⟶ Y) : identityObj X ⟶ identityObj Y
  /-- The underlying square becomes the prescribed ordinary horizontal square. -/
  identityMap_underlying {X Y : C} (f : X ⟶ Y) :
    R.map (identityMap f) ≫ (identityIso Y).hom =
      (identityIso X).hom ≫
        (Arrow.homMk f f (by simp) : Arrow.mk (𝟙 X) ⟶ Arrow.mk (𝟙 Y))
  /-- The distinguished right-connected square for every structured vertical arrow. -/
  targetCell (x : D) : x ⟶ identityObj (R.obj x).right
  /-- It maps to the ordinary square from an arrow to the identity on its codomain. -/
  targetCell_underlying (x : D) :
    R.map (targetCell x) ≫ (identityIso (R.obj x).right).hom =
      (Arrow.homMk (R.obj x).hom (𝟙 (R.obj x).right) (by simp) :
        R.obj x ⟶ Arrow.mk (𝟙 (R.obj x).right))

/-- Strict right-inverse data for the Eilenberg--Moore comparison functor.

Only this one-sided strict inverse, on EM objects and morphisms, is needed for the cell transport
below; this structure does not by itself assert an equivalence of categories. -/
structure StrictEMInverse where
  /-- The chosen lift of EM algebras to the structured-arrow category. -/
  inverse : adj.toMonad.Algebra ⥤ D
  /-- The inverse followed by comparison is literally the identity functor. -/
  inverse_comparison : inverse ⋙ Monad.comparison adj = 𝟭 adj.toMonad.Algebra

namespace RawCodomainCells

/-- The algebra on an exact identity arrow obtained from the structured identity arrow. -/
abbrev normalizedIdentityAlgebra (cells : RawCodomainCells adj) (X : C) :
    adj.toMonad.Algebra :=
  Algebra.ofCarrierIso ((Monad.comparison adj).obj (cells.identityObj X)) (cells.identityIso X)

/-- The same identity algebra, packaged at its exact identity carrier. -/
abbrev normalizedIdentityAlgebraOn (cells : RawCodomainCells adj) (X : C) :
    IdentityAlgebraOn adj.toMonad X where
  str := (adj.toMonad : Arrow C ⥤ Arrow C).map (cells.identityIso X).inv ≫
    ((Monad.comparison adj).obj (cells.identityObj X)).a ≫ (cells.identityIso X).hom
  unit := by
    with_unfolding_all exact (normalizedIdentityAlgebra adj cells X).unit
  assoc := by
    with_unfolding_all exact (normalizedIdentityAlgebra adj cells X).assoc

/-- An ordinary horizontal square gives an algebra map between normalized identity algebras. -/
def normalizedIdentityMap (cells : RawCodomainCells adj) {X Y : C} (f : X ⟶ Y) :
    (normalizedIdentityAlgebraOn adj cells X).toAlgebra ⟶
      (normalizedIdentityAlgebraOn adj cells Y).toAlgebra := by
  with_unfolding_all
  exact Algebra.mapOfCarrierIso
    (a := (Monad.comparison adj).obj (cells.identityObj X))
    (b := (Monad.comparison adj).obj (cells.identityObj Y))
    (cells.identityIso X) (cells.identityIso Y)
    ((Monad.comparison adj).map (cells.identityMap f))

@[simp] lemma normalizedIdentityMap_f (cells : RawCodomainCells adj) {X Y : C} (f : X ⟶ Y) :
    (normalizedIdentityMap adj cells f).f =
      (Arrow.homMk f f (by simp) : Arrow.mk (𝟙 X) ⟶ Arrow.mk (𝟙 Y)) := by
  -- Expose only the normalized map and its packaged identity-algebra endpoints.
  dsimp [normalizedIdentityMap, normalizedIdentityAlgebraOn, normalizedIdentityAlgebra]
  change (cells.identityIso X).inv ≫ R.map (cells.identityMap f) ≫ (cells.identityIso Y).hom =
    Arrow.homMk f f (by simp)
  calc
    (cells.identityIso X).inv ≫ R.map (cells.identityMap f) ≫ (cells.identityIso Y).hom =
        (cells.identityIso X).inv ≫ (cells.identityIso X).hom ≫
          (Arrow.homMk f f (by simp) : Arrow.mk (𝟙 X) ⟶ Arrow.mk (𝟙 Y)) :=
      congrArg (fun q => (cells.identityIso X).inv ≫ q) (cells.identityMap_underlying f)
    _ = _ := by rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The algebra map between identity algebras along an ordinary base morphism. -/
def codomainAdjustment (cells : RawCodomainCells adj) {X Y : C} (f : X ⟶ Y) :
    normalizedIdentityAlgebra adj cells X ⟶ normalizedIdentityAlgebra adj cells Y :=
  cells.normalizedIdentityMap adj f

@[simp] lemma codomainAdjustment_f (cells : RawCodomainCells adj) {X Y : C} (f : X ⟶ Y) :
    (codomainAdjustment adj cells f).f =
      (Arrow.homMk f f (by simp) :
        (normalizedIdentityAlgebra adj cells X).A ⟶
          (normalizedIdentityAlgebra adj cells Y).A) := by
  exact cells.normalizedIdentityMap_f adj f

/-- The right-connected algebra map out of a comparison algebra on a structured arrow. -/
def normalizedConnected (cells : RawCodomainCells adj) (x : D) :
    (Monad.comparison adj).obj x ⟶
      normalizedIdentityAlgebra adj cells (((Monad.comparison adj).obj x).A).right := by
  with_unfolding_all
  exact (Monad.comparison adj).map (cells.targetCell x) ≫
    (Algebra.isoOfCarrierIso ((Monad.comparison adj).obj (cells.identityObj (R.obj x).right))
      (cells.identityIso (R.obj x).right)).hom

@[simp] lemma normalizedConnected_f (cells : RawCodomainCells adj) (x : D) :
    (normalizedConnected adj cells x).f =
      (Arrow.homMk (((Monad.comparison adj).obj x).A).hom
        (𝟙 (((Monad.comparison adj).obj x).A).right) (by simp) :
        ((Monad.comparison adj).obj x).A ⟶
          (normalizedIdentityAlgebra adj cells (((Monad.comparison adj).obj x).A).right).A) := by
  -- Preserve the actual EM comparison carrier in the ordinary square equation.
  with_unfolding_all
  exact cells.targetCell_underlying x

end RawCodomainCells

namespace StrictEMInverse

lemma comparison_inverse_obj (inverse : StrictEMInverse adj) (a : adj.toMonad.Algebra) :
    (Monad.comparison adj).obj (inverse.inverse.obj a) = a := by
  exact congrArg (fun K : adj.toMonad.Algebra ⥤ adj.toMonad.Algebra => K.obj a)
    inverse.inverse_comparison

end StrictEMInverse

/-- The underlying ordinary-arrow iso from an EM object to its strict comparison preimage. -/
def inverseArrowIso (inverse : StrictEMInverse adj) (a : adj.toMonad.Algebra) :
    a.A ≅ ((Monad.comparison adj).obj (inverse.inverse.obj a)).A := by
  simpa only [Monad.forget_obj] using
    adj.toMonad.forget.mapIso (eqToIso (inverse.comparison_inverse_obj adj a)).symm

/-- The right-connected algebra map obtained from the strictly inverted comparison. -/
noncomputable def normalizedConnectedViaInverse (cells : RawCodomainCells adj)
    (inverse : StrictEMInverse adj) (a : adj.toMonad.Algebra) :
    a ⟶ cells.normalizedIdentityAlgebra adj a.A.right :=
  (eqToIso (inverse.comparison_inverse_obj adj a)).inv ≫
    cells.normalizedConnected adj (inverse.inverse.obj a) ≫
    cells.codomainAdjustment adj (inv (inverseArrowIso adj inverse a).hom.right)

@[simp] lemma normalizedConnectedViaInverse_f (cells : RawCodomainCells adj)
    (inverse : StrictEMInverse adj) (a : adj.toMonad.Algebra) :
    (normalizedConnectedViaInverse adj cells inverse a).f =
      (Arrow.homMk a.A.hom (𝟙 a.A.right) (by simp) :
        a.A ⟶ Arrow.mk (𝟙 a.A.right)) := by with_unfolding_all
  let bridge := inverseArrowIso adj inverse a
  have hb : (eqToHom (inverse.comparison_inverse_obj adj a).symm).f = bridge.hom := by
    rfl
  dsimp [normalizedConnectedViaInverse]
  simp only [RawCodomainCells.normalizedConnected_f, RawCodomainCells.codomainAdjustment_f]
  apply Arrow.hom_ext
  · change bridge.hom.left ≫ (((Monad.comparison adj).obj (inverse.inverse.obj a)).A).hom ≫
      inv bridge.hom.right = a.A.hom
    rw [← Category.assoc, Arrow.w, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · simp only [← Category.assoc, Arrow.comp_right, Arrow.homMk_right,
      congrArg Arrow.Hom.right hb, Category.comp_id]
    change bridge.hom.right ≫ inv bridge.hom.right = 𝟙 a.A.right
    exact IsIso.hom_inv_id _

/-- Proposition 5 data induced by a concrete arrow presentation and a strict EM comparison. -/
noncomputable def identityConnectedData (cells : RawCodomainCells adj)
    (inverse : StrictEMInverse adj) :
    IdentityConnectedData adj.toMonad where
  identityAlgebra X := cells.normalizedIdentityAlgebraOn adj X
  identityMap := cells.normalizedIdentityMap adj
  identityMap_f := cells.normalizedIdentityMap_f adj
  connected := normalizedConnectedViaInverse adj cells inverse
  connected_f := normalizedConnectedViaInverse_f adj cells inverse

end CategoryTheory.Monad
