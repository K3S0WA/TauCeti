/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Comma.Projection
public import TauCeti.CategoryTheory.Functor.KanExtension.MorphismProperty
public import TauCeti.CategoryTheory.MorphismProperty.Colimits
public import Mathlib.CategoryTheory.GuitartExact.KanExtension
public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.CategoryTheory.Limits.IsConnected

/-!
# Kan extensions along projections from structured arrows

A structured-arrow projection has an explicit discrete strict fiber at each object. Its inclusion
is initial for costructured arrows and final for structured arrows. This computes right Kan
extensions as products and left Kan extensions as coproducts, and hence preserves the lifting
classes used for cofibrant and fibrant diagram replacements, also after reindexing by an
equivalence. The corresponding squares are
Guitart exact, so the same comma categories compute ordinary pointwise Kan extensions.

## References

* J. Lurie, *Higher topos theory*, Proposition A.2.8.9.
* R. Guitart, *Relations et carrés exacts*.
-/

public section

noncomputable section

namespace CategoryTheory

open Category Limits

variable {D D' : Type*} [Category* D] [Category* D'] (f : D ⥤ D') (d' : D') (d : D)

namespace TwoSquare

/-- The commutative square formed by a costructured-arrow projection and its canonical
transformation to the constant arrow. -/
def costructuredArrowProj : TwoSquare (CostructuredArrow.proj f d')
    ((Functor.const _).obj (Discrete.mk PUnit.unit)) f (Functor.fromPUnit d') :=
  CostructuredArrow.ι d' f

/-- The transformation of the costructured-arrow projection square is the canonical arrow. -/
@[simp]
lemma costructuredArrowProj_app (X : CostructuredArrow f d') :
    (costructuredArrowProj f d').app X = X.hom := (rfl)

private def terminalPUnit : IsTerminal (Discrete.mk PUnit.unit) :=
  IsTerminal.ofUniqueHom (fun _Y => Discrete.eqToHom (Subsingleton.elim _ _))
    (fun _ _ => Subsingleton.elim _ _)

instance : (costructuredArrowProj f d').GuitartExact := by
  rw [TwoSquare.guitartExact_iff_final]
  rintro ⟨⟨⟩⟩
  let e := CostructuredArrow.equivalenceOfIsTerminal
    ((Functor.const (CostructuredArrow f d')).obj (Discrete.mk PUnit.unit)) terminalPUnit
  let i : (costructuredArrowProj f d').costructuredArrowRightwards
      (Discrete.mk PUnit.unit) ≅ e.functor :=
    NatIso.ofComponents (fun _ => CostructuredArrow.isoMk (Iso.refl _) (by
      simp [costructuredArrowProj, e, CostructuredArrow.equivalenceOfIsTerminal]))
    (fun {X Y} g => by
      apply CostructuredArrow.hom_ext
      simp [costructuredArrowProj, e, CostructuredArrow.equivalenceOfIsTerminal])
  rw [Functor.final_natIso_iff i]
  have := e.isEquivalence_functor
  infer_instance

/-- The commutative square formed by a structured-arrow projection and its canonical
transformation from the constant arrow. -/
def structuredArrowProj : TwoSquare ((Functor.const _).obj (Discrete.mk PUnit.unit))
    (StructuredArrow.proj d' f) (Functor.fromPUnit d') f :=
  StructuredArrow.ι d' f

/-- The transformation of the structured-arrow projection square is the canonical arrow. -/
@[simp]
lemma structuredArrowProj_app (X : StructuredArrow d' f) :
    (structuredArrowProj f d').app X = X.hom := (rfl)

private def initialPUnit : IsInitial (Discrete.mk PUnit.unit) :=
  IsInitial.ofUniqueHom (fun _Y => Discrete.eqToHom (Subsingleton.elim _ _))
    (fun _ _ => Subsingleton.elim _ _)

instance : (structuredArrowProj f d').GuitartExact := by
  rw [TwoSquare.guitartExact_iff_initial]
  rintro ⟨⟨⟩⟩
  let e := StructuredArrow.equivalenceOfIsInitial
    ((Functor.const (StructuredArrow d' f)).obj (Discrete.mk PUnit.unit)) initialPUnit
  let i : (structuredArrowProj f d').structuredArrowDownwards
      (Discrete.mk PUnit.unit) ≅ e.functor :=
    NatIso.ofComponents (fun _ => StructuredArrow.isoMk (Iso.refl _) (by
      simp [structuredArrowProj, e, StructuredArrow.equivalenceOfIsInitial]))
    (fun {X Y} g => by
      apply StructuredArrow.hom_ext
      simp [structuredArrowProj, e, StructuredArrow.equivalenceOfIsInitial])
  rw [Functor.initial_natIso_iff i]
  have := e.isEquivalence_functor
  infer_instance

end TwoSquare

/-- Pointwise left Kan existence at a costructured-arrow projection, transported through its
Guitart-exact square. -/
lemma hasPointwiseLeftKanExtensionAt_costructuredArrowProj {M : Type*} [Category* M]
    (F : D ⥤ M) [HasColimit (CostructuredArrow.proj f d' ⋙ F)] :
    f.HasPointwiseLeftKanExtensionAt F d' := by
  apply ((TwoSquare.costructuredArrowProj f d').hasPointwiseLeftKanExtensionAt_iff
    F (Discrete.mk PUnit.unit.{1})).1
  dsimp [Functor.HasPointwiseLeftKanExtensionAt]
  exact (Functor.Final.hasColimit_comp_iff
    ((TwoSquare.costructuredArrowProj f d').costructuredArrowRightwards
      (Discrete.mk PUnit.unit.{1}))
    (G := CostructuredArrow.proj f
      ((Functor.fromPUnit d').obj (Discrete.mk PUnit.unit.{1})) ⋙ F)).2 (by
        dsimp
        infer_instance)

/-- Pointwise right Kan existence at a structured-arrow projection, transported through its
Guitart-exact square. -/
lemma hasPointwiseRightKanExtensionAt_structuredArrowProj {M : Type*} [Category* M]
    (F : D ⥤ M) [HasLimit (StructuredArrow.proj d' f ⋙ F)] :
    f.HasPointwiseRightKanExtensionAt F d' := by
  apply ((TwoSquare.structuredArrowProj f d').hasPointwiseRightKanExtensionAt_iff
    F (Discrete.mk PUnit.unit.{1})).1
  dsimp [Functor.HasPointwiseRightKanExtensionAt]
  exact (Functor.Initial.hasLimit_comp_iff
    ((TwoSquare.structuredArrowProj f d').structuredArrowDownwards
      (Discrete.mk PUnit.unit.{1}))
    (G := StructuredArrow.proj
      ((Functor.fromPUnit d').obj (Discrete.mk PUnit.unit.{1})) f ⋙ F)).2 (by
        dsimp
        infer_instance)

namespace CostructuredArrow

/-- The inclusion of the strict fiber of `CostructuredArrow.proj f d'` at `d`.
The object and map statements below need the included object and arrow to be visible. -/
@[expose]
def projFiber : Discrete (f.obj d ⟶ d') ⥤ StructuredArrow d (CostructuredArrow.proj f d') :=
  (Discrete.functor fun g => CostructuredArrow.mk g).toStructuredArrow d
    (CostructuredArrow.proj f d') (fun _ => 𝟙 d) (by
      intro Y Z g
      cases Y
      cases Z
      obtain rfl := Discrete.eq_of_hom g
      simp)


/-- An object of the strict costructured-arrow fiber is the identity structured arrow on the
corresponding costructured arrow. -/
@[simp]
lemma projFiber_obj (X : Discrete (f.obj d ⟶ d')) :
    (projFiber f d' d).obj X =
      StructuredArrow.mk (Y := CostructuredArrow.mk X.as) (𝟙 d) := (rfl)

private def projFiberInitialObject (X : StructuredArrow d (CostructuredArrow.proj f d')) :
    CostructuredArrow (projFiber f d' d) X where
  left := ⟨f.map X.hom ≫ X.right.hom⟩
  right := ⟨⟨⟩⟩
  hom := StructuredArrow.homMk (f := (projFiber f d' d).obj ⟨f.map X.hom ≫ X.right.hom⟩)
    (f' := X) (CostructuredArrow.homMk (f := X.right)
      (f' := CostructuredArrow.mk (f.map X.hom ≫ X.right.hom)) X.hom)
    (by simp [projFiber, Functor.toStructuredArrow, Discrete.functor])


private lemma projFiberInitialObject_hom_right_left
    (X : StructuredArrow d (CostructuredArrow.proj f d')) :
    (projFiberInitialObject f d' d X).hom.right.left = X.hom :=
  (rfl)

/-- The underlying source map of a strict-fiber morphism is the identity. -/
@[simp]
lemma projFiber_map_right_left {X Y : Discrete (f.obj d ⟶ d')} (g : X ⟶ Y) :
    ((projFiber f d' d).map g).right.left = 𝟙 d := by
  cases X
  cases Y
  obtain rfl := Discrete.eq_of_hom g
  -- The strict-fiber inclusion sends the discrete identity to the identity in the source.
  rfl

instance : (projFiber f d' d).Initial where
  out X := by
    let z := projFiberInitialObject f d' d X
    have hright : ∀ Y : CostructuredArrow (projFiber f d' d) X,
        Y.hom.right.left = X.hom := by
      intro Y
      simpa [projFiber, Functor.toStructuredArrow] using StructuredArrow.w Y.hom
    have hz : ∀ Y : CostructuredArrow (projFiber f d' d) X,
        Y.left.as = f.map X.hom ≫ X.right.hom := by
      intro Y
      have hi := CostructuredArrow.w Y.hom.right
      simpa [hright Y, projFiber, Functor.toStructuredArrow, Discrete.functor] using hi.symm
    exact isConnected_of_isInitial _ (IsInitial.ofUniqueHom
      (fun Y => CostructuredArrow.homMk (f := Y) (f' := z)
        (Discrete.eqToHom (hz Y).symm) (by
          apply StructuredArrow.hom_ext
          apply CostructuredArrow.hom_ext
          rw [StructuredArrow.comp_right, CostructuredArrow.comp_left,
            projFiber_map_right_left, projFiberInitialObject_hom_right_left,
            hright Y]
          · dsimp only [projFiber, Functor.toStructuredArrow, Discrete.functor, z,
              projFiberInitialObject]
            simp))
      (fun Y m => by
        apply CostructuredArrow.hom_ext
        exact Subsingleton.elim _ _))

end CostructuredArrow

namespace StructuredArrow

/-- The inclusion of the strict fiber of `StructuredArrow.proj d' f` at `d`.
The object and map statements below need the included object and arrow to be visible. -/
@[expose]
def projFiber : Discrete (d' ⟶ f.obj d) ⥤ CostructuredArrow (StructuredArrow.proj d' f) d :=
  (Discrete.functor fun g => StructuredArrow.mk g).toCostructuredArrow (StructuredArrow.proj d' f) d
    (fun _ => 𝟙 d) (by
      intro Y Z g
      cases Y
      cases Z
      obtain rfl := Discrete.eq_of_hom g
      simp)


/-- An object of the strict structured-arrow fiber is the identity costructured arrow on the
corresponding structured arrow. -/
@[simp]
lemma projFiber_obj (X : Discrete (d' ⟶ f.obj d)) :
    (projFiber f d' d).obj X =
      CostructuredArrow.mk (Y := StructuredArrow.mk X.as) (𝟙 d) := (rfl)

private def projFiberTerminalObject (X : CostructuredArrow (StructuredArrow.proj d' f) d) :
    StructuredArrow X (StructuredArrow.projFiber f d' d) where
  left := ⟨⟨⟩⟩
  right := ⟨X.left.hom ≫ f.map X.hom⟩
  hom := CostructuredArrow.homMk
    (f := (StructuredArrow.projFiber f d' d).obj ⟨X.left.hom ≫ f.map X.hom⟩)
    (f' := X)
    (StructuredArrow.homMk (f := X.left)
      (f' := StructuredArrow.mk (X.left.hom ≫ f.map X.hom)) X.hom)
    (by simp [projFiber, Functor.toCostructuredArrow, Discrete.functor])


private lemma projFiberTerminalObject_hom_left_right
    (X : CostructuredArrow (StructuredArrow.proj d' f) d) :
    (projFiberTerminalObject f d' d X).hom.left.right = X.hom :=
  (rfl)

/-- The underlying source map of a strict-fiber morphism is the identity. -/
@[simp]
lemma projFiber_map_left_right {X Y : Discrete (d' ⟶ f.obj d)} (g : X ⟶ Y) :
    ((StructuredArrow.projFiber f d' d).map g).left.right = 𝟙 d := by
  cases X
  cases Y
  obtain rfl := Discrete.eq_of_hom g
  -- The strict-fiber inclusion sends the discrete identity to the identity in the source.
  rfl

instance : (projFiber f d' d).Final where
  out X := by
    let z := projFiberTerminalObject f d' d X
    have hleft : ∀ Y : StructuredArrow X (StructuredArrow.projFiber f d' d),
        Y.hom.left.right = X.hom := by
      intro Y
      simpa [projFiber, Functor.toCostructuredArrow] using CostructuredArrow.w Y.hom
    have hz : ∀ Y : StructuredArrow X (StructuredArrow.projFiber f d' d),
        Y.right.as = X.left.hom ≫ f.map X.hom := by
      intro Y
      have hi := StructuredArrow.w Y.hom.left
      simpa [hleft Y, projFiber, Functor.toCostructuredArrow, Discrete.functor] using hi.symm
    exact isConnected_of_isTerminal _ (IsTerminal.ofUniqueHom
      (fun Y => StructuredArrow.homMk (f := Y) (f' := z)
        (Discrete.eqToHom (hz Y)) (by
          apply CostructuredArrow.hom_ext
          apply StructuredArrow.hom_ext
          rw [CostructuredArrow.comp_left, StructuredArrow.comp_right,
            projFiber_map_left_right, projFiberTerminalObject_hom_left_right,
            hleft Y]
          · dsimp only [projFiber, Functor.toCostructuredArrow, Discrete.functor, z,
              projFiberTerminalObject]
            simp))
      (fun Y m => by
        apply StructuredArrow.hom_ext
        exact Subsingleton.elim _ _))

end StructuredArrow

/-- Right Kan extension along an equivalence-reindexed costructured-arrow projection preserves
componentwise trivial fibrations. -/
lemma trivialFibrations_ran_comp_costructuredArrowProj {M : Type*} [Category* M]
    [HomotopicalAlgebra.ModelCategory M]
    {K : Type*} [Category* K] (e : K ⥤ CostructuredArrow f d') [e.IsEquivalence]
    [∀ X : K ⥤ M, (e ⋙ CostructuredArrow.proj f d').HasRightKanExtension X]
    {X Y : K ⥤ M}
    [(e ⋙ CostructuredArrow.proj f d').HasPointwiseRightKanExtension X]
    [(e ⋙ CostructuredArrow.proj f d').HasPointwiseRightKanExtension Y]
    (τ : X ⟶ Y) (hτ : ∀ j, HomotopicalAlgebra.trivialFibrations M (τ.app j)) (d : D) :
    HomotopicalAlgebra.trivialFibrations M
      (((e ⋙ CostructuredArrow.proj f d').ran.map τ).app d) := by
  apply Functor.ran_map_mem (e ⋙ CostructuredArrow.proj f d')
    (HomotopicalAlgebra.trivialFibrations M) (fun d => ?_) τ hτ d
  let _ : (HomotopicalAlgebra.trivialFibrations M).IsStableUnderLimitsOfShape
      (StructuredArrow d (CostructuredArrow.proj f d')) :=
    MorphismProperty.IsStableUnderLimitsOfShape.of_initial
      (HomotopicalAlgebra.trivialFibrations M) (CostructuredArrow.projFiber f d' d)
  exact MorphismProperty.IsStableUnderLimitsOfShape.of_initial
    (HomotopicalAlgebra.trivialFibrations M)
    (StructuredArrow.pre d e (CostructuredArrow.proj f d')).asEquivalence.inverse

/-- Left Kan extension along an equivalence-reindexed structured-arrow projection preserves
componentwise trivial cofibrations. -/
lemma trivialCofibrations_lan_comp_structuredArrowProj {M : Type*} [Category* M]
    [HomotopicalAlgebra.ModelCategory M]
    {K : Type*} [Category* K] (e : K ⥤ StructuredArrow d' f) [e.IsEquivalence]
    [∀ X : K ⥤ M, (e ⋙ StructuredArrow.proj d' f).HasLeftKanExtension X]
    {X Y : K ⥤ M}
    [(e ⋙ StructuredArrow.proj d' f).HasPointwiseLeftKanExtension X]
    [(e ⋙ StructuredArrow.proj d' f).HasPointwiseLeftKanExtension Y]
    (τ : X ⟶ Y) (hτ : ∀ j, HomotopicalAlgebra.trivialCofibrations M (τ.app j)) (d : D) :
    HomotopicalAlgebra.trivialCofibrations M
      (((e ⋙ StructuredArrow.proj d' f).lan.map τ).app d) := by
  apply Functor.lan_map_mem (e ⋙ StructuredArrow.proj d' f)
    (HomotopicalAlgebra.trivialCofibrations M) (fun d => ?_) τ hτ d
  let _ : (HomotopicalAlgebra.trivialCofibrations M).IsStableUnderColimitsOfShape
      (CostructuredArrow (StructuredArrow.proj d' f) d) :=
    MorphismProperty.IsStableUnderColimitsOfShape.of_final
      (HomotopicalAlgebra.trivialCofibrations M) (StructuredArrow.projFiber f d' d)
  exact MorphismProperty.IsStableUnderColimitsOfShape.of_final
    (HomotopicalAlgebra.trivialCofibrations M)
    (CostructuredArrow.pre e (StructuredArrow.proj d' f) d).asEquivalence.inverse

end CategoryTheory
