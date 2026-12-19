/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicAlgebraComposition

/-!
# Category laws for composition of second-factor algebras

The unit and associativity laws of indexed second-factor algebras are proved through equality of
lifting operations. Dependent structure extensionality is used only to identify the displayed
underlying arrows after the corresponding ordinary category law.
-/

public section

namespace CategoryTheory.MorphismProperty.AlgebraicWFS

open CategoryTheory
open FunctorialFactorizationData

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  (A : AlgebraicWFS L R)

namespace CoalgebraLiftOperation

variable {A} {X Y : C} {a b : X ⟶ Y}

/-- Cast a square to `Arrow.mk b` along an equality `a = b`, yielding a square to `Arrow.mk a`.
The two ordinary components are unchanged, as the computation lemmas below show. -/
@[expose] def castSquare (h : a = b) {q : Arrow C} (square : q ⟶ Arrow.mk b) :
    q ⟶ Arrow.mk a := by
  cases h
  exact square

@[simp] lemma castSquare_rfl (h : a = a) {q : Arrow C} (square : q ⟶ Arrow.mk a) :
    castSquare h square = square := by
  cases h
  rfl

@[simp] lemma castSquare_left (h : a = b) {q : Arrow C} (square : q ⟶ Arrow.mk b) :
    (castSquare h square).left = square.left := by
  cases h
  rfl

@[simp] lemma castSquare_right (h : a = b) {q : Arrow C} (square : q ⟶ Arrow.mk b) :
    (castSquare h square).right = square.right := by
  cases h
  rfl

/-- Elimination and computation for a transport of a full algebra along an equality of underlying
morphisms. Generic equality induction makes this a single reusable computation rule. -/
lemma ofAlgebra_transport_lift (h : a = b) (s : AlgebraOn A (Arrow.mk a))
    {q : Arrow C} (k : CoalgebraOn A q) (square : q ⟶ Arrow.mk b) :
    (ofAlgebra (h ▸ s)).lift k square = (ofAlgebra s).lift k (castSquare h square) := by
  cases h
  rfl

end CoalgebraLiftOperation

namespace VerticalAlgebra

variable {A} {X Y : C}

/-- Extensionality for indexed algebras: identify their underlying morphisms, and their algebra
fields after substitution along precisely that equality. -/
@[ext (iff := false)] theorem ext {f g : VerticalAlgebra A X Y} (hom : f.hom = g.hom)
    (algebra : hom ▸ f.algebra = g.algebra) : f = g := by
  cases f
  cases g
  cases hom
  cases algebra
  rfl

/-- The identity algebra is a strict left unit for composite algebras. -/
@[simp] theorem id_comp (f : VerticalAlgebra A X Y) :
    (CoalgebraLiftOperation.identityVerticalAlgebra (A := A) X).comp f = f := by
  let h : ((CoalgebraLiftOperation.identityVerticalAlgebra (A := A) X).comp f).hom = f.hom :=
    Category.id_comp f.hom
  apply VerticalAlgebra.ext h
  apply AlgebraOn.ext_of_lift_eq A
  intro q k square
  have hs : CoalgebraLiftOperation.compSecondSquare
      (CoalgebraLiftOperation.identityVerticalAlgebra (A := A) X) f
        (CoalgebraLiftOperation.castSquare h square) = square := by
    apply Arrow.hom_ext
    · calc
        _ = (CoalgebraLiftOperation.castSquare h square).left ≫
            (CoalgebraLiftOperation.identityVerticalAlgebra (A := A) X).hom :=
          CoalgebraLiftOperation.compSecondSquare_left _ _ _
        _ = (CoalgebraLiftOperation.castSquare h square).left ≫ 𝟙 X := rfl
        _ = (CoalgebraLiftOperation.castSquare h square).left := Category.comp_id _
        _ = square.left := CoalgebraLiftOperation.castSquare_left h square
    · exact (CoalgebraLiftOperation.compSecondSquare_right _ _ _).trans
        (CoalgebraLiftOperation.castSquare_right h square)
  calc
    _ = (CoalgebraLiftOperation.ofAlgebra
        ((CoalgebraLiftOperation.identityVerticalAlgebra (A := A) X).comp f).algebra).lift k
          (CoalgebraLiftOperation.castSquare h square) :=
      CoalgebraLiftOperation.ofAlgebra_transport_lift h _ k square
    _ = (CoalgebraLiftOperation.compOperation
        (CoalgebraLiftOperation.identityVerticalAlgebra (A := A) X) f).lift k
          (CoalgebraLiftOperation.castSquare h square) :=
      congrArg (fun op ↦ op.lift k (CoalgebraLiftOperation.castSquare h square))
        (ofAlgebra_comp _ _)
    _ = (CoalgebraLiftOperation.ofAlgebra
        (CoalgebraLiftOperation.identityVerticalAlgebra (A := A) X).algebra).lift k
          (CoalgebraLiftOperation.compFirstSquare
            (CoalgebraLiftOperation.identityVerticalAlgebra (A := A) X) f k
              (CoalgebraLiftOperation.castSquare h square)) :=
      CoalgebraLiftOperation.compOperation_lift _ _ _ _
    _ = (CoalgebraLiftOperation.identityOperation (A := A) X).lift k
        (CoalgebraLiftOperation.compFirstSquare
          (CoalgebraLiftOperation.identityVerticalAlgebra (A := A) X) f k
            (CoalgebraLiftOperation.castSquare h square)) :=
      congrArg (fun op ↦ op.lift k (CoalgebraLiftOperation.compFirstSquare
        (CoalgebraLiftOperation.identityVerticalAlgebra (A := A) X) f k
          (CoalgebraLiftOperation.castSquare h square)))
        (CoalgebraLiftOperation.ofAlgebra_identityAlgebra (A := A) X)
    _ = (CoalgebraLiftOperation.compFirstSquare
        (CoalgebraLiftOperation.identityVerticalAlgebra (A := A) X) f k
          (CoalgebraLiftOperation.castSquare h square)).right := rfl
    _ = (CoalgebraLiftOperation.ofAlgebra f.algebra).lift k
        (CoalgebraLiftOperation.compSecondSquare
          (CoalgebraLiftOperation.identityVerticalAlgebra (A := A) X) f
            (CoalgebraLiftOperation.castSquare h square)) :=
      CoalgebraLiftOperation.compFirstSquare_right _ _ _ _
    _ = (CoalgebraLiftOperation.ofAlgebra f.algebra).lift k square :=
      congrArg (fun σ ↦ (CoalgebraLiftOperation.ofAlgebra f.algebra).lift k σ) hs

/-- The identity algebra is a strict right unit for composite algebras. -/
@[simp] theorem comp_id (f : VerticalAlgebra A X Y) :
    f.comp (CoalgebraLiftOperation.identityVerticalAlgebra (A := A) Y) = f := by
  let h : (f.comp (CoalgebraLiftOperation.identityVerticalAlgebra (A := A) Y)).hom = f.hom :=
    Category.comp_id f.hom
  apply VerticalAlgebra.ext h
  apply AlgebraOn.ext_of_lift_eq A
  intro q k square
  have hs : CoalgebraLiftOperation.compFirstSquare f
      (CoalgebraLiftOperation.identityVerticalAlgebra (A := A) Y) k
        (CoalgebraLiftOperation.castSquare h square) = square := by
    apply Arrow.hom_ext
    · exact (CoalgebraLiftOperation.compFirstSquare_left _ _ _ _).trans
        (CoalgebraLiftOperation.castSquare_left h square)
    · calc
        _ = (CoalgebraLiftOperation.ofAlgebra
            (CoalgebraLiftOperation.identityVerticalAlgebra (A := A) Y).algebra).lift k
              (CoalgebraLiftOperation.compSecondSquare f
                (CoalgebraLiftOperation.identityVerticalAlgebra (A := A) Y)
                  (CoalgebraLiftOperation.castSquare h square)) :=
          CoalgebraLiftOperation.compFirstSquare_right _ _ _ _
        _ = (CoalgebraLiftOperation.identityOperation (A := A) Y).lift k
            (CoalgebraLiftOperation.compSecondSquare f
              (CoalgebraLiftOperation.identityVerticalAlgebra (A := A) Y)
                (CoalgebraLiftOperation.castSquare h square)) :=
          congrArg (fun op ↦ op.lift k (CoalgebraLiftOperation.compSecondSquare f
            (CoalgebraLiftOperation.identityVerticalAlgebra (A := A) Y)
              (CoalgebraLiftOperation.castSquare h square)))
            (CoalgebraLiftOperation.ofAlgebra_identityAlgebra (A := A) Y)
        _ = (CoalgebraLiftOperation.compSecondSquare f
            (CoalgebraLiftOperation.identityVerticalAlgebra (A := A) Y)
              (CoalgebraLiftOperation.castSquare h square)).right := rfl
        _ = (CoalgebraLiftOperation.castSquare h square).right :=
          CoalgebraLiftOperation.compSecondSquare_right _ _ _
        _ = square.right := CoalgebraLiftOperation.castSquare_right h square
  calc
    _ = (CoalgebraLiftOperation.ofAlgebra
        (f.comp (CoalgebraLiftOperation.identityVerticalAlgebra (A := A) Y)).algebra).lift k
          (CoalgebraLiftOperation.castSquare h square) :=
      CoalgebraLiftOperation.ofAlgebra_transport_lift h _ k square
    _ = (CoalgebraLiftOperation.compOperation f
        (CoalgebraLiftOperation.identityVerticalAlgebra (A := A) Y)).lift k
          (CoalgebraLiftOperation.castSquare h square) :=
      congrArg (fun op ↦ op.lift k (CoalgebraLiftOperation.castSquare h square))
        (ofAlgebra_comp _ _)
    _ = (CoalgebraLiftOperation.ofAlgebra f.algebra).lift k
        (CoalgebraLiftOperation.compFirstSquare f
          (CoalgebraLiftOperation.identityVerticalAlgebra (A := A) Y) k
            (CoalgebraLiftOperation.castSquare h square)) :=
      CoalgebraLiftOperation.compOperation_lift _ _ _ _
    _ = (CoalgebraLiftOperation.ofAlgebra f.algebra).lift k square :=
      congrArg (fun σ ↦ (CoalgebraLiftOperation.ofAlgebra f.algebra).lift k σ) hs

/-- Composition of indexed full algebras is strictly associative. -/
theorem comp_assoc {Z W : C} (f : VerticalAlgebra A X Y) (g : VerticalAlgebra A Y Z)
    (h : VerticalAlgebra A Z W) : (f.comp g).comp h = f.comp (g.comp h) := by
  let e : ((f.comp g).comp h).hom = (f.comp (g.comp h)).hom := Category.assoc _ _ _
  apply VerticalAlgebra.ext e
  apply AlgebraOn.ext_of_lift_eq A
  intro q k square
  have hsecond : CoalgebraLiftOperation.compSecondSquare (f.comp g) h
      (CoalgebraLiftOperation.castSquare e square) =
      CoalgebraLiftOperation.compSecondSquare g h
        (CoalgebraLiftOperation.compSecondSquare f (g.comp h) square) := by
    apply Arrow.hom_ext
    · calc
        _ = (CoalgebraLiftOperation.castSquare e square).left ≫ (f.hom ≫ g.hom) :=
          CoalgebraLiftOperation.compSecondSquare_left _ _ _
        _ = ((CoalgebraLiftOperation.castSquare e square).left ≫ f.hom) ≫ g.hom :=
          (Category.assoc _ _ _).symm
        _ = (square.left ≫ f.hom) ≫ g.hom :=
          congrArg (fun t ↦ (t ≫ f.hom) ≫ g.hom)
            (CoalgebraLiftOperation.castSquare_left e square)
        _ = (CoalgebraLiftOperation.compSecondSquare f (g.comp h) square).left ≫ g.hom :=
          congrArg (fun t ↦ t ≫ g.hom)
            (CoalgebraLiftOperation.compSecondSquare_left _ _ _).symm
        _ = _ := (CoalgebraLiftOperation.compSecondSquare_left _ _ _).symm
    · calc
        _ = (CoalgebraLiftOperation.castSquare e square).right :=
          CoalgebraLiftOperation.compSecondSquare_right _ _ _
        _ = square.right := CoalgebraLiftOperation.castSquare_right e square
        _ = (CoalgebraLiftOperation.compSecondSquare f (g.comp h) square).right :=
          (CoalgebraLiftOperation.compSecondSquare_right _ _ _).symm
        _ = _ := (CoalgebraLiftOperation.compSecondSquare_right _ _ _).symm
  have hinner : CoalgebraLiftOperation.compSecondSquare f g
      (CoalgebraLiftOperation.compFirstSquare (f.comp g) h k
        (CoalgebraLiftOperation.castSquare e square)) =
      CoalgebraLiftOperation.compFirstSquare g h k
        (CoalgebraLiftOperation.compSecondSquare f (g.comp h) square) := by
    apply Arrow.hom_ext
    · calc
        _ = (CoalgebraLiftOperation.compFirstSquare (f.comp g) h k
            (CoalgebraLiftOperation.castSquare e square)).left ≫ f.hom :=
          CoalgebraLiftOperation.compSecondSquare_left _ _ _
        _ = (CoalgebraLiftOperation.castSquare e square).left ≫ f.hom :=
          congrArg (fun t ↦ t ≫ f.hom) (CoalgebraLiftOperation.compFirstSquare_left _ _ _ _)
        _ = square.left ≫ f.hom :=
          congrArg (fun t ↦ t ≫ f.hom) (CoalgebraLiftOperation.castSquare_left e square)
        _ = (CoalgebraLiftOperation.compSecondSquare f (g.comp h) square).left :=
          (CoalgebraLiftOperation.compSecondSquare_left _ _ _).symm
        _ = _ := (CoalgebraLiftOperation.compFirstSquare_left _ _ _ _).symm
    · calc
        _ = (CoalgebraLiftOperation.compFirstSquare (f.comp g) h k
            (CoalgebraLiftOperation.castSquare e square)).right :=
          CoalgebraLiftOperation.compSecondSquare_right _ _ _
        _ = (CoalgebraLiftOperation.ofAlgebra h.algebra).lift k
            (CoalgebraLiftOperation.compSecondSquare (f.comp g) h
              (CoalgebraLiftOperation.castSquare e square)) :=
          CoalgebraLiftOperation.compFirstSquare_right _ _ _ _
        _ = (CoalgebraLiftOperation.ofAlgebra h.algebra).lift k
            (CoalgebraLiftOperation.compSecondSquare g h
              (CoalgebraLiftOperation.compSecondSquare f (g.comp h) square)) :=
          congrArg (fun σ ↦ (CoalgebraLiftOperation.ofAlgebra h.algebra).lift k σ) hsecond
        _ = _ := (CoalgebraLiftOperation.compFirstSquare_right _ _ _ _).symm
  have hfirst : CoalgebraLiftOperation.compFirstSquare f g k
      (CoalgebraLiftOperation.compFirstSquare (f.comp g) h k
        (CoalgebraLiftOperation.castSquare e square)) =
      CoalgebraLiftOperation.compFirstSquare f (g.comp h) k square := by
    apply Arrow.hom_ext
    · calc
        _ = (CoalgebraLiftOperation.compFirstSquare (f.comp g) h k
            (CoalgebraLiftOperation.castSquare e square)).left :=
          CoalgebraLiftOperation.compFirstSquare_left f g k
            (CoalgebraLiftOperation.compFirstSquare (f.comp g) h k
              (CoalgebraLiftOperation.castSquare e square))
        _ = (CoalgebraLiftOperation.castSquare e square).left :=
          CoalgebraLiftOperation.compFirstSquare_left (f.comp g) h k
            (CoalgebraLiftOperation.castSquare e square)
        _ = square.left := CoalgebraLiftOperation.castSquare_left e square
        _ = _ := (CoalgebraLiftOperation.compFirstSquare_left f (g.comp h) k square).symm
    · calc
        _ = (CoalgebraLiftOperation.ofAlgebra g.algebra).lift k
            (CoalgebraLiftOperation.compSecondSquare f g
              (CoalgebraLiftOperation.compFirstSquare (f.comp g) h k
                (CoalgebraLiftOperation.castSquare e square))) :=
          CoalgebraLiftOperation.compFirstSquare_right _ _ _ _
        _ = (CoalgebraLiftOperation.ofAlgebra g.algebra).lift k
            (CoalgebraLiftOperation.compFirstSquare g h k
              (CoalgebraLiftOperation.compSecondSquare f (g.comp h) square)) :=
          congrArg (fun σ ↦ (CoalgebraLiftOperation.ofAlgebra g.algebra).lift k σ) hinner
        _ = (CoalgebraLiftOperation.compOperation g h).lift k
            (CoalgebraLiftOperation.compSecondSquare f (g.comp h) square) :=
          (CoalgebraLiftOperation.compOperation_lift _ _ _ _).symm
        _ = (CoalgebraLiftOperation.ofAlgebra (g.comp h).algebra).lift k
            (CoalgebraLiftOperation.compSecondSquare f (g.comp h) square) :=
          congrArg (fun op ↦ op.lift k
            (CoalgebraLiftOperation.compSecondSquare f (g.comp h) square))
            (ofAlgebra_comp _ _).symm
        _ = _ := (CoalgebraLiftOperation.compFirstSquare_right _ _ _ _).symm
  calc
    _ = (CoalgebraLiftOperation.ofAlgebra ((f.comp g).comp h).algebra).lift k
        (CoalgebraLiftOperation.castSquare e square) :=
      CoalgebraLiftOperation.ofAlgebra_transport_lift e _ k square
    _ = (CoalgebraLiftOperation.compOperation (f.comp g) h).lift k
        (CoalgebraLiftOperation.castSquare e square) :=
      congrArg (fun op ↦ op.lift k (CoalgebraLiftOperation.castSquare e square))
        (ofAlgebra_comp _ _)
    _ = (CoalgebraLiftOperation.ofAlgebra (f.comp g).algebra).lift k
        (CoalgebraLiftOperation.compFirstSquare (f.comp g) h k
          (CoalgebraLiftOperation.castSquare e square)) :=
      CoalgebraLiftOperation.compOperation_lift _ _ _ _
    _ = (CoalgebraLiftOperation.compOperation f g).lift k
        (CoalgebraLiftOperation.compFirstSquare (f.comp g) h k
          (CoalgebraLiftOperation.castSquare e square)) :=
      congrArg (fun op ↦ op.lift k (CoalgebraLiftOperation.compFirstSquare (f.comp g) h k
        (CoalgebraLiftOperation.castSquare e square))) (ofAlgebra_comp _ _)
    _ = (CoalgebraLiftOperation.ofAlgebra f.algebra).lift k
        (CoalgebraLiftOperation.compFirstSquare f g k
          (CoalgebraLiftOperation.compFirstSquare (f.comp g) h k
            (CoalgebraLiftOperation.castSquare e square))) :=
      CoalgebraLiftOperation.compOperation_lift _ _ _ _
    _ = (CoalgebraLiftOperation.ofAlgebra f.algebra).lift k
        (CoalgebraLiftOperation.compFirstSquare f (g.comp h) k square) :=
      congrArg (fun σ ↦ (CoalgebraLiftOperation.ofAlgebra f.algebra).lift k σ) hfirst
    _ = (CoalgebraLiftOperation.compOperation f (g.comp h)).lift k square :=
      (CoalgebraLiftOperation.compOperation_lift _ _ _ _).symm
    _ = (CoalgebraLiftOperation.ofAlgebra (f.comp (g.comp h)).algebra).lift k square :=
      congrArg (fun op ↦ op.lift k square) (ofAlgebra_comp _ _).symm

end VerticalAlgebra

end CategoryTheory.MorphismProperty.AlgebraicWFS
