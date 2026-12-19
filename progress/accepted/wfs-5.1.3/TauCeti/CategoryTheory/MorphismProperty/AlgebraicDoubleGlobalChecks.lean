/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicCoalgebraDoubleForgetful
public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicAlgebraDoubleForgetful
public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicUnderlyingChecks

/-!
# Joint ordinary-import checks for the algebraic double categories

For a general algebraic weak factorization system, this consumer uses the full indexed coalgebra
and algebra vertical categories and their strict double categories together. It checks actual
identity and composition edges, compatible cells, both pastings and representative boundary casts.
Concrete identity-left examples on `Type 0` provide non-vacuity, while the map from `Bool` to
`PUnit` remains outside the underlying left class.
-/

public section

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.GlobalConsumer

open CategoryTheory
open TauCeti StrictDoubleCategory DoubleCategoryStruct

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  (A : AlgebraicWFS L R)

section Coalgebra

/-- The identity vertical coalgebra has the underlying identity morphism. -/
example (X : C) :
    ((CoalgebraArrow.verticalCategory A).id X).hom = 𝟙 X := rfl

/-- Vertical coalgebra composition computes to ordinary composition in the specified order. -/
example {X Y Z : C} (f : CoalgebraArrow A X Y) (g : CoalgebraArrow A Y Z) :
    ((CoalgebraArrow.verticalCategory A).comp f g).hom = f.hom ≫ g.hom := rfl

/-- An arbitrary first factor supplies a full EM coalgebra, including counit and coassociativity. -/
example (f : Arrow C) : A.toComonad.Coalgebra :=
  (CoalgebraArrow.firstFactorCoalgebra A f).toCoalgebra

example {a b : C} (l : CoalgebraArrow A a b) :
    (CoalgebraArrow.doubleCategory A).hId l = ⟨CoalgebraArrow.Cell.hId A l⟩ := rfl

example {a b : C} (p : a ⟶ b) :
    (CoalgebraArrow.doubleCategory A).vId p = ⟨CoalgebraArrow.Cell.vId A p⟩ := rfl

example {a b c d e f : C} {p : a ⟶ b} {q : b ⟶ c} {r : d ⟶ e} {t : e ⟶ f}
    {l : CoalgebraArrow A a d} {m : CoalgebraArrow A b e} {n : CoalgebraArrow A c f}
    (α : CoalgebraArrow.Cell A p r l m) (β : CoalgebraArrow.Cell A q t m n) :
    (CoalgebraArrow.doubleCategory A).hComp ⟨α⟩ ⟨β⟩ =
      ⟨CoalgebraArrow.Cell.hComp A α β⟩ := rfl

example {a b c d e f : C} {p : a ⟶ b} {q : c ⟶ d} {r : e ⟶ f}
    {l : CoalgebraArrow A a c} {m : CoalgebraArrow A b d}
    {n : CoalgebraArrow A c e} {t : CoalgebraArrow A d f}
    (α : CoalgebraArrow.Cell A p q l m) (β : CoalgebraArrow.Cell A q r n t) :
    (CoalgebraArrow.doubleCategory A).vComp ⟨α⟩ ⟨β⟩ =
      ⟨CoalgebraArrow.Cell.vComp A α β⟩ := rfl

/-- The horizontal unit law is checked on an actual coalgebra cell with its boundary casts. -/
example {a b c d : C} {p : a ⟶ b} {q : c ⟶ d}
    {l : CoalgebraArrow A a c} {r : CoalgebraArrow A b d}
    (α : (CoalgebraArrow.doubleCategory A).Cell p q l r) :
    (CoalgebraArrow.doubleCategory A).hComp ((CoalgebraArrow.doubleCategory A).hId l) α =
      DoubleCategoryStruct.Cell.cast
        (D := (CoalgebraArrow.doubleCategory A).toDoubleCategoryStruct)
        (Category.id_comp p).symm (Category.id_comp q).symm rfl rfl α :=
  (CoalgebraArrow.doubleCategory A).hId_hComp α

/-- The vertical unit law transports the two structured vertical boundaries, not only their maps. -/
example {a b c d : C} {p : a ⟶ b} {q : c ⟶ d}
    {l : CoalgebraArrow A a c} {r : CoalgebraArrow A b d}
    (α : (CoalgebraArrow.doubleCategory A).Cell p q l r) :
    (CoalgebraArrow.doubleCategory A).vComp α ((CoalgebraArrow.doubleCategory A).vId q) =
      DoubleCategoryStruct.Cell.cast
        (D := (CoalgebraArrow.doubleCategory A).toDoubleCategoryStruct) rfl rfl
        (Category.comp_id (self := CoalgebraArrow.verticalCategory A) l).symm
        (Category.comp_id (self := CoalgebraArrow.verticalCategory A) r).symm α :=
  (CoalgebraArrow.doubleCategory A).vComp_vId α

/-- The middle-four law is available for a genuine two-by-two grid of coalgebra cells. -/
example {a b c d e f g k i : C} {p : a ⟶ b} {q : b ⟶ c} {r : d ⟶ e}
    {t : e ⟶ f} {x : g ⟶ k} {y : k ⟶ i} {l : CoalgebraArrow A a d}
    {m : CoalgebraArrow A b e} {n : CoalgebraArrow A c f} {l' : CoalgebraArrow A d g}
    {m' : CoalgebraArrow A e k} {n' : CoalgebraArrow A f i}
    (α : (CoalgebraArrow.doubleCategory A).Cell p r l m)
    (β : (CoalgebraArrow.doubleCategory A).Cell q t m n)
    (γ : (CoalgebraArrow.doubleCategory A).Cell r x l' m')
    (δ : (CoalgebraArrow.doubleCategory A).Cell t y m' n') :
    (CoalgebraArrow.doubleCategory A).vComp
      ((CoalgebraArrow.doubleCategory A).hComp α β)
      ((CoalgebraArrow.doubleCategory A).hComp γ δ) =
    (CoalgebraArrow.doubleCategory A).hComp
      ((CoalgebraArrow.doubleCategory A).vComp α γ)
      ((CoalgebraArrow.doubleCategory A).vComp β δ) :=
  (CoalgebraArrow.doubleCategory A).interchange α β γ δ

example {a b c : C} (f : CoalgebraArrow A a b) (g : CoalgebraArrow A b c) :
    (CoalgebraArrow.doubleCategory A).hId ((CoalgebraArrow.verticalCategory A).comp f g) =
      (CoalgebraArrow.doubleCategory A).vComp
        ((CoalgebraArrow.doubleCategory A).hId f)
        ((CoalgebraArrow.doubleCategory A).hId g) :=
  (CoalgebraArrow.doubleCategory A).hId_comp f g

end Coalgebra

section CoalgebraForgetful

local notation "F" => CoalgebraArrow.forgetful A
local notation "D" => CoalgebraArrow.doubleCategory A
local notation "V" => CoalgebraArrow.verticalCategory A

example (X : C) : (F).obj X = X := rfl

example {X Y : C} (p : X ⟶ Y) : (F).hMap p = p := rfl

example {X Y : C} (f : CoalgebraArrow A X Y) : (F).vMap f = f.hom := rfl

example (X : C) : (F).vMap (edgeId V X) = 𝟙 X := (F).vMap_id X

example {X Y Z : C} (f : CoalgebraArrow A X Y) (g : CoalgebraArrow A Y Z) :
    (F).vMap (edgeComp V f g) = f.hom ≫ g.hom := (F).vMap_comp f g

example {X : C} : (F).hMap (𝟙 X) = 𝟙 X := (F).hMap_id X

example {X Y Z : C} (p : X ⟶ Y) (q : Y ⟶ Z) : (F).hMap (p ≫ q) = p ≫ q :=
  (F).hMap_comp p q

/-- Forgetting uses the opposite orientation of the stored coalgebra-cell equation. -/
example {a b c d : C} {p : a ⟶ b} {q : c ⟶ d}
    {l : CoalgebraArrow A a c} {r : CoalgebraArrow A b d} (α : CoalgebraArrow.Cell A p q l r) :
    commutativeSquares.cellEquiv p q l.hom r.hom
      ((F).map (show (D).Cell p q l r from ⟨α⟩)) = ⟨α.w.symm⟩ :=
  CoalgebraArrow.forgetful_cellEquiv A α

example {a b : C} (l : CoalgebraArrow A a b) :
    (F).map ((D).hId l) = ((commutativeSquares C).hId l.hom).cast rfl rfl rfl rfl :=
  (F).map_hId l

example {a b : C} (p : a ⟶ b) :
    (F).map ((D).vId p) = ((commutativeSquares C).vId p).cast rfl rfl rfl rfl :=
  (F).map_vId p

example {a b c d e f : C} {p : a ⟶ b} {q : b ⟶ c} {r : d ⟶ e} {t : e ⟶ f}
    {l : CoalgebraArrow A a d} {m : CoalgebraArrow A b e} {n : CoalgebraArrow A c f}
    (α : (D).Cell p r l m) (β : (D).Cell q t m n) :
    (F).map ((D).hComp α β) =
      ((commutativeSquares C).hComp ((F).map α) ((F).map β)).cast
        ((F).hMap_comp p q).symm ((F).hMap_comp r t).symm rfl rfl :=
  (F).map_hComp α β

example {a b c d e f : C} {p : a ⟶ b} {q : c ⟶ d} {r : e ⟶ f}
    {l : CoalgebraArrow A a c} {m : CoalgebraArrow A b d}
    {n : CoalgebraArrow A c e} {t : CoalgebraArrow A d f}
    (α : (D).Cell p q l m) (β : (D).Cell q r n t) :
    (F).map ((D).vComp α β) =
      ((commutativeSquares C).vComp ((F).map α) ((F).map β)).cast rfl rfl
        ((F).vMap_comp l n).symm ((F).vMap_comp m t).symm :=
  (F).map_vComp α β

example {a b c d : C} {p p' : a ⟶ b} {q q' : c ⟶ d}
    {l l' : CoalgebraArrow A a c} {r r' : CoalgebraArrow A b d}
    (hp : p = p') (hq : q = q') (hl : l = l') (hr : r = r') (α : (D).Cell p q l r) :
    (F).map (α.cast hp hq hl hr) =
      ((F).map α).cast (congrArg (F).hMap hp) (congrArg (F).hMap hq)
        (congrArg (F).vMap hl) (congrArg (F).vMap hr) :=
  (F).map_cast hp hq hl hr α

end CoalgebraForgetful

section Algebra

example (X : C) : ((verticalCategory A).id X).hom = 𝟙 X := rfl

example {X Y Z : C} (f : VerticalAlgebra A X Y) (g : VerticalAlgebra A Y Z) :
    ((verticalCategory A).comp f g).hom = f.hom ≫ g.hom := rfl

/-- An arbitrary free algebra supplies the full monad-unit and associativity structure. -/
example (f : Arrow C) : A.toMonad.Algebra := (freeVerticalAlgebra A f).algebra.toMonadAlgebra

example {a b : C} (l : VerticalAlgebra A a b) :
    (doubleCategory A).hId l = AlgebraCell.hId A l := rfl

example {a b : C} (p : a ⟶ b) :
    (doubleCategory A).vId p = AlgebraCell.vId A p := rfl

example {a b c d e f : C} {p : a ⟶ b} {q : b ⟶ c} {r : d ⟶ e} {t : e ⟶ f}
    {l : VerticalAlgebra A a d} {m : VerticalAlgebra A b e} {n : VerticalAlgebra A c f}
    (α : AlgebraCell A p r l m) (β : AlgebraCell A q t m n) :
    (doubleCategory A).hComp α β = AlgebraCell.hComp A α β := rfl

example {a b c d e f : C} {p : a ⟶ b} {q : c ⟶ d} {r : e ⟶ f}
    {l : VerticalAlgebra A a c} {m : VerticalAlgebra A b d}
    {n : VerticalAlgebra A c e} {t : VerticalAlgebra A d f}
    (α : AlgebraCell A p q l m) (β : AlgebraCell A q r n t) :
    (doubleCategory A).vComp α β = AlgebraCell.vComp A α β := rfl

example {a b c d : C} {p : a ⟶ b} {q : c ⟶ d}
    {l : VerticalAlgebra A a c} {r : VerticalAlgebra A b d}
    (α : (doubleCategory A).Cell p q l r) :
    (doubleCategory A).hComp α ((doubleCategory A).hId r) =
      DoubleCategoryStruct.Cell.cast (D := (doubleCategory A).toDoubleCategoryStruct)
        (Category.comp_id p).symm (Category.comp_id q).symm rfl rfl α :=
  (doubleCategory A).hComp_hId α

example {a b c d : C} {p : a ⟶ b} {q : c ⟶ d}
    {l : VerticalAlgebra A a c} {r : VerticalAlgebra A b d}
    (α : (doubleCategory A).Cell p q l r) :
    (doubleCategory A).vComp ((doubleCategory A).vId p) α =
      DoubleCategoryStruct.Cell.cast (D := (doubleCategory A).toDoubleCategoryStruct) rfl rfl
        (Category.id_comp (self := verticalCategory A) l).symm
        (Category.id_comp (self := verticalCategory A) r).symm α :=
  (doubleCategory A).vId_vComp α

example {a b c d e f g k i : C} {p : a ⟶ b} {q : b ⟶ c} {r : d ⟶ e}
    {t : e ⟶ f} {x : g ⟶ k} {y : k ⟶ i} {l : VerticalAlgebra A a d}
    {m : VerticalAlgebra A b e} {n : VerticalAlgebra A c f} {l' : VerticalAlgebra A d g}
    {m' : VerticalAlgebra A e k} {n' : VerticalAlgebra A f i}
    (α : (doubleCategory A).Cell p r l m) (β : (doubleCategory A).Cell q t m n)
    (γ : (doubleCategory A).Cell r x l' m') (δ : (doubleCategory A).Cell t y m' n') :
    (doubleCategory A).vComp ((doubleCategory A).hComp α β)
      ((doubleCategory A).hComp γ δ) =
    (doubleCategory A).hComp ((doubleCategory A).vComp α γ)
      ((doubleCategory A).vComp β δ) :=
  (doubleCategory A).interchange α β γ δ

example {a b c : C} (p : a ⟶ b) (q : b ⟶ c) :
    (doubleCategory A).vId (p ≫ q) =
      (doubleCategory A).hComp ((doubleCategory A).vId p) ((doubleCategory A).vId q) :=
  (doubleCategory A).vId_comp p q

end Algebra

section AlgebraForgetful

example (X : C) : (forgetful A).obj X = X := rfl

example {X Y : C} (p : X ⟶ Y) : (forgetful A).hMap p = p := rfl

example {X Y : C} (f : VerticalAlgebra A X Y) : (forgetful A).vMap f = f.hom := rfl

example (X : C) : (forgetful A).vMap ((verticalCategory A).id X) = 𝟙 X :=
  (forgetful A).vMap_id X

example {X Y Z : C} (f : VerticalAlgebra A X Y) (g : VerticalAlgebra A Y Z) :
    (forgetful A).vMap ((verticalCategory A).comp f g) = f.hom ≫ g.hom :=
  (forgetful A).vMap_comp f g

example {X : C} : (forgetful A).hMap (𝟙 X) = 𝟙 X := (forgetful A).hMap_id X

example {X Y Z : C} (p : X ⟶ Y) (q : Y ⟶ Z) :
    (forgetful A).hMap (p ≫ q) = p ≫ q := (forgetful A).hMap_comp p q

example {a b : C} (l : VerticalAlgebra A a b) :
    (forgetful A).map ((doubleCategory A).hId l) =
      ((commutativeSquares C).hId ((forgetful A).vMap l)).cast
        ((forgetful A).hMap_id a).symm ((forgetful A).hMap_id b).symm rfl rfl :=
  (forgetful A).map_hId l

example {a b : C} (p : a ⟶ b) :
    (forgetful A).map ((doubleCategory A).vId p) =
      ((commutativeSquares C).vId ((forgetful A).hMap p)).cast rfl rfl
        ((forgetful A).vMap_id a).symm ((forgetful A).vMap_id b).symm :=
  (forgetful A).map_vId p

example {a b c d e f : C} {p : a ⟶ b} {q : b ⟶ c} {r : d ⟶ e} {t : e ⟶ f}
    {l : VerticalAlgebra A a d} {m : VerticalAlgebra A b e} {n : VerticalAlgebra A c f}
    (α : (doubleCategory A).Cell p r l m) (β : (doubleCategory A).Cell q t m n) :
    (forgetful A).map ((doubleCategory A).hComp α β) =
      ((commutativeSquares C).hComp ((forgetful A).map α) ((forgetful A).map β)).cast
        ((forgetful A).hMap_comp p q).symm ((forgetful A).hMap_comp r t).symm rfl rfl :=
  (forgetful A).map_hComp α β

example {a b c d e f : C} {p : a ⟶ b} {q : c ⟶ d} {r : e ⟶ f}
    {l : VerticalAlgebra A a c} {m : VerticalAlgebra A b d}
    {n : VerticalAlgebra A c e} {t : VerticalAlgebra A d f}
    (α : (doubleCategory A).Cell p q l m) (β : (doubleCategory A).Cell q r n t) :
    (forgetful A).map ((doubleCategory A).vComp α β) =
      ((commutativeSquares C).vComp ((forgetful A).map α) ((forgetful A).map β)).cast rfl rfl
        ((forgetful A).vMap_comp l n).symm ((forgetful A).vMap_comp m t).symm :=
  (forgetful A).map_vComp α β

example {a b c d : C} {p : a ⟶ b} {q : c ⟶ d}
    {l : VerticalAlgebra A a c} {r : VerticalAlgebra A b d} (α : AlgebraCell A p q l r) :
    commutativeSquares.cellEquiv p q l.hom r.hom ((forgetful A).map α) = α.toCommSq :=
  forgetful_cellEquiv A α

example {a b c d : C} {p p' : a ⟶ b} {q q' : c ⟶ d}
    {l l' : VerticalAlgebra A a c} {r r' : VerticalAlgebra A b d}
    (hp : p = p') (hq : q = q') (hl : l = l') (hr : r = r')
    (α : (doubleCategory A).Cell p q l r) :
    (forgetful A).map (α.cast hp hq hl hr) =
      ((forgetful A).map α).cast (congrArg (forgetful A).hMap hp)
        (congrArg (forgetful A).hMap hq) (congrArg (forgetful A).vMap hl)
        (congrArg (forgetful A).vMap hr) :=
  (forgetful A).map_cast hp hq hl hr α

end AlgebraForgetful

section TypeZero

local notation "A₀" => isomorphismsTopAlgebraicWFS (C := Type 0)
local notation "f₀" => AccessibleWFSChecks.boolUnitArrow

/-- A concrete full coalgebra on the identity first factor of `f₀`. -/
@[expose] def boolCoalgebra : CoalgebraArrow A₀ Bool Bool :=
  CoalgebraArrow.firstFactorCoalgebra A₀ f₀

/-- The same concrete coalgebra after strict composition with the vertical identity. -/
@[expose] noncomputable def boolCoalgebraComposite : CoalgebraArrow A₀ Bool Bool :=
  CoalgebraArrow.comp A₀ boolCoalgebra (CoalgebraArrow.identityCoalgebra A₀ Bool)

/-- A concrete full free algebra on `f₀`. -/
@[expose] def boolAlgebra : VerticalAlgebra A₀ Bool PUnit := freeVerticalAlgebra A₀ f₀

/-- The same concrete algebra after strict composition with the vertical identity. -/
@[expose] noncomputable def boolAlgebraComposite : VerticalAlgebra A₀ Bool PUnit :=
  boolAlgebra.comp (CoalgebraLiftOperation.identityVerticalAlgebra PUnit)

/-- A genuine coalgebra cell in the assembled strict double category. -/
@[expose] noncomputable def boolCoalgebraCell :=
  (CoalgebraArrow.doubleCategory A₀).hId boolCoalgebra

/-- Horizontal pasting of two concrete coalgebra cells. -/
@[expose] noncomputable def boolCoalgebraHorizontalPasting :=
  (CoalgebraArrow.doubleCategory A₀).hComp boolCoalgebraCell boolCoalgebraCell

/-- A horizontal identity cell on the strict vertical identity coalgebra. -/
@[expose] noncomputable def boolIdentityCoalgebraCell :=
  (CoalgebraArrow.doubleCategory A₀).hId (CoalgebraArrow.identityCoalgebra A₀ Bool)

/-- Vertical pasting of two concrete coalgebra cells. -/
@[expose] noncomputable def boolCoalgebraVerticalPasting :=
  (CoalgebraArrow.doubleCategory A₀).vComp
    ((CoalgebraArrow.doubleCategory A₀).vId (𝟙 Bool)) boolIdentityCoalgebraCell

/-- A genuine algebra cell in the assembled strict double category. -/
@[expose] noncomputable def boolAlgebraCell := (doubleCategory A₀).hId boolAlgebra

/-- Horizontal pasting of two concrete algebra cells. -/
@[expose] noncomputable def boolAlgebraHorizontalPasting :=
  (doubleCategory A₀).hComp boolAlgebraCell boolAlgebraCell

/-- A horizontal identity cell on the strict vertical identity algebra. -/
@[expose] noncomputable def boolIdentityAlgebraCell :=
  (doubleCategory A₀).hId (CoalgebraLiftOperation.identityVerticalAlgebra (A := A₀) Bool)

/-- Vertical pasting of two concrete algebra cells. -/
@[expose] noncomputable def boolAlgebraVerticalPasting :=
  (doubleCategory A₀).vComp ((doubleCategory A₀).vId (𝟙 Bool)) boolIdentityAlgebraCell

@[simp] theorem boolCoalgebraComposite_hom : boolCoalgebraComposite.hom = 𝟙 Bool := by
  -- Unfold only the concrete composite and its two computable identity-arrow bounds.
  change (𝟙 Bool ≫ 𝟙 Bool) = 𝟙 Bool
  exact Category.comp_id _

@[simp] theorem boolAlgebra_hom : boolAlgebra.hom = (f₀).hom :=
  isomorphismsTopAlgebraicWFS_p_app f₀

@[simp] theorem boolAlgebraComposite_hom : boolAlgebraComposite.hom = (f₀).hom := by
  -- Unfold only the concrete composite and its indexed identity edge.
  change boolAlgebra.hom ≫ 𝟙 PUnit = (f₀).hom
  rw [Category.comp_id, boolAlgebra_hom]

@[simp] theorem boolAlgebraComposite_hom_false : boolAlgebraComposite.hom false = PUnit.unit := by
  rw [boolAlgebraComposite_hom]

@[simp] theorem boolAlgebraComposite_hom_true : boolAlgebraComposite.hom true = PUnit.unit := by
  rw [boolAlgebraComposite_hom]

/-- The concrete nonidentity map remains outside the underlying left class. -/
example : ¬ (A₀).leftClass (f₀).hom :=
  CategoryTheory.MorphismProperty.AlgebraicWFSChecks.boolUnit_not_leftClass

/-- Forgetting a concrete coalgebra cell returns its original commutative square. -/
example : commutativeSquares.cellEquiv (𝟙 Bool) (𝟙 Bool) boolCoalgebra.hom boolCoalgebra.hom
    ((CoalgebraArrow.forgetful A₀).map boolCoalgebraCell) =
      ⟨(CoalgebraArrow.Cell.hId A₀ boolCoalgebra).w.symm⟩ :=
  CoalgebraArrow.forgetful_cellEquiv A₀ (CoalgebraArrow.Cell.hId A₀ boolCoalgebra)

/-- Forgetting a concrete algebra cell returns its original commutative square. -/
example : commutativeSquares.cellEquiv (𝟙 Bool) (𝟙 PUnit) boolAlgebra.hom boolAlgebra.hom
    ((forgetful A₀).map boolAlgebraCell) = boolAlgebraCell.toCommSq :=
  forgetful_cellEquiv A₀ boolAlgebraCell

end TypeZero

end CategoryTheory.MorphismProperty.AlgebraicWFS.GlobalConsumer
