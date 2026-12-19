/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicCoalgebraDouble
public import TauCeti.CategoryTheory.DoubleCategory.Basic

/-!
# Compatible cells between coalgebra arrows

A cell has explicit horizontal top and bottom boundaries and vertical coalgebra boundaries. Its
fields are the ordinary square equation and compatibility with the two coalgebra structures. We
construct horizontal pasting, identity cells on horizontal arrows, and a lifting-naturality
introduction rule. The lifting rule evaluates at the free second-factor algebra, so it needs no
expansion of a composite coalgebra's section map.
-/

public section

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraArrow

open CategoryTheory
open FunctorialFactorizationData

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  (A : AlgebraicWFS L R)

/-- A square whose left and right sides are full first-factor coalgebras. The horizontal
boundaries are fields of the type, rather than unused parameters of a bare `Hom`. -/
structure Cell {a b c d : C} (p : a ⟶ b) (q : c ⟶ d)
    (l : CoalgebraArrow A a c) (r : CoalgebraArrow A b d) where
  /-- The underlying square commutes. -/
  w : l.hom ≫ q = p ≫ r.hom
  /-- The square is a morphism of first-factor coalgebras. -/
  h : l.str ≫ A.fact.lFun.map
      (Arrow.homMk (f := l.arrow) (g := r.arrow) p q w.symm) =
    Arrow.homMk (f := l.arrow) (g := r.arrow) p q w.symm ≫ r.str

namespace Cell

variable {a b c d : C} {p : a ⟶ b} {q : c ⟶ d}
  {l : CoalgebraArrow A a c} {r : CoalgebraArrow A b d}

/-- The arrow-category morphism underlying a compatible cell. -/
abbrev arrowHom (α : Cell A p q l r) : l.arrow ⟶ r.arrow :=
  Arrow.homMk p q α.w.symm

@[simp] lemma arrowHom_left (α : Cell A p q l r) : α.arrowHom.left = p := rfl
@[simp] lemma arrowHom_right (α : Cell A p q l r) : α.arrowHom.right = q := rfl

/-- Forget the indexing of the horizontal boundaries, retaining the coalgebra morphism. -/
@[expose] def toHom (α : Cell A p q l r) : Hom A l r where
  left := p
  right := q
  w := α.w
  h := α.h

/-- A cell contains only propositions once its four boundaries are fixed. -/
instance : Subsingleton (Cell A p q l r) where
  allEq α β := by
    cases α
    cases β
    rfl

/-- Construct a cell from naturality of the two canonical lifting operations. -/
theorem ofLiftNaturality (w : l.hom ≫ q = p ≫ r.hom)
    (hlift : ∀ (b : A.toMonad.Algebra) (σ : r.arrow ⟶ b.A),
      (LiftOperation.ofCoalgebraArrow A l).lift b
          (Arrow.homMk (f := l.arrow) (g := r.arrow) p q w.symm ≫ σ) =
        q ≫ (LiftOperation.ofCoalgebraArrow A r).lift b σ) :
    Cell A p q l r where
  w := w
  h := by
    apply Arrow.hom_ext
    · simp only [Arrow.comp_left, lFun_map_left, CoalgebraArrow.str_left, Arrow.homMk_left]
      exact (Category.id_comp p).trans (Category.comp_id p).symm
    · have hnat := hlift (LiftOperation.freeAlgebra A r.arrow) (pointArrow A r.arrow)
      -- The right component of coalgebra compatibility is naturality of the two sections.
      change l.sectionMap ≫ A.fact.Z.map
        (Arrow.homMk (f := l.arrow) (g := r.arrow) p q w.symm) = q ≫ r.sectionMap
      have h₀ := congrArg (fun k ↦ A.fact.rFun.map
        (Arrow.homMk (f := l.arrow) (g := r.arrow) p q w.symm) ≫ k) (A.right_unit r.arrow)
      have h₁ := h₀.trans (Category.comp_id _)
      have hmap := congrArg Arrow.Hom.left h₁
      -- The left component of the whiskered monad unit is the needed middle-object equation.
      change A.fact.Z.map (Arrow.homMk (f := l.arrow) (g := r.arrow) p q w.symm) ≫
        (A.fact.Z.map (pointArrow A r.arrow) ≫ (A.μ.app r.arrow).left) =
        A.fact.Z.map (Arrow.homMk (f := l.arrow) (g := r.arrow) p q w.symm) at hmap
      have hunit : l.sectionMap ≫ A.fact.Z.map
            (Arrow.homMk (f := l.arrow) (g := r.arrow) p q w.symm) =
          l.sectionMap ≫ (A.fact.Z.map
            (Arrow.homMk (f := l.arrow) (g := r.arrow) p q w.symm) ≫
              (A.fact.Z.map (pointArrow A r.arrow) ≫ (A.μ.app r.arrow).left)) :=
        congrArg (fun k ↦ l.sectionMap ≫ k) hmap.symm
      have hexpand : l.sectionMap ≫ (A.fact.Z.map
            (Arrow.homMk (f := l.arrow) (g := r.arrow) p q w.symm) ≫
              (A.fact.Z.map (pointArrow A r.arrow) ≫ (A.μ.app r.arrow).left)) =
          (LiftOperation.ofCoalgebraArrow A l).lift (LiftOperation.freeAlgebra A r.arrow)
            (Arrow.homMk (f := l.arrow) (g := r.arrow) p q w.symm ≫ pointArrow A r.arrow) := by
        rw [LiftOperation.lift_eq_sectionMap, LiftOperation.ofCoalgebraArrow_sectionMap,
          A.fact.Z.map_comp]
        simp only [Category.assoc]
      have hsource := hunit.trans hexpand
      have htarget : q ≫ (LiftOperation.ofCoalgebraArrow A r).lift
            (LiftOperation.freeAlgebra A r.arrow) (pointArrow A r.arrow) = q ≫ r.sectionMap :=
        congrArg (fun k ↦ q ≫ k) (LiftOperation.ofCoalgebraArrow_sectionMap A r)
      exact hsource.trans (hnat.trans htarget)

/-- The horizontal identity cell on a full coalgebra arrow. -/
theorem hId {a b : C} (l : CoalgebraArrow A a b) : Cell A (𝟙 a) (𝟙 b) l l where
  w := by simp
  h := by
    -- The boundary square is the identity in the arrow category.
    change l.str ≫ A.fact.lFun.map (𝟙 l.arrow) = 𝟙 l.arrow ≫ l.str
    simp

/-- Horizontal pasting of compatible cells is composition of coalgebra morphisms. -/
theorem hComp {a b c d e f : C} {p : a ⟶ b} {v : b ⟶ c}
    {u : d ⟶ e} {t : e ⟶ f} {l : CoalgebraArrow A a d}
    {m : CoalgebraArrow A b e} {n : CoalgebraArrow A c f}
    (α : Cell A p u l m) (β : Cell A v t m n) : Cell A (p ≫ v) (u ≫ t) l n where
  w := by
    rw [← Category.assoc, α.w, Category.assoc, β.w, ← Category.assoc]
  h := by
    -- Both boundary-built arrow morphisms reduce definitionally to the composite square.
    change l.str ≫ A.fact.lFun.map (α.arrowHom ≫ β.arrowHom) =
      (α.arrowHom ≫ β.arrowHom) ≫ n.str
    rw [A.fact.lFun.map_comp, ← Category.assoc, α.h, Category.assoc, β.h, ← Category.assoc]

/-- The identity cell for vertical pasting on an ordinary horizontal arrow. -/
theorem vId {a b : C} (p : a ⟶ b) :
    Cell A p p (identityCoalgebra A a) (identityCoalgebra A b) where
  w := by simp
  h := by
    apply Arrow.hom_ext
    · simp only [Arrow.comp_left, lFun_map_left, CoalgebraArrow.str_left, Arrow.homMk_left]
      exact (Category.id_comp p).trans (Category.comp_id p).symm
    · change (identityCoalgebra A a).sectionMap ≫ A.fact.Z.map
          (Arrow.homMk (f := (identityCoalgebra A a).arrow)
            (g := (identityCoalgebra A b).arrow) p p _) =
        p ≫ (identityCoalgebra A b).sectionMap
      rw [identityCoalgebra_sectionMap, identityCoalgebra_sectionMap]
      exact (A.fact.i.naturality _).symm

end Cell

end CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraArrow
