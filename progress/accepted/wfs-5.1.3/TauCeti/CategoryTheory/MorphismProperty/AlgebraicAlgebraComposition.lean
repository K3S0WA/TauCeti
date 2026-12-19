/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicAlgebraDouble

/-!
# Composition of algebras of an algebraic weak factorization system

Two composable full algebras for the second-factor monad determine a coalgebra lifting operation
on their composite by first lifting against the second factor and then against the first. This
operation is natural and satisfies Bourke--Garner's condition (2.9), hence reconstructs a unique
full algebra on the composite. The reconstruction round trips are stated both for individual
lifts and for the lifting operations themselves.
-/

public section

namespace CategoryTheory.MorphismProperty.AlgebraicWFS

open CategoryTheory
open FunctorialFactorizationData

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  (A : AlgebraicWFS L R)

namespace CoalgebraLiftOperation

variable {A} {g : Arrow C}

/-- Two coalgebra lifting operations on the same arrow are equal when all their selected lifts
are equal. -/
@[ext] theorem ext {op op' : CoalgebraLiftOperation A g}
    (h : ∀ {f : Arrow C} (k : CoalgebraOn A f) (square : f ⟶ g),
      op.lift k square = op'.lift k square) : op = op' := by
  cases op
  cases op'
  simp only [CoalgebraLiftOperation.mk.injEq]
  funext f k square
  exact h k square

/-- Reconstructing the lifting operation of a full algebra recovers that algebra. -/
@[simp] theorem toAlgebra_ofAlgebra (a : AlgebraOn A g) :
    (ofAlgebra a).toAlgebra (isCoherent_ofAlgebra a) = a := by
  apply AlgebraOn.ext_of_lift_eq A
  intro f k square
  exact toAlgebra_lift (ofAlgebra a) (isCoherent_ofAlgebra a) k square

/-- The canonical operation of the reconstructed identity algebra is the original identity
operation; this is an operation equality, not merely a triangle for its retraction. -/
@[simp] theorem ofAlgebra_identityAlgebra (X : C) :
    ofAlgebra (identityAlgebra (A := A) X) = identityOperation (A := A) X := by
  apply ext
  intro q k square
  exact toAlgebra_lift (identityOperation (A := A) X) (isCoherent_identityOperation (A := A) X)
    k square

variable {X Y Z : C} (f : VerticalAlgebra A X Y) (g : VerticalAlgebra A Y Z)
  {q : Arrow C}

/-- The square against the second factor used by the composite lifting operation. -/
@[expose] def compSecondSquare (square : q ⟶ Arrow.mk (f.hom ≫ g.hom)) :
    q ⟶ Arrow.mk g.hom :=
  Arrow.homMk (square.left ≫ f.hom) square.right (by
    -- Expose the commutativity equation of the input square on the composite arrow.
    have h := square.w
    change square.left ≫ (f.hom ≫ g.hom) = q.hom ≫ square.right at h
    -- The constructor asks for the same equation after reassociation.
    change (square.left ≫ f.hom) ≫ g.hom = q.hom ≫ square.right
    rw [Category.assoc]
    exact h)

@[simp] lemma compSecondSquare_left (square : q ⟶ Arrow.mk (f.hom ≫ g.hom)) :
    (compSecondSquare f g square).left = square.left ≫ f.hom := rfl

@[simp] lemma compSecondSquare_right (square : q ⟶ Arrow.mk (f.hom ≫ g.hom)) :
    (compSecondSquare f g square).right = square.right := rfl

/-- The second-factor square is natural under precomposition of its input square. -/
@[simp] lemma compSecondSquare_comp {q' : Arrow C} (θ : q' ⟶ q)
    (square : q ⟶ Arrow.mk (f.hom ≫ g.hom)) :
    compSecondSquare f g (θ ≫ square) = θ ≫ compSecondSquare f g square := by
  apply Arrow.hom_ext
  · simp only [compSecondSquare_left, Arrow.comp_left, Category.assoc]
  · rfl

/-- The square against the first factor used by the composite lifting operation. Its bottom
component is the lift against the second factor. -/
@[expose] def compFirstSquare (k : CoalgebraOn A q)
    (square : q ⟶ Arrow.mk (f.hom ≫ g.hom)) : q ⟶ Arrow.mk f.hom :=
  Arrow.homMk square.left ((ofAlgebra g.algebra).lift k (compSecondSquare f g square)) (by
    exact ((ofAlgebra g.algebra).fac_left k (compSecondSquare f g square)).symm)

@[simp] lemma compFirstSquare_left (k : CoalgebraOn A q)
    (square : q ⟶ Arrow.mk (f.hom ≫ g.hom)) :
    (compFirstSquare f g k square).left = square.left := rfl

@[simp] lemma compFirstSquare_right (k : CoalgebraOn A q)
    (square : q ⟶ Arrow.mk (f.hom ≫ g.hom)) :
    (compFirstSquare f g k square).right =
      (ofAlgebra g.algebra).lift k (compSecondSquare f g square) := rfl

/-- The two stages of the composite construction commute with coalgebra naturality. -/
lemma compFirstSquare_comp {q' : Arrow C} {k : CoalgebraOn A q} {k' : CoalgebraOn A q'}
    (θ : CoalgebraHomOn A k' k) (square : q ⟶ Arrow.mk (f.hom ≫ g.hom)) :
    compFirstSquare f g k' (θ.square ≫ square) =
      θ.square ≫ compFirstSquare f g k square := by
  apply Arrow.hom_ext
  · rfl
  · -- Expose the right components of the two constructed first-factor squares.
    change (ofAlgebra g.algebra).lift k' (compSecondSquare f g (θ.square ≫ square)) =
      θ.square.right ≫ (ofAlgebra g.algebra).lift k (compSecondSquare f g square)
    rw [compSecondSquare_comp, (ofAlgebra g.algebra).naturality θ]

/-- The coalgebra lifting operation of the composite, first lifting against `g` and then against
`f`, as in Bourke--Garner (2.10). -/
@[expose] def compOperation (f : VerticalAlgebra A X Y) (g : VerticalAlgebra A Y Z) :
    CoalgebraLiftOperation A (Arrow.mk (f.hom ≫ g.hom)) where
  lift k square := (ofAlgebra f.algebra).lift k (compFirstSquare f g k square)
  fac_left k square := (ofAlgebra f.algebra).fac_left k (compFirstSquare f g k square)
  fac_right k square := by
    have hf := (ofAlgebra f.algebra).fac_right k (compFirstSquare f g k square)
    -- Normalize the first-factor triangle to the underlying morphism `f.hom`.
    change (ofAlgebra f.algebra).lift k (compFirstSquare f g k square) ≫ f.hom =
      (ofAlgebra g.algebra).lift k (compSecondSquare f g square) at hf
    -- Expose the two-stage lift and the underlying composite arrow in the lower triangle.
    change (ofAlgebra f.algebra).lift k (compFirstSquare f g k square) ≫
      (f.hom ≫ g.hom) = square.right
    calc
      _ = ((ofAlgebra f.algebra).lift k (compFirstSquare f g k square) ≫ f.hom) ≫
          g.hom := (Category.assoc _ _ _).symm
      _ = (ofAlgebra g.algebra).lift k (compSecondSquare f g square) ≫ g.hom :=
        congrArg (fun t ↦ t ≫ g.hom) hf
      _ = square.right := (ofAlgebra g.algebra).fac_right k (compSecondSquare f g square)
  naturality θ square := by
    -- Expose the two-stage lift on both sides before applying first-factor naturality.
    change (ofAlgebra f.algebra).lift _ (compFirstSquare f g _ (θ.square ≫ square)) =
      θ.square.right ≫ (ofAlgebra f.algebra).lift _ (compFirstSquare f g _ square)
    rw [compFirstSquare_comp, (ofAlgebra f.algebra).naturality θ]

@[simp] lemma compOperation_lift (k : CoalgebraOn A q)
    (square : q ⟶ Arrow.mk (f.hom ≫ g.hom)) :
    (compOperation f g).lift k square =
      (ofAlgebra f.algebra).lift k (compFirstSquare f g k square) := rfl

/-- The first-factor triangle for a composite lift produces precisely the intermediate lift. -/
lemma compOperation_lift_fac_right_first (k : CoalgebraOn A q)
    (square : q ⟶ Arrow.mk (f.hom ≫ g.hom)) :
    (compOperation f g).lift k square ≫ f.hom =
      (ofAlgebra g.algebra).lift k (compSecondSquare f g square) := by
  exact (ofAlgebra f.algebra).fac_right k (compFirstSquare f g k square)

/-- After applying the multiplication transformation for the composite, the induced square
against the second factor is the multiplication square for the original second-factor lift. -/
lemma compSecondSquare_multiplicationSquare
    (square : A.fact.lFun.obj q ⟶ Arrow.mk (f.hom ≫ g.hom)) :
    compSecondSquare f g ((compOperation f g).multiplicationSquare q square) =
      (ofAlgebra g.algebra).multiplicationSquare q (compSecondSquare f g square) := by
  apply Arrow.hom_ext
  · simp only [compSecondSquare_left, multiplicationSquare_left]
    exact compOperation_lift_fac_right_first f g (cofreeCoalgebraOn A q) square
  · simp only [compSecondSquare_right, multiplicationSquare_right]
    rfl

/-- After applying the multiplication transformation for the composite, the induced square
against the first factor is the multiplication square for the original first-factor lift. -/
lemma compFirstSquare_multiplicationSquare
    (square : A.fact.lFun.obj q ⟶ Arrow.mk (f.hom ≫ g.hom)) :
    compFirstSquare f g (cofreeCoalgebraOn A (A.fact.rFun.obj q))
        ((compOperation f g).multiplicationSquare q square) =
      (ofAlgebra f.algebra).multiplicationSquare q
        (compFirstSquare f g (cofreeCoalgebraOn A q) square) := by
  apply Arrow.hom_ext
  · simp only [compFirstSquare_left, multiplicationSquare_left]
    exact compOperation_lift f g (cofreeCoalgebraOn A q) square
  · simp only [compFirstSquare_right, multiplicationSquare_right]
    rw [compSecondSquare_multiplicationSquare]
    exact (isCoherent_ofAlgebra g.algebra q (compSecondSquare f g square)).symm

/-- The composite coalgebra lifting operation satisfies Bourke--Garner's coherence (2.9). -/
theorem isCoherent_compOperation (f : VerticalAlgebra A X Y) (g : VerticalAlgebra A Y Z) :
    (compOperation f g).IsCoherent := by
  intro q square
  simp only [compOperation_lift]
  rw [compFirstSquare_multiplicationSquare]
  exact isCoherent_ofAlgebra f.algebra q (compFirstSquare f g (cofreeCoalgebraOn A q) square)

/-- The full algebra on the composite reconstructed from the coherent composite operation. -/
@[expose] def compAlgebra (f : VerticalAlgebra A X Y) (g : VerticalAlgebra A Y Z) :
    AlgebraOn A (Arrow.mk (f.hom ≫ g.hom)) :=
  (compOperation f g).toAlgebra (isCoherent_compOperation f g)

/-- The canonical lifting operation of the reconstructed composite is the composite operation. -/
@[simp] theorem ofAlgebra_compAlgebra :
    ofAlgebra (compAlgebra f g) = compOperation f g := by
  apply ext
  intro q k square
  exact toAlgebra_lift (compOperation f g) (isCoherent_compOperation f g) k square

end CoalgebraLiftOperation

namespace VerticalAlgebra

variable {A} {X Y Z : C}

/-- Vertical composition of indexed full algebras. -/
@[expose] def comp (f : VerticalAlgebra A X Y) (g : VerticalAlgebra A Y Z) :
    VerticalAlgebra A X Z where
  hom := f.hom ≫ g.hom
  algebra := CoalgebraLiftOperation.compAlgebra f g

@[simp] lemma comp_hom (f : VerticalAlgebra A X Y) (g : VerticalAlgebra A Y Z) :
    (f.comp g).hom = f.hom ≫ g.hom := rfl

/-- The lifting operation of vertical composition computes by the two-step formula (2.10). -/
@[simp] lemma comp_algebra (f : VerticalAlgebra A X Y) (g : VerticalAlgebra A Y Z) :
    (f.comp g).algebra = CoalgebraLiftOperation.compAlgebra f g := rfl

/-- The canonical operation on an indexed composite computes by the two-step formula. -/
@[simp] lemma ofAlgebra_comp (f : VerticalAlgebra A X Y) (g : VerticalAlgebra A Y Z) :
    CoalgebraLiftOperation.ofAlgebra (f.comp g).algebra =
      CoalgebraLiftOperation.compOperation f g := by
  -- Expose the reconstructed algebra and the underlying composite arrow together.
  change CoalgebraLiftOperation.ofAlgebra (CoalgebraLiftOperation.compAlgebra f g) =
    CoalgebraLiftOperation.compOperation f g
  exact CoalgebraLiftOperation.ofAlgebra_compAlgebra f g

end VerticalAlgebra

end CategoryTheory.MorphismProperty.AlgebraicWFS
