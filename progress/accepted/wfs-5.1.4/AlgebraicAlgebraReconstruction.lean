/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicAlgebraLaws
public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicAlgebraDoubleCells

/-!
# The canonical algebra square on the composite of free algebras

This module supplies the right-hand square in Bourke--Garner (2.11) for an arbitrary algebraic
weak factorization system. The proof uses the actual coherent lifting operation of vertical
composition: free-algebra coherence turns multiplication followed by comultiplication into a
lift, and cofree naturality identifies that lift with the two-stage composite operation.
-/

public section

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.Reconstruction
open CategoryTheory.MorphismProperty.AlgebraicWFS

open CategoryTheory FunctorialFactorizationData

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  (A : AlgebraicWFS L R)

/-- The second free algebra with its domain displayed as `(L f).right`, so it is directly
composable after `freeVerticalAlgebra A (L f)`. -/
@[expose] def secondFreeVerticalAlgebra (f : Arrow C) :
    VerticalAlgebra A (A.fact.lFun.obj f).right f.right where
  hom := A.fact.p.app f
  algebra := freeAlgebraOn A f

/-- This displayed presentation is definitionally the standard indexed free algebra. -/
lemma secondFreeVerticalAlgebra_eq (f : Arrow C) :
    secondFreeVerticalAlgebra A f = freeVerticalAlgebra A f := rfl

/-- Vertical composition of the free algebras on `L f` and `f`. -/
abbrev freeCompositeVerticalAlgebra (f : Arrow C) :=
  (freeVerticalAlgebra A (A.fact.lFun.obj f)).comp (secondFreeVerticalAlgebra A f)

/-- The square whose free extension gives comultiplication. -/
@[expose] def freeCompositeExtensionSquare (f : Arrow C) :
    f ⟶ Arrow.mk (A.fact.p.app (Arrow.mk (A.fact.i.app f)) ≫ A.fact.p.app f) :=
  Arrow.homMk (A.fact.i.app (A.fact.lFun.obj f)) (𝟙 f.right) (by
    change A.fact.i.app (Arrow.mk (A.fact.i.app f)) ≫
      (A.fact.p.app (Arrow.mk (A.fact.i.app f)) ≫ A.fact.p.app f) = f.hom ≫ 𝟙 f.right
    rw [Category.comp_id]
    have hfac : (A.fact.lFun.obj f).hom ≫ A.fact.p.app f = f.hom := A.fact.fac_app
    rw [← Category.assoc]
    change (A.fact.i.app (Arrow.mk (A.fact.i.app f)) ≫
      A.fact.p.app (Arrow.mk (A.fact.i.app f))) ≫ A.fact.p.app f = f.hom
    rw [A.fact.fac_app (f := Arrow.mk (A.fact.i.app f))]
    exact hfac)

/-- The canonical square out of the second factor, with left component `δ_f.right`. -/
@[expose] def freeCompositeDeltaSquare (f : Arrow C) :
    A.fact.rFun.obj f ⟶ Arrow.mk (A.fact.p.app (Arrow.mk (A.fact.i.app f)) ≫ A.fact.p.app f) :=
  Arrow.homMk (A.δ.app f).right (𝟙 f.right) (by
    have hδ := congrArg Arrow.Hom.right (A.right_counit f)
    change (A.δ.app f).right ≫ A.fact.Z.map (A.fact.copoint.app f) = 𝟙 _ at hδ
    have hp := A.fact.p.naturality (A.fact.copoint.app f)
    change A.fact.Z.map (A.fact.copoint.app f) ≫ A.fact.p.app f =
      A.fact.p.app (A.fact.lFun.obj f) ≫ A.fact.p.app f at hp
    change (A.δ.app f).right ≫
      (A.fact.p.app (A.fact.lFun.obj f) ≫ A.fact.p.app f) = A.fact.p.app f ≫ 𝟙 f.right
    have h' := congrArg (fun t ↦ (A.δ.app f).right ≫ t) hp.symm
    have h'' : (A.δ.app f).right ≫ (A.fact.Z.map (A.fact.copoint.app f) ≫ A.fact.p.app f) =
        ((A.δ.app f).right ≫ A.fact.Z.map (A.fact.copoint.app f)) ≫ A.fact.p.app f :=
      (Category.assoc _ _ _).symm
    have h''' : ((A.δ.app f).right ≫ A.fact.Z.map (A.fact.copoint.app f)) ≫ A.fact.p.app f =
        𝟙 _ ≫ A.fact.p.app f := congrArg (fun t ↦ t ≫ A.fact.p.app f) hδ
    exact h'.trans (h''.trans (h'''.trans ((Category.id_comp _).trans (Category.comp_id _).symm))))

/-- Precomposing the canonical free-composite square with the point gives the square whose
free extension reconstructs comultiplication. -/
lemma point_comp_freeCompositeDeltaSquare (f : Arrow C) :
    A.fact.point.app f ≫ freeCompositeDeltaSquare A f = freeCompositeExtensionSquare A f := by
  apply Arrow.hom_ext
  · have h := congrArg Arrow.Hom.left (A.Δ_point f)
    simp only [Arrow.comp_left, lFun_map_left, A.Δ_left, point_app_left] at h
    exact h
  · exact Category.id_comp _

/-- Bourke--Garner (2.11), on the right: comultiplication gives an algebra map from the free
algebra on `f` to the composite of the two free algebras. -/
@[expose] def freeCompositeDeltaHomOn (f : Arrow C) :
    AlgebraHomOn A (freeAlgebraOn A f) (freeCompositeVerticalAlgebra A f).algebra := by
  refine AlgebraHomOn.ofLift A _ _ (freeCompositeDeltaSquare A f) ?_
  intro x k square
  let s : (A.fact.rFun.obj f).left ⟶
      (Arrow.mk (A.fact.p.app (Arrow.mk (A.fact.i.app f)) ≫ A.fact.p.app f)).left :=
    (A.δ.app f).right
  change (CoalgebraLiftOperation.ofAlgebra (freeAlgebraOn A f)).lift k square ≫ s =
      (CoalgebraLiftOperation.ofAlgebra
        (CoalgebraLiftOperation.compAlgebra (freeVerticalAlgebra A (A.fact.lFun.obj f))
          (secondFreeVerticalAlgebra A f))).lift k (square ≫ freeCompositeDeltaSquare A f)
  rw [CoalgebraLiftOperation.ofAlgebra_compAlgebra,
    CoalgebraLiftOperation.compOperation_lift]
  let θ := k.cofreeHom square
  let op := CoalgebraLiftOperation.ofAlgebra (freeAlgebraOn A (A.fact.lFun.obj f))
  have hcoh := CoalgebraLiftOperation.freeOn_isCoherent_point (A := A) f
  rw [CoalgebraLiftOperation.freeOn_point_lift,
    CoalgebraLiftOperation.freeOn_multiplicationSquare_point] at hcoh
  have hn := op.naturality θ (A.Δ.app f)
  have hs : θ.square ≫ A.Δ.app f =
      CoalgebraLiftOperation.compFirstSquare (freeVerticalAlgebra A (A.fact.lFun.obj f))
        (secondFreeVerticalAlgebra A f) k (square ≫ freeCompositeDeltaSquare A f) := by
    dsimp only [θ]
    apply Arrow.hom_ext
    · simp only [Arrow.comp_left, A.Δ_left,
        CoalgebraLiftOperation.compFirstSquare_left]
      rw [show (k.cofreeHom square).square.left = k.str.left ≫ square.left from rfl]
      have hk : k.str.left = 𝟙 x.left := by
        have h := congrArg Arrow.Hom.left k.counit
        change k.str.left ≫ 𝟙 x.left = 𝟙 x.left at h
        exact (Category.comp_id _).symm.trans h
      have h1 : (k.str.left ≫ square.left) ≫ (A.δ.app f).right =
          (𝟙 x.left ≫ square.left) ≫ (A.δ.app f).right :=
        congrArg (fun t ↦ (t ≫ square.left) ≫ (A.δ.app f).right) hk
      have h2 : (𝟙 x.left ≫ square.left) ≫ (A.δ.app f).right =
          square.left ≫ (A.δ.app f).right :=
        congrArg (fun t ↦ t ≫ (A.δ.app f).right) (Category.id_comp square.left)
      have h3 : square.left ≫ (A.δ.app f).right = (square ≫ freeCompositeDeltaSquare A f).left := by
        rw [Arrow.comp_left]
        rfl
      exact h1.trans (h2.trans h3)
    · have ht : CoalgebraLiftOperation.compSecondSquare
          (freeVerticalAlgebra A (A.fact.lFun.obj f)) (secondFreeVerticalAlgebra A f)
            (square ≫ freeCompositeDeltaSquare A f) = square := by
        apply Arrow.hom_ext
        · simp only [CoalgebraLiftOperation.compSecondSquare_left]
          have hδ := congrArg Arrow.Hom.right (A.left_counit f)
          change (A.δ.app f).right ≫ A.fact.p.app (A.fact.lFun.obj f) = 𝟙 _ at hδ
          exact (Category.assoc _ _ _).trans
            ((congrArg (fun t ↦ square.left ≫ t) hδ).trans (Category.comp_id _))
        · have hr : (square ≫ freeCompositeDeltaSquare A f).right = square.right := by
            change square.right ≫ 𝟙 f.right = square.right
            exact Category.comp_id _
          exact (CoalgebraLiftOperation.compSecondSquare_right
            (freeVerticalAlgebra A (A.fact.lFun.obj f)) (secondFreeVerticalAlgebra A f)
              (square ≫ freeCompositeDeltaSquare A f)).trans hr
      simp only [Arrow.comp_right, A.Δ_right,
        CoalgebraLiftOperation.compFirstSquare_right,
        CoalgebraLiftOperation.ofAlgebra_lift]
      rw [show (k.cofreeHom square).square.right =
        k.sectionMap ≫ A.fact.Z.map square from rfl, ht]
      simp only [secondFreeVerticalAlgebra, freeAlgebraOn_retractionMap]
      exact Category.assoc _ _ _
  have hcoh' : (A.μ.app f).left ≫ s =
      op.lift (cofreeCoalgebraOn A (A.fact.rFun.obj f)) (A.Δ.app f) := hcoh
  change (CoalgebraLiftOperation.ofAlgebra (freeAlgebraOn A f)).lift k square ≫ s =
    op.lift k (CoalgebraLiftOperation.compFirstSquare
      (freeVerticalAlgebra A (A.fact.lFun.obj f)) (secondFreeVerticalAlgebra A f) k
        (square ≫ freeCompositeDeltaSquare A f))
  have e1 : (CoalgebraLiftOperation.ofAlgebra (freeAlgebraOn A f)).lift k square ≫ s =
      θ.square.right ≫ ((A.μ.app f).left ≫ s) := by
    rw [CoalgebraLiftOperation.ofAlgebra_lift, freeAlgebraOn_retractionMap]
    dsimp only [θ]
    change (k.sectionMap ≫ A.fact.Z.map square ≫ (A.μ.app f).left) ≫ s =
      (k.sectionMap ≫ A.fact.Z.map square) ≫ ((A.μ.app f).left ≫ s)
    exact (congrArg (fun t ↦ t ≫ s)
      (Category.assoc k.sectionMap (A.fact.Z.map square) (A.μ.app f).left).symm).trans
      (Category.assoc (k.sectionMap ≫ A.fact.Z.map square) (A.μ.app f).left s)
  have e2 : θ.square.right ≫ ((A.μ.app f).left ≫ s) =
      θ.square.right ≫ op.lift (cofreeCoalgebraOn A (A.fact.rFun.obj f)) (A.Δ.app f) :=
    congrArg (fun t ↦ θ.square.right ≫ t) hcoh'
  have e3 : θ.square.right ≫ op.lift (cofreeCoalgebraOn A (A.fact.rFun.obj f)) (A.Δ.app f) =
      op.lift k (θ.square ≫ A.Δ.app f) := hn.symm
  have e4 : op.lift k (θ.square ≫ A.Δ.app f) =
      op.lift k (CoalgebraLiftOperation.compFirstSquare
        (freeVerticalAlgebra A (A.fact.lFun.obj f)) (secondFreeVerticalAlgebra A f) k
          (square ≫ freeCompositeDeltaSquare A f)) := congrArg (fun t ↦ op.lift k t) hs
  exact e1.trans (e2.trans (e3.trans e4))

/-- Regard an exact-arrow algebra morphism as an ordinary Eilenberg--Moore algebra morphism. -/
@[expose] def toMonadHom {f g : Arrow C} {a : AlgebraOn A f} {b : AlgebraOn A g}
    (α : AlgebraHomOn A a b) : a.toMonadAlgebra ⟶ b.toMonadAlgebra where
  f := α.square
  h := α.comm

/-- The free extension of the canonical extension square is precisely the constructed
comultiplication square. Both algebra morphisms have the same unit adjunct into the same target. -/
theorem freeAlgebraHom_freeComposite_square (f : Arrow C) :
    (freeAlgebraHom A (freeCompositeVerticalAlgebra A f).algebra
      (freeCompositeExtensionSquare A f)).square = freeCompositeDeltaSquare A f := by
  let θ := freeAlgebraHom A (freeCompositeVerticalAlgebra A f).algebra
    (freeCompositeExtensionSquare A f)
  let θ₀ : A.toMonad.free.obj f ⟶ (freeCompositeVerticalAlgebra A f).algebra.toMonadAlgebra :=
    toMonadHom A θ
  let δ₀ : A.toMonad.free.obj f ⟶ (freeCompositeVerticalAlgebra A f).algebra.toMonadAlgebra :=
    toMonadHom A (freeCompositeDeltaHomOn A f)
  have hθ : A.fact.point.app f ≫ θ₀.f = freeCompositeExtensionSquare A f := by
    exact freeAlgebraHom_point A (freeCompositeVerticalAlgebra A f).algebra
      (freeCompositeExtensionSquare A f)
  have hδ : A.fact.point.app f ≫ δ₀.f = freeCompositeExtensionSquare A f := by
    exact point_comp_freeCompositeDeltaSquare A f
  have heq : θ₀ = δ₀ := by
    apply (A.toMonad.adj.homEquiv f
      (freeCompositeVerticalAlgebra A f).algebra.toMonadAlgebra).injective
    simp only [Adjunction.homEquiv_unit, Monad.adj_unit, Monad.forget_map]
    exact hθ.trans hδ.symm
  exact congrArg (fun k => k.f) heq

end CategoryTheory.MorphismProperty.AlgebraicWFS.Reconstruction
