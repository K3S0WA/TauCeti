/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.Factorization
public import Mathlib.CategoryTheory.Monad.Basic
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable

/-!
# Algebraic weak factorization systems

An algebraic weak factorization system is a functorial factorization together with a comonad on
its first-factor endofunctor, a monad on its second-factor endofunctor, and a distributive law
between them. The two components of the distributive law are the middle components of the
comultiplication and multiplication squares.

The structure below stores the comultiplication, multiplication, distributive law, and all their
defining equations. No weak-factorization-system instance is required to state this structure:
its left and right classes are those realized by the underlying functorial factorization.
Forgetting part of the structure gives ordinary comonad and monad values.
-/

public section

namespace CategoryTheory.MorphismProperty

open CategoryTheory
open FunctorialFactorizationData

universe w v u

variable {C : Type u} [Category.{v} C]

/-- A functorial factorization with a comonad on its first factor, a monad on its second factor,
and the canonical distributive law relating them. The components of `Δ` have the middle
components of `δ` and `μ` as their left and right maps, respectively. -/
structure AlgebraicWFS (L R : MorphismProperty C) where
  /-- The underlying functorial factorization. -/
  fact : FunctorialFactorizationData L R
  /-- The comultiplication of the first-factor comonad. -/
  δ : lFun fact ⟶ lFun fact ⋙ lFun fact
  /-- The multiplication of the second-factor monad. -/
  μ : rFun fact ⋙ rFun fact ⟶ rFun fact
  left_counit (f : Arrow C) : δ.app f ≫ (copoint fact).app ((lFun fact).obj f) = 𝟙 _
  right_counit (f : Arrow C) : δ.app f ≫ (lFun fact).map ((copoint fact).app f) = 𝟙 _
  coassoc (f : Arrow C) :
    δ.app f ≫ (lFun fact).map (δ.app f) = δ.app f ≫ δ.app ((lFun fact).obj f)
  left_unit (f : Arrow C) : (point fact).app ((rFun fact).obj f) ≫ μ.app f = 𝟙 _
  right_unit (f : Arrow C) : (rFun fact).map ((point fact).app f) ≫ μ.app f = 𝟙 _
  assoc (f : Arrow C) :
    (rFun fact).map (μ.app f) ≫ μ.app f = μ.app ((rFun fact).obj f) ≫ μ.app f
  /-- The canonical transformation, determined componentwise by `Δ_left` and `Δ_right`. -/
  Δ : rFun fact ⋙ lFun fact ⟶ lFun fact ⋙ rFun fact
  Δ_left (f : Arrow C) : (Δ.app f).left = (δ.app f).right
  Δ_right (f : Arrow C) : (Δ.app f).right = (μ.app f).left
  Δ_point (f : Arrow C) :
    (lFun fact).map ((point fact).app f) ≫ Δ.app f = (point fact).app ((lFun fact).obj f)
  Δ_copoint (f : Arrow C) :
    Δ.app f ≫ (rFun fact).map ((copoint fact).app f) = (copoint fact).app ((rFun fact).obj f)
  Δ_μ (f : Arrow C) :
    (lFun fact).map (μ.app f) ≫ Δ.app f =
      Δ.app ((rFun fact).obj f) ≫ (rFun fact).map (Δ.app f) ≫ μ.app ((lFun fact).obj f)
  Δ_δ (f : Arrow C) :
    Δ.app f ≫ (rFun fact).map (δ.app f) =
      δ.app ((rFun fact).obj f) ≫ (lFun fact).map (Δ.app f) ≫ Δ.app ((lFun fact).obj f)

namespace AlgebraicWFS

variable {L R : MorphismProperty C}

/-- The first-factor endofunctor of the underlying functorial factorization. -/
@[expose]
def lFun (A : AlgebraicWFS L R) := FunctorialFactorizationData.lFun A.fact

/-- The second-factor endofunctor of the underlying functorial factorization. -/
@[expose]
def rFun (A : AlgebraicWFS L R) := FunctorialFactorizationData.rFun A.fact

/-- The middle-object functor of the underlying functorial factorization. -/
@[expose]
def Z (A : AlgebraicWFS L R) := A.fact.Z

/-- The natural transformation giving the first factors of the underlying factorization. -/
@[expose]
def i (A : AlgebraicWFS L R) := A.fact.i

/-- The natural transformation giving the second factors of the underlying factorization. -/
@[expose]
def p (A : AlgebraicWFS L R) := A.fact.p

/-- The counit of the first-factor copointed endofunctor. -/
@[expose]
def copoint (A : AlgebraicWFS L R) := FunctorialFactorizationData.copoint A.fact

/-- The unit of the second-factor pointed endofunctor. -/
@[expose]
def point (A : AlgebraicWFS L R) := FunctorialFactorizationData.point A.fact

/-- The first-factor comonad, with exactly the raw copoint, comultiplication, and laws. -/
@[expose]
def toComonad (A : AlgebraicWFS L R) : Comonad (Arrow C) where
  toFunctor := A.lFun
  ε := A.copoint
  δ := A.δ
  coassoc := A.coassoc
  left_counit := A.left_counit
  right_counit := A.right_counit

/-- The second-factor monad, with exactly the raw point, multiplication, and laws. -/
@[expose]
def toMonad (A : AlgebraicWFS L R) : Monad (Arrow C) where
  toFunctor := A.rFun
  η := A.point
  μ := A.μ
  assoc := A.assoc
  left_unit := A.left_unit
  right_unit := A.right_unit

/-- The first-factor projection is definitionally the factorization's `lFun`. -/
@[simp]
lemma lFun_eq (A : AlgebraicWFS L R) : A.lFun = A.fact.lFun := rfl

/-- The second-factor projection is definitionally the factorization's `rFun`. -/
@[simp]
lemma rFun_eq (A : AlgebraicWFS L R) : A.rFun = A.fact.rFun := rfl

/-- The middle-object projection is definitionally the factorization's `Z`. -/
@[simp]
lemma Z_eq (A : AlgebraicWFS L R) : A.Z = A.fact.Z := rfl

/-- The first-factor transformation projection is definitionally the factorization's `i`. -/
@[simp]
lemma i_eq (A : AlgebraicWFS L R) : A.i = A.fact.i := rfl

/-- The second-factor transformation projection is definitionally the factorization's `p`. -/
@[simp]
lemma p_eq (A : AlgebraicWFS L R) : A.p = A.fact.p := rfl

/-- The copoint projection is definitionally the factorization's `copoint`. -/
@[simp]
lemma copoint_eq (A : AlgebraicWFS L R) : A.copoint = A.fact.copoint := rfl

/-- The point projection is definitionally the factorization's `point`. -/
@[simp]
lemma point_eq (A : AlgebraicWFS L R) : A.point = A.fact.point := rfl

/-- Forgetting the distributive law leaves the original first-factor endofunctor. -/
@[simp]
lemma toComonad_toFunctor (A : AlgebraicWFS L R) : A.toComonad.toFunctor = A.fact.lFun := rfl

/-- Forgetting the distributive law leaves the original first-factor copoint. -/
@[simp]
lemma toComonad_ε (A : AlgebraicWFS L R) : A.toComonad.ε = A.fact.copoint := rfl

/-- Forgetting the distributive law leaves the original comultiplication. -/
@[simp]
lemma toComonad_δ (A : AlgebraicWFS L R) : A.toComonad.δ = A.δ := rfl

/-- Forgetting the distributive law leaves the original second-factor endofunctor. -/
@[simp]
lemma toMonad_toFunctor (A : AlgebraicWFS L R) : A.toMonad.toFunctor = A.fact.rFun := rfl

/-- Forgetting the distributive law leaves the original second-factor point. -/
@[simp]
lemma toMonad_η (A : AlgebraicWFS L R) : A.toMonad.η = A.fact.point := rfl

/-- Forgetting the distributive law leaves the original multiplication. -/
@[simp]
lemma toMonad_μ (A : AlgebraicWFS L R) : A.toMonad.μ = A.μ := rfl

end AlgebraicWFS

/-- An algebraic weak factorization system is accessible when its base category is locally
presentable and the actual middle-object functor of its underlying factorization is accessible. -/
@[expose]
def AlgebraicWFS.IsAccessible {L R : MorphismProperty C} (A : AlgebraicWFS L R) : Prop :=
  IsLocallyPresentable.{w} C ∧ A.fact.Z.IsAccessible.{w}

namespace AlgebraicWFS.IsAccessible

variable {L R : MorphismProperty C} {A : AlgebraicWFS L R}

/-- Introduce accessibility from local presentability and accessibility of `A.fact.Z`. -/
lemma mk (A : AlgebraicWFS L R) (hC : IsLocallyPresentable.{w} C)
    (hZ : A.fact.Z.IsAccessible.{w}) : A.IsAccessible.{w} :=
  ⟨hC, hZ⟩

/-- Local presentability of the base category. -/
lemma isLocallyPresentable (h : A.IsAccessible.{w}) : IsLocallyPresentable.{w} C :=
  h.1

/-- Accessibility of the middle-object functor stored in the factorization field. -/
lemma fact_Z_isAccessible (h : A.IsAccessible.{w}) : A.fact.Z.IsAccessible.{w} :=
  h.2

end AlgebraicWFS.IsAccessible

end CategoryTheory.MorphismProperty
