/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicCoalgebraProp4Distributivity
public import Prop4Consumer

/-!
# Ordinary-import consumer of coalgebra distributivity reconstruction

The accepted forward-adapter consumer supplies a concrete `Type 0` vertical coalgebra
composition.  Here its reconstructed AWFS and all new central-distributivity results are used
through ordinary imports.
-/

public section

namespace CategoryTheory.MorphismProperty.FunctorialFactorizationData.FactorizationComonad
namespace ForwardAdapter

open CategoryTheory
open FunctorialFactorizationData
open VerticalComposition

/-- The fixed concrete factorization used by the accepted Type 0 adapter. -/
abbrev typeZeroFactorization := isomorphismsTopFactorizationData (C := Type 0)

/-- The fixed concrete raw first-factor comonad. -/
abbrev typeZeroComonadInput : FactorizationComonad typeZeroFactorization :=
  ofAWFS (isomorphismsTopAlgebraicWFS (C := Type 0))

/-- The genuine AWFS reconstructed from the concrete vertical coalgebra composition. -/
abbrev typeZeroReconstructedWFS := typeZeroVertical.toAlgebraicWFS

example (f : Arrow (Type 0)) :
    (typeZeroVertical.distributivity.app f).left = (typeZeroComonadInput.δ.app f).right :=
  typeZeroVertical.distributivityComponent_left f

example (f : Arrow (Type 0)) :
    (typeZeroVertical.distributivity.app f).right = multiplicationRight typeZeroVertical f :=
  typeZeroVertical.distributivityComponent_right f

example (f : Arrow (Type 0)) :
    (typeZeroVertical.distributivity.app f).left ≫
      typeZeroFactorization.p.app (typeZeroFactorization.lFun.obj f) =
      typeZeroFactorization.i.app (typeZeroFactorization.rFun.obj f) ≫
        (typeZeroVertical.distributivity.app f).right :=
  (typeZeroVertical.distributivity.app f).w

example (f : Arrow (Type 0)) :
    typeZeroFactorization.lFun.map (typeZeroFactorization.point.app f) ≫
        typeZeroVertical.distributivity.app f =
      typeZeroFactorization.point.app (typeZeroFactorization.lFun.obj f) :=
  typeZeroVertical.Δ_point f

example (f : Arrow (Type 0)) :
    typeZeroVertical.distributivity.app f ≫
        typeZeroFactorization.rFun.map (typeZeroFactorization.copoint.app f) =
      typeZeroFactorization.copoint.app (typeZeroFactorization.rFun.obj f) :=
  typeZeroVertical.Δ_copoint f

example (f : Arrow (Type 0)) :
    Cell (composite typeZeroVertical f) (distributivityIntermediate typeZeroVertical f)
      (distributivityFirstSquare (K := typeZeroComonadInput) f) :=
  typeZeroVertical.distributivityFirstCell f

example (f : Arrow (Type 0)) :
    Cell (distributivityIntermediate typeZeroVertical f)
      (composite typeZeroVertical (typeZeroFactorization.lFun.obj f))
      (typeZeroVertical.distributivitySecondSquare f) :=
  typeZeroVertical.distributivitySecondCell f

example (f : Arrow (Type 0)) :
    distributivityLeftHom typeZeroVertical f = distributivityRightHom typeZeroVertical f :=
  typeZeroVertical.distributivityLeftHom_eq_right f

example (f : Arrow (Type 0)) :
    multiplicationRight typeZeroVertical f ≫ (typeZeroComonadInput.δ.app f).right =
      (typeZeroComonadInput.δ.app (typeZeroFactorization.rFun.obj f)).right ≫
        typeZeroFactorization.Z.map (typeZeroVertical.distributivity.app f) ≫
          multiplicationRight typeZeroVertical (typeZeroFactorization.lFun.obj f) :=
  typeZeroVertical.distributivity_middle f

example (f : Arrow (Type 0)) :
    typeZeroFactorization.lFun.map (typeZeroVertical.multiplication.app f) ≫
        typeZeroVertical.distributivity.app f =
      typeZeroVertical.distributivity.app (typeZeroFactorization.rFun.obj f) ≫
        typeZeroFactorization.rFun.map (typeZeroVertical.distributivity.app f) ≫
          typeZeroVertical.multiplication.app (typeZeroFactorization.lFun.obj f) :=
  typeZeroVertical.Δ_μ f

example (f : Arrow (Type 0)) :
    typeZeroVertical.distributivity.app f ≫
        typeZeroFactorization.rFun.map (typeZeroComonadInput.δ.app f) =
      typeZeroComonadInput.δ.app (typeZeroFactorization.rFun.obj f) ≫
        typeZeroFactorization.lFun.map
          (X := (typeZeroFactorization.rFun ⋙ typeZeroFactorization.lFun).obj f)
          (Y := (typeZeroFactorization.lFun ⋙ typeZeroFactorization.rFun).obj f)
          (typeZeroVertical.distributivity.app f) ≫
          typeZeroVertical.distributivity.app (typeZeroFactorization.lFun.obj f) :=
  typeZeroVertical.Δ_δ f

example : typeZeroReconstructedWFS.fact = typeZeroFactorization :=
  typeZeroVertical.toAlgebraicWFS_fact

example : typeZeroReconstructedWFS.δ = typeZeroComonadInput.δ :=
  typeZeroVertical.toAlgebraicWFS_δ

example : typeZeroReconstructedWFS.μ = typeZeroVertical.multiplication :=
  typeZeroVertical.toAlgebraicWFS_μ

example : typeZeroReconstructedWFS.Δ = typeZeroVertical.distributivity :=
  typeZeroVertical.toAlgebraicWFS_Δ

example : typeZeroReconstructedWFS.toComonad = typeZeroComonadInput.toComonad :=
  typeZeroVertical.toAlgebraicWFS_toComonad

example : typeZeroReconstructedWFS.toMonad = typeZeroMonad :=
  typeZeroVertical.toAlgebraicWFS_toMonad

end ForwardAdapter
end CategoryTheory.MorphismProperty.FunctorialFactorizationData.FactorizationComonad
