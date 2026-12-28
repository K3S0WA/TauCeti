/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monad.Algebra

/-!
# Distributive laws between monads and comonads

A distributive law of a monad `T` over a comonad `P` is a natural transformation
`P ⋙ T ⟶ T ⋙ P` satisfying the four Beck equations. It lifts `T` to a monad on the
Eilenberg–Moore category of `P`-coalgebras and `P` to a comonad on the Eilenberg–Moore
category of `T`-algebras.

## Main definitions

* `CategoryTheory.DistributiveLaw`: the natural transformation and its four equations.
* `CategoryTheory.DistributiveLaw.liftMonad`: the lifted monad on coalgebras.
* `CategoryTheory.DistributiveLaw.liftComonad`: the lifted comonad on algebras.

## References

* J. Beck, Distributive laws.
* K. Hess, M. Kędziorek, E. Riehl and B. Shipley, *A necessary and sufficient condition for
  induced model structures*, Section 2.3.
-/


@[expose] public section

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C]

/-- A distributive law of a monad `T` over a comonad `P`, with the four Beck equations. -/
structure DistributiveLaw (T : Monad C) (P : Comonad C) extends
    NatTrans ((P : C ⥤ C) ⋙ (T : C ⥤ C)) ((T : C ⥤ C) ⋙ (P : C ⥤ C)) where
  /-- Compatibility with the monad unit. -/
  app_η : ∀ X, T.η.app ((P : C ⥤ C).obj X) ≫ app X = P.map (T.η.app X) := by
    cat_disch
  /-- Compatibility with the monad multiplication. -/
  app_μ : ∀ X, T.μ.app ((P : C ⥤ C).obj X) ≫ app X =
    T.map (app X) ≫ app ((T : C ⥤ C).obj X) ≫ P.map (T.μ.app X) := by
    cat_disch
  /-- Compatibility with the comonad counit. -/
  app_ε : ∀ X, app X ≫ P.ε.app ((T : C ⥤ C).obj X) = T.map (P.ε.app X) := by
    cat_disch
  /-- Compatibility with the comonad comultiplication. -/
  app_δ : ∀ X, app X ≫ P.δ.app ((T : C ⥤ C).obj X) =
    T.map (P.δ.app X) ≫ app ((P : C ⥤ C).obj X) ≫ P.map (app X) := by
    cat_disch

namespace DistributiveLaw

attribute [reassoc] app_η app_μ app_ε app_δ

variable {T : Monad C} {P : Comonad C} (χ : DistributiveLaw T P)

/-- The identity distributive law between the identity monad and identity comonad. -/
def id : DistributiveLaw (Monad.id C) (Comonad.id C) where
  toNatTrans :=
    { app := fun _ => 𝟙 _
      naturality := by intros; simp [Monad.id, Comonad.id] }
  app_η X := by simp [Monad.id, Comonad.id]
  app_μ X := by
    change 𝟙 X ≫ 𝟙 X = 𝟙 X ≫ 𝟙 X ≫ 𝟙 X
    simp
  app_ε X := by simp [Monad.id, Comonad.id]
  app_δ X := by
    change 𝟙 X ≫ 𝟙 X = 𝟙 X ≫ 𝟙 X ≫ 𝟙 X
    simp

/-- The action of the lifted monad on a `P`-coalgebra. -/
def liftMonadObj (X : P.Coalgebra) : P.Coalgebra where
  A := T.obj X.A
  a := T.map X.a ≫ χ.app X.A
  counit := by
    dsimp
    rw [Category.assoc, χ.app_ε, ← T.map_comp, X.counit, T.map_id]
  coassoc := by
    dsimp
    rw [Category.assoc, χ.app_δ, ← Category.assoc, ← Category.assoc,
      ← T.map_comp, X.coassoc, T.map_comp, Category.assoc, Category.assoc,
      reassoc_of% (χ.naturality X.a), P.map_comp]
    simp only [Category.assoc]

/-- The functor underlying the monad induced by `χ` on `P`-coalgebras. -/
def liftMonadFunctor : P.Coalgebra ⥤ P.Coalgebra where
  obj := liftMonadObj χ
  map {X Y} f :=
    { f := T.map f.f
      h := by
        have hχ : T.map (P.map f.f) ≫ χ.app Y.A =
            χ.app X.A ≫ P.map (T.map f.f) := χ.naturality f.f
        dsimp [liftMonadObj]
        rw [Category.assoc, ← hχ, ← T.map_comp_assoc, f.h, T.map_comp, Category.assoc] }
  map_id X := by ext; simp [liftMonadObj]
  map_comp f g := by
    apply Comonad.Coalgebra.Hom.ext
    simpa only [Comonad.Coalgebra.comp_f, liftMonadObj] using T.map_comp f.f g.f

@[simp]
lemma liftMonadFunctor_obj_A (X : P.Coalgebra) :
    ((liftMonadFunctor χ).obj X).A = T.obj X.A := rfl

@[simp]
lemma liftMonadFunctor_obj_a (X : P.Coalgebra) :
    ((liftMonadFunctor χ).obj X).a = T.map X.a ≫ χ.app X.A := rfl

@[simp]
lemma liftMonadFunctor_map_f {X Y : P.Coalgebra} (f : X ⟶ Y) :
    ((liftMonadFunctor χ).map f).f = T.map f.f := rfl

/-- The unit of the monad induced by `χ` on `P`-coalgebras. -/
def liftMonadUnit : 𝟭 P.Coalgebra ⟶ liftMonadFunctor χ where
  app X :=
    { f := T.η.app X.A
      h := by
        have hη : X.a ≫ T.η.app (P.obj X.A) =
            T.η.app X.A ≫ T.map X.a := T.η.naturality X.a
        dsimp [liftMonadObj]
        rw [← χ.app_η, reassoc_of% hη] }
  naturality X Y f := by
    apply Comonad.Coalgebra.Hom.ext
    exact T.η.naturality f.f

/-- The multiplication of the monad induced by `χ` on `P`-coalgebras. -/
def liftMonadMul : liftMonadFunctor χ ⋙ liftMonadFunctor χ ⟶ liftMonadFunctor χ where
  app X :=
    { f := T.μ.app X.A
      h := by
        dsimp [liftMonadObj]
        rw [T.map_comp, Category.assoc, Category.assoc, ← χ.app_μ,
          ← T.μ.naturality_assoc]
        simp only [Functor.comp_map] }
  naturality X Y f := by ext; exact T.μ.naturality f.f

/-- The monad on `P`-coalgebras induced by a distributive law `P ⋙ T ⟶ T ⋙ P`. -/
def liftMonad : Monad P.Coalgebra where
  toFunctor := liftMonadFunctor χ
  η := liftMonadUnit χ
  μ := liftMonadMul χ
  assoc X := by ext; exact T.assoc X.A
  left_unit X := by
    apply Comonad.Coalgebra.Hom.ext
    simp [liftMonadUnit, liftMonadMul, liftMonadFunctor, liftMonadObj]
  right_unit X := by
    apply Comonad.Coalgebra.Hom.ext
    simp [liftMonadUnit, liftMonadMul, liftMonadFunctor, liftMonadObj]


/-- The action of the lifted comonad on a `T`-algebra. -/
def liftComonadObj (X : T.Algebra) : T.Algebra where
  A := P.obj X.A
  a := χ.app X.A ≫ P.map X.a
  unit := by
    dsimp
    rw [← Category.assoc, χ.app_η, ← P.map_comp, X.unit]
    exact P.map_id X.A
  assoc := by
    have hχ : T.map (P.map X.a) ≫ χ.app X.A =
        χ.app (T.obj X.A) ≫ P.map (T.map X.a) := χ.naturality X.a
    dsimp
    rw [← Category.assoc, χ.app_μ]
    simp only [T.map_comp, Category.assoc]
    rw [← P.map_comp, X.assoc, P.map_comp, reassoc_of% hχ]

/-- The functor underlying the comonad induced by `χ` on `T`-algebras. -/
def liftComonadFunctor : T.Algebra ⥤ T.Algebra where
  obj := liftComonadObj χ
  map {X Y} f :=
    { f := P.map f.f
      h := by
        have hχ : T.map (P.map f.f) ≫ χ.app Y.A =
            χ.app X.A ≫ P.map (T.map f.f) := χ.naturality f.f
        dsimp [liftComonadObj]
        rw [← Category.assoc, hχ, Category.assoc, ← P.map_comp, f.h,
          P.map_comp, Category.assoc] }
  map_id X := by ext; simp [liftComonadObj]
  map_comp f g := by
    apply Monad.Algebra.Hom.ext
    simpa only [Monad.Algebra.comp_f, liftComonadObj] using P.map_comp f.f g.f

@[simp]
lemma liftComonadFunctor_obj_A (X : T.Algebra) :
    ((liftComonadFunctor χ).obj X).A = P.obj X.A := rfl

@[simp]
lemma liftComonadFunctor_obj_a (X : T.Algebra) :
    ((liftComonadFunctor χ).obj X).a = χ.app X.A ≫ P.map X.a := rfl

@[simp]
lemma liftComonadFunctor_map_f {X Y : T.Algebra} (f : X ⟶ Y) :
    ((liftComonadFunctor χ).map f).f = P.map f.f := rfl

/-- The counit of the comonad induced by `χ` on `T`-algebras. -/
def liftComonadCounit : liftComonadFunctor χ ⟶ 𝟭 T.Algebra where
  app X :=
    { f := P.ε.app X.A
      h := by
        have hε : P.map X.a ≫ P.ε.app X.A =
            P.ε.app (T.obj X.A) ≫ X.a := P.ε.naturality X.a
        dsimp [liftComonadObj]
        rw [Category.assoc, hε, ← Category.assoc, χ.app_ε] }
  naturality X Y f := by
    apply Monad.Algebra.Hom.ext
    exact P.ε.naturality f.f

/-- The comultiplication of the comonad induced by `χ` on `T`-algebras. -/
def liftComonadDelta : liftComonadFunctor χ ⟶
    liftComonadFunctor χ ⋙ liftComonadFunctor χ where
  app X :=
    { f := P.δ.app X.A
      h := by
        have hδ : P.map X.a ≫ P.δ.app X.A =
            P.δ.app (T.obj X.A) ≫ P.map (P.map X.a) := P.δ.naturality X.a
        dsimp [liftComonadObj]
        simp only [P.map_comp, Category.assoc]
        rw [← χ.app_δ_assoc, hδ] }
  naturality X Y f := by
    apply Monad.Algebra.Hom.ext
    exact P.δ.naturality f.f

/-- The comonad on `T`-algebras induced by a distributive law `P ⋙ T ⟶ T ⋙ P`. -/
def liftComonad : Comonad T.Algebra where
  toFunctor := liftComonadFunctor χ
  ε := liftComonadCounit χ
  δ := liftComonadDelta χ
  coassoc X := by
    apply Monad.Algebra.Hom.ext
    simp [liftComonadDelta, liftComonadFunctor, liftComonadObj]
  left_counit X := by
    apply Monad.Algebra.Hom.ext
    simp [liftComonadCounit, liftComonadDelta, liftComonadFunctor, liftComonadObj]
  right_counit X := by
    apply Monad.Algebra.Hom.ext
    simp [liftComonadCounit, liftComonadDelta, liftComonadFunctor, liftComonadObj]


@[simp]
lemma liftMonad_obj_A (X : P.Coalgebra) : (χ.liftMonad.obj X).A = T.obj X.A := rfl

@[simp]
lemma liftMonad_map_f {X Y : P.Coalgebra} (f : X ⟶ Y) :
    (χ.liftMonad.map f).f = T.map f.f := rfl

@[simp]
lemma liftComonad_obj_A (X : T.Algebra) : (χ.liftComonad.obj X).A = P.obj X.A := rfl

@[simp]
lemma liftComonad_map_f {X Y : T.Algebra} (f : X ⟶ Y) :
    (χ.liftComonad.map f).f = P.map f.f := rfl

end DistributiveLaw

end CategoryTheory
