/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monad.DistributiveLaw
public import TauCeti.CategoryTheory.Presentable.AlgebraAccessible
public import TauCeti.CategoryTheory.Presentable.CoalgebraAccessible

import Mathlib.CategoryTheory.Presentable.Uniformization

/-!
# Bialgebras for a distributive law

For a distributive law `χ` of a monad `T` over a comonad `P`, a bialgebra is an algebra for
the monad induced by `χ` on `P`-coalgebras. Equivalently, it is a coalgebra for the comonad
induced by `χ` on `T`-algebras. The comparison is strictly identity-on-carriers.

The two forgetful functors, to `P`-coalgebras and to `T`-algebras, are respectively right and
left adjoints. Their free and cofree constructions make both adjoint squares commute strictly.

## Main definitions

* `CategoryTheory.DistributiveLaw.Bialgebra`: bialgebras for a distributive law.
* `CategoryTheory.DistributiveLaw.Bialgebra.liftComonadEquivalence`: the two presentations.
* `CategoryTheory.DistributiveLaw.Bialgebra.freeAdj` and `forgetCoalgebraAdj`: the adjunctions.
-/

@[expose] public section

namespace CategoryTheory
open Limits

universe w v u

variable {C : Type u} [Category.{v} C]

namespace DistributiveLaw

variable {T : Monad C} {P : Comonad C} (χ : DistributiveLaw T P)

/-- The category of bialgebras for a distributive law of `T` over `P`. -/
abbrev Bialgebra := χ.liftMonad.Algebra

namespace Bialgebra

/-- View a bialgebra as a coalgebra for the comonad induced on `T`-algebras. -/
def toLiftComonad : Bialgebra χ ⥤ χ.liftComonad.Coalgebra where
  obj X :=
    { A :=
        { A := X.A.A
          a := X.a.f
          unit := congrArg Comonad.Coalgebra.Hom.f X.unit
          assoc := congrArg Comonad.Coalgebra.Hom.f X.assoc }
      a :=
        { f := X.A.a
          h := by
            dsimp [liftComonad, liftMonad, liftComonadFunctor, liftMonadFunctor,
              liftComonadObj, liftMonadObj]
            rw [← Category.assoc]
            exact X.a.h }
      counit := by
        apply Monad.Algebra.Hom.ext
        exact X.A.counit
      coassoc := by
        apply Monad.Algebra.Hom.ext
        exact X.A.coassoc }
  map {X Y} f :=
    { f :=
        { f := f.f.f
          h := congrArg Comonad.Coalgebra.Hom.f f.h }
      h := by
        apply Monad.Algebra.Hom.ext
        simpa only [liftComonad, liftComonadFunctor_map_f, liftComonadFunctor_obj_A,
          Monad.Algebra.comp_f] using f.f.h }

/-- View a coalgebra for the induced comonad as a bialgebra. -/
def ofLiftComonad : χ.liftComonad.Coalgebra ⥤ Bialgebra χ where
  obj X :=
    { A :=
        { A := X.A.A
          a := X.a.f
          counit := congrArg Monad.Algebra.Hom.f X.counit
          coassoc := congrArg Monad.Algebra.Hom.f X.coassoc }
      a :=
        { f := X.A.a
          h := by
            dsimp [liftComonad, liftMonad, liftComonadFunctor, liftMonadFunctor,
              liftComonadObj, liftMonadObj]
            rw [Category.assoc]
            exact X.a.h }
      unit := by
        apply Comonad.Coalgebra.Hom.ext
        exact X.A.unit
      assoc := by
        apply Comonad.Coalgebra.Hom.ext
        exact X.A.assoc }
  map {X Y} f :=
    { f :=
        { f := f.f.f
          h := congrArg Monad.Algebra.Hom.f f.h }
      h := by
        apply Comonad.Coalgebra.Hom.ext
        simpa only [liftMonad, liftMonadFunctor_map_f, liftMonadFunctor_obj_A,
          Comonad.Coalgebra.comp_f] using f.f.h }

@[simp]
lemma toLiftComonad_obj_A_A (X : Bialgebra χ) :
    ((toLiftComonad χ).obj X).A.A = X.A.A := rfl

@[simp]
lemma toLiftComonad_obj_A_a (X : Bialgebra χ) :
    ((toLiftComonad χ).obj X).A.a = X.a.f := rfl

@[simp]
lemma toLiftComonad_obj_a_f (X : Bialgebra χ) :
    ((toLiftComonad χ).obj X).a.f = X.A.a := rfl

@[simp]
lemma toLiftComonad_map_f_f {X Y : Bialgebra χ} (f : X ⟶ Y) :
    ((toLiftComonad χ).map f).f.f = f.f.f := rfl

@[simp]
lemma ofLiftComonad_obj_A_A (X : χ.liftComonad.Coalgebra) :
    ((ofLiftComonad χ).obj X).A.A = X.A.A := rfl

@[simp]
lemma ofLiftComonad_obj_A_a (X : χ.liftComonad.Coalgebra) :
    ((ofLiftComonad χ).obj X).A.a = X.a.f := rfl

@[simp]
lemma ofLiftComonad_obj_a_f (X : χ.liftComonad.Coalgebra) :
    ((ofLiftComonad χ).obj X).a.f = X.A.a := rfl

@[simp]
lemma ofLiftComonad_map_f_f {X Y : χ.liftComonad.Coalgebra} (f : X ⟶ Y) :
    ((ofLiftComonad χ).map f).f.f = f.f.f := rfl

/-- The unit component of the bialgebra presentation equivalence. -/
def unitIsoApp (X : Bialgebra χ) :
    X ≅ (ofLiftComonad χ).obj ((toLiftComonad χ).obj X) :=
  Monad.Algebra.isoMk (T := χ.liftMonad) (A := X)
    (B := (ofLiftComonad χ).obj ((toLiftComonad χ).obj X))
    (Comonad.Coalgebra.isoMk (T := P) (A := X.A)
      (B := ((ofLiftComonad χ).obj ((toLiftComonad χ).obj X)).A)
      (Iso.refl _) (by
        -- The round trip preserves the coalgebra structure map.
        change X.A.a ≫ P.map (𝟙 X.A.A) = 𝟙 X.A.A ≫ X.A.a
        simp))
    (by
      apply Comonad.Coalgebra.Hom.ext
      -- The unit component is the identity on the underlying bialgebra map.
      change T.map (𝟙 X.A.A) ≫ X.a.f = X.a.f ≫ 𝟙 X.A.A
      simp only [liftMonad_obj_A, T.map_id]
      exact (Category.id_comp _).trans (Category.comp_id _).symm)

/-- The counit component of the bialgebra presentation equivalence. -/
def counitIsoApp (X : χ.liftComonad.Coalgebra) :
    (toLiftComonad χ).obj ((ofLiftComonad χ).obj X) ≅ X :=
  Comonad.Coalgebra.isoMk (T := χ.liftComonad)
    (A := (toLiftComonad χ).obj ((ofLiftComonad χ).obj X)) (B := X)
    (Monad.Algebra.isoMk (T := T)
      (A := ((toLiftComonad χ).obj ((ofLiftComonad χ).obj X)).A) (B := X.A)
      (Iso.refl _) (by
        -- The round trip preserves the algebra structure map.
        change T.map (𝟙 X.A.A) ≫ X.A.a = X.A.a ≫ 𝟙 X.A.A
        simp))
    (by
      apply Monad.Algebra.Hom.ext
      -- The counit component is the identity on the underlying coalgebra map.
      change X.a.f ≫ P.map (𝟙 X.A.A) = 𝟙 X.A.A ≫ X.a.f
      simp only [liftComonad_obj_A, P.map_id]
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

@[simp]
lemma unitIsoApp_hom_f_f (X : Bialgebra χ) :
    (unitIsoApp χ X).hom.f.f = 𝟙 X.A.A := by
  unfold unitIsoApp
  apply Comonad.Coalgebra.isoMk_hom_f
  change X.A.a ≫ P.map (𝟙 X.A.A) = 𝟙 X.A.A ≫ X.A.a
  simp

@[simp]
lemma counitIsoApp_hom_f_f (X : χ.liftComonad.Coalgebra) :
    (counitIsoApp χ X).hom.f.f = 𝟙 X.A.A := by
  unfold counitIsoApp
  apply Monad.Algebra.isoMk_hom_f
  change T.map (𝟙 X.A.A) ≫ X.A.a = X.A.a ≫ 𝟙 X.A.A
  simp

/-- The two presentations of bialgebras are equivalent, strictly on their carriers. -/
def liftComonadEquivalence : Bialgebra χ ≌ χ.liftComonad.Coalgebra where
  functor := toLiftComonad χ
  inverse := ofLiftComonad χ
  unitIso := NatIso.ofComponents (unitIsoApp χ) (fun {X Y} f => by
    apply Monad.Algebra.Hom.ext
    apply Comonad.Coalgebra.Hom.ext
    -- The unit is the identity on carriers.
    simp)
  counitIso := NatIso.ofComponents (counitIsoApp χ) (fun {X Y} f => by
    apply Comonad.Coalgebra.Hom.ext
    apply Monad.Algebra.Hom.ext
    -- The counit is the identity on carriers.
    simp)
  functor_unitIso_comp X := by
    apply Comonad.Coalgebra.Hom.ext
    apply Monad.Algebra.Hom.ext
    change (unitIsoApp χ X).hom.f.f ≫
      (counitIsoApp χ ((toLiftComonad χ).obj X)).hom.f.f = 𝟙 X.A.A
    rw [unitIsoApp_hom_f_f, counitIsoApp_hom_f_f]
    exact Category.id_comp _

/-- Forget the algebra structure of a bialgebra, leaving its `P`-coalgebra. -/
def forgetAlgebra : Bialgebra χ ⥤ P.Coalgebra := χ.liftMonad.forget

/-- Forget the coalgebra structure of a bialgebra, leaving its `T`-algebra. -/
def forgetCoalgebra : Bialgebra χ ⥤ T.Algebra :=
  toLiftComonad χ ⋙ χ.liftComonad.forget

/-- The free bialgebra on a `P`-coalgebra. -/
def free : P.Coalgebra ⥤ Bialgebra χ := χ.liftMonad.free

/-- The cofree bialgebra on a `T`-algebra. -/
def cofree : T.Algebra ⥤ Bialgebra χ :=
  χ.liftComonad.cofree ⋙ ofLiftComonad χ

/-- The free-forgetful adjunction over the category of `P`-coalgebras. -/
def freeAdj : free χ ⊣ forgetAlgebra χ := χ.liftMonad.adj

/-- The forgetful-cofree adjunction over the category of `T`-algebras. -/
noncomputable def forgetCoalgebraAdj : forgetCoalgebra χ ⊣ cofree χ := by
  simpa only [forgetCoalgebra, cofree, liftComonadEquivalence] using
    (liftComonadEquivalence χ).toAdjunction.comp χ.liftComonad.adj

/-- Forgetting a free bialgebra's coalgebra is the free-algebra morphism. -/
@[simp]
lemma free_forgetCoalgebra_map {X Y : P.Coalgebra} (f : X ⟶ Y) :
    (forgetCoalgebra χ).map ((free χ).map f) = (P.forget ⋙ T.free).map f := rfl

/-- Forgetting a cofree bialgebra's algebra is the cofree-coalgebra morphism. -/
@[simp]
lemma cofree_forgetAlgebra_map {X Y : T.Algebra} (f : X ⟶ Y) :
    (forgetAlgebra χ).map ((cofree χ).map f) = (T.forget ⋙ P.cofree).map f := rfl

/-- Forgetting a free bialgebra's coalgebra is the free-algebra map on the carrier. -/
@[simp]
lemma free_forgetCoalgebra_map_f {X Y : P.Coalgebra} (f : X ⟶ Y) :
    ((forgetAlgebra χ).map ((free χ).map f)).f = T.map f.f := rfl

/-- Forgetting a cofree bialgebra's algebra is the cofree-coalgebra map on the carrier. -/
@[simp]
lemma cofree_forgetAlgebra_map_f {X Y : T.Algebra} (f : X ⟶ Y) :
    ((forgetAlgebra χ).map ((cofree χ).map f)).f = P.map f.f := rfl

/-- The two forgetful functors to the base have the same underlying map. -/
@[simp]
lemma forgetCoalgebra_forget_map {X Y : Bialgebra χ} (f : X ⟶ Y) :
    ((forgetCoalgebra χ).map f).f = (forgetAlgebra χ ⋙ P.forget).map f := rfl

/-- The forgetful functor to `P`-coalgebras is a right adjoint. -/
instance : (forgetAlgebra χ).IsRightAdjoint := ⟨free χ, ⟨freeAdj χ⟩⟩

/-- The forgetful functor to `T`-algebras is a left adjoint. -/
instance : (forgetCoalgebra χ).IsLeftAdjoint := ⟨cofree χ, ⟨forgetCoalgebraAdj χ⟩⟩

/-- The monad lifted to coalgebras is accessible whenever the original monad is accessible. -/
theorem isAccessible_liftMonad [IsAccessibleCategory.{w} C]
    [(T : C ⥤ C).IsAccessible.{w}] :
    (χ.liftMonad : P.Coalgebra ⥤ P.Coalgebra).IsAccessible.{w} := by
  obtain ⟨κ, _, hC, -, hT, -⟩ :=
    IsCardinalAccessibleCategory.uniformization_of_small (fun _ : Fin 1 => (T : C ⥤ C))
  let _ : IsCardinalAccessibleCategory C κ := hC
  let _ : (T : C ⥤ C).IsCardinalAccessible κ := hT 0
  refine ⟨κ, inferInstance, ⟨fun J _ _ => ?_⟩⟩
  have := HasCardinalFilteredColimits.hasColimitsOfShape C κ J
  have := (T : C ⥤ C).preservesColimitsOfShape_of_isCardinalAccessible κ J
  refine ⟨fun {K} => ⟨fun {c} hc => ⟨?_⟩⟩⟩
  apply isColimitOfReflects P.forget
  exact isColimitOfPreserves (T : C ⥤ C) (isColimitOfPreserves P.forget hc)

/-- Bialgebras for accessible `T` and `P` form a locally presentable category. -/
theorem isLocallyPresentable [IsLocallyPresentable.{w} C]
    [(T : C ⥤ C).IsAccessible.{w}] [(P : C ⥤ C).IsAccessible.{w}] :
    IsLocallyPresentable.{w} (Bialgebra χ) := by
  let _ : IsLocallyPresentable.{w} P.Coalgebra := P.isLocallyPresentable
  let _ : (χ.liftMonad : P.Coalgebra ⥤ P.Coalgebra).IsAccessible.{w} :=
    isAccessible_liftMonad χ
  exact χ.liftMonad.isLocallyPresentable

end Bialgebra

end DistributiveLaw

end CategoryTheory
