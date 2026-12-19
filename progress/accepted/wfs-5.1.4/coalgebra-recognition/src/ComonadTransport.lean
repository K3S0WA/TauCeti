/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monad.Algebra

/-!
# Full coalgebra transport across comonad isomorphisms

Complete Eilenberg--Moore coalgebras and morphisms are transported without changing carriers.
-/

@[expose] public section

universe v u

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition

open CategoryTheory
open CategoryTheory.Comonad

variable {C : Type u} [Category.{v} C]

/-- Transport a full coalgebra along a comonad isomorphism without changing its carrier. -/
def transportCoalgebra {T S : Comonad C} (e : T ≅ S) (a : T.Coalgebra) :
    S.Coalgebra where
  A := a.A
  a := a.a ≫ e.hom.app a.A
  counit := by
    simp only [Category.assoc, ComonadHom.app_ε]
    exact a.counit
  coassoc := by
    simp only [Functor.map_comp, Category.assoc]
    rw [← e.hom.naturality_assoc, ← a.coassoc_assoc]
    simp only [ComonadHom.app_δ]

/-- Transport a full coalgebra back along the inverse comonad isomorphism. -/
def untransportCoalgebra {T S : Comonad C} (e : T ≅ S) (b : S.Coalgebra) :
    T.Coalgebra where
  A := b.A
  a := b.a ≫ e.inv.app b.A
  counit := by
    simp only [Category.assoc, ComonadHom.app_ε]
    exact b.counit
  coassoc := by
    simp only [Functor.map_comp, Category.assoc]
    rw [← e.inv.naturality_assoc, ← b.coassoc_assoc]
    simp only [ComonadHom.app_δ]

@[simp] lemma transportCoalgebra_A {T S : Comonad C} (e : T ≅ S)
    (a : T.Coalgebra) : (transportCoalgebra e a).A = a.A := rfl

@[simp] lemma untransportCoalgebra_A {T S : Comonad C} (e : T ≅ S)
    (b : S.Coalgebra) : (untransportCoalgebra e b).A = b.A := rfl

@[simp] lemma transportCoalgebra_a {T S : Comonad C} (e : T ≅ S)
    (a : T.Coalgebra) : (transportCoalgebra e a).a = a.a ≫ e.hom.app a.A := rfl

@[simp] lemma untransportCoalgebra_a {T S : Comonad C} (e : T ≅ S)
    (b : S.Coalgebra) : (untransportCoalgebra e b).a = b.a ≫ e.inv.app b.A := rfl

/-- Full coalgebras are equal when their carriers and structure arrows agree. -/
theorem coalgebraExt {T : Comonad C} {a b : T.Coalgebra} (hA : a.A = b.A)
    (ha : hA ▸ a.a = b.a) : a = b := by
  cases a
  cases b
  cases hA
  cases ha
  rfl

/-- Forward and backward coalgebra transports are strictly inverse. -/
@[simp] theorem untransport_transport {T S : Comonad C} (e : T ≅ S)
    (a : T.Coalgebra) : untransportCoalgebra e (transportCoalgebra e a) = a := by
  refine coalgebraExt (a := untransportCoalgebra e (transportCoalgebra e a))
    (b := a) rfl ?_
  change (a.a ≫ e.hom.app a.A) ≫ e.inv.app a.A = a.a
  rw [Category.assoc]
  have h : e.hom.app a.A ≫ e.inv.app a.A = 𝟙 _ :=
    Iso.hom_inv_id_app (ComonadIso.toNatIso e) a.A
  rw [h, Category.comp_id]

/-- The inverse coalgebra transports are also strictly inverse. -/
@[simp] theorem transport_untransport {T S : Comonad C} (e : T ≅ S)
    (b : S.Coalgebra) : transportCoalgebra e (untransportCoalgebra e b) = b := by
  refine coalgebraExt (a := transportCoalgebra e (untransportCoalgebra e b))
    (b := b) rfl ?_
  change (b.a ≫ e.inv.app b.A) ≫ e.hom.app b.A = b.a
  rw [Category.assoc]
  have h : e.inv.app b.A ≫ e.hom.app b.A = 𝟙 _ :=
    Iso.inv_hom_id_app (ComonadIso.toNatIso e) b.A
  rw [h, Category.comp_id]

/-- The forward/backward transport round trip on structure arrows, with fixed carrier types. -/
@[simp] theorem untransport_transport_a {T S : Comonad C} (e : T ≅ S)
    (a : T.Coalgebra) :
    (untransportCoalgebra e (transportCoalgebra e a)).a = a.a := by
  change (a.a ≫ e.hom.app a.A) ≫ e.inv.app a.A = a.a
  rw [Category.assoc]
  have h : e.hom.app a.A ≫ e.inv.app a.A = 𝟙 _ :=
    Iso.hom_inv_id_app (ComonadIso.toNatIso e) a.A
  rw [h, Category.comp_id]

/-- The backward/forward transport round trip on structure arrows, with fixed carrier types. -/
@[simp] theorem transport_untransport_a {T S : Comonad C} (e : T ≅ S)
    (b : S.Coalgebra) :
    (transportCoalgebra e (untransportCoalgebra e b)).a = b.a := by
  change (b.a ≫ e.inv.app b.A) ≫ e.hom.app b.A = b.a
  rw [Category.assoc]
  have h : e.inv.app b.A ≫ e.hom.app b.A = 𝟙 _ :=
    Iso.inv_hom_id_app (ComonadIso.toNatIso e) b.A
  rw [h, Category.comp_id]

/-- Transport a coalgebra morphism with unchanged underlying carrier morphism. -/
def transportHom {T S : Comonad C} (e : T ≅ S) {a b : T.Coalgebra}
    (f : a ⟶ b) : transportCoalgebra e a ⟶ transportCoalgebra e b where
  f := f.f
  h := by
    change (a.a ≫ e.hom.app a.A) ≫ S.map f.f = f.f ≫ b.a ≫ e.hom.app b.A
    rw [Category.assoc, ← e.hom.naturality]
    rw [← Category.assoc, f.h, Category.assoc]

/-- Transport a coalgebra morphism back with unchanged underlying carrier morphism. -/
def untransportHom {T S : Comonad C} (e : T ≅ S) {a b : S.Coalgebra}
    (f : a ⟶ b) : untransportCoalgebra e a ⟶ untransportCoalgebra e b where
  f := f.f
  h := by
    change (a.a ≫ e.inv.app a.A) ≫ T.map f.f = f.f ≫ b.a ≫ e.inv.app b.A
    rw [Category.assoc, ← e.inv.naturality]
    rw [← Category.assoc, f.h, Category.assoc]

@[simp] lemma transportHom_f {T S : Comonad C} (e : T ≅ S) {a b : T.Coalgebra}
    (f : a ⟶ b) : (transportHom e f).f = f.f := rfl

@[simp] lemma untransportHom_f {T S : Comonad C} (e : T ≅ S) {a b : S.Coalgebra}
    (f : a ⟶ b) : (untransportHom e f).f = f.f := rfl

end CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition
