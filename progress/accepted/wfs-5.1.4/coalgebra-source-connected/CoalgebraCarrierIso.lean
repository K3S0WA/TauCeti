/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monad.Algebra

/-!
# Transporting coalgebras along isomorphisms of their carriers

Move an Eilenberg--Moore coalgebra structure along an isomorphism of underlying objects. The
structure arrow is transported by conjugation. Counit and coassociativity are preserved.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Comonad.Coalgebra

open CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- Transport a coalgebra along an isomorphism of its underlying object. -/
abbrev ofCarrierIso {G : Comonad C} (a : G.Coalgebra) {B : C} (e : a.A ≅ B) :
    G.Coalgebra where
  A := B
  a := e.inv ≫ a.a ≫ G.map e.hom
  counit := by
    rw [← cancel_epi e.hom]
    simp only [Category.assoc, e.hom_inv_id_assoc, G.ε.naturality, a.counit_assoc,
      Functor.id_map, Category.comp_id]
  coassoc := by
    rw [← cancel_epi e.hom]
    simp only [Category.assoc, e.hom_inv_id_assoc, G.map_comp]
    rw [← Category.assoc (G.map e.hom) (G.map e.inv), ← G.map_comp,
      e.hom_inv_id, G.map_id, Category.id_comp]
    rw [G.δ.naturality, ← Category.assoc, a.coassoc]
    simp only [Category.assoc, Functor.comp_map]

/-- The transported coalgebra is isomorphic to the original coalgebra over the carrier iso. -/
def isoOfCarrierIso {G : Comonad C} (a : G.Coalgebra) {B : C} (e : a.A ≅ B) :
    a ≅ ofCarrierIso a e :=
  isoMk e (by
    change a.a ≫ G.map e.hom = e.hom ≫ (e.inv ≫ a.a ≫ G.map e.hom)
    exact (e.hom_inv_id_assoc (a.a ≫ G.map e.hom)).symm)

/-- Transport coalgebra morphisms along carrier isomorphisms at both ends. -/
def mapOfCarrierIso {G : Comonad C} {a b : G.Coalgebra} {X Y : C}
    (e : a.A ≅ X) (e' : b.A ≅ Y) (f : a ⟶ b) :
    ofCarrierIso a e ⟶ ofCarrierIso b e' :=
  (isoOfCarrierIso a e).inv ≫ f ≫ (isoOfCarrierIso b e').hom

@[simp] lemma mapOfCarrierIso_f {G : Comonad C} {a b : G.Coalgebra} {X Y : C}
    (e : a.A ≅ X) (e' : b.A ≅ Y) (f : a ⟶ b) :
    (mapOfCarrierIso e e' f).f = e.inv ≫ f.f ≫ e'.hom := rfl

@[simp] lemma ofCarrierIso_A {G : Comonad C} (a : G.Coalgebra) {B : C} (e : a.A ≅ B) :
    (ofCarrierIso a e).A = B := rfl

@[simp] lemma ofCarrierIso_a {G : Comonad C} (a : G.Coalgebra) {B : C} (e : a.A ≅ B) :
    (ofCarrierIso a e).a = e.inv ≫ a.a ≫ G.map e.hom := rfl

end CategoryTheory.Comonad.Coalgebra
