/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monad.Algebra

/-!
# Transporting algebras along isomorphisms of their carriers

Move an Eilenberg--Moore algebra structure along an isomorphism of underlying objects. The
structure arrow is transported by conjugation. Unit and associativity follow from the monad laws.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Monad.Algebra

open CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- Transport an algebra along an isomorphism of its underlying object. -/
abbrev ofCarrierIso {T : Monad C} (a : T.Algebra) {B : C} (e : a.A ≅ B) : T.Algebra where
  A := B
  a := (T : C ⥤ C).map e.inv ≫ a.a ≫ e.hom
  unit := by
    rw [← T.η.naturality_assoc, a.unit_assoc, Functor.id_map, e.inv_hom_id]
  assoc := by
    have he : (T : C ⥤ C).map e.hom ≫ (T : C ⥤ C).map e.inv = 𝟙 _ := by
      rw [← Functor.map_comp, e.hom_inv_id, Functor.map_id]
    calc
      T.μ.app B ≫ ((T : C ⥤ C).map e.inv ≫ a.a ≫ e.hom) =
          (T : C ⥤ C).map ((T : C ⥤ C).map e.inv) ≫ T.μ.app a.A ≫ a.a ≫ e.hom := by
        simpa only [Functor.comp_map, Category.assoc] using
          (T.μ.naturality_assoc e.inv (a.a ≫ e.hom)).symm
      _ = (T : C ⥤ C).map ((T : C ⥤ C).map e.inv) ≫
          (T : C ⥤ C).map a.a ≫ a.a ≫ e.hom := by rw [a.assoc_assoc]
      _ = (T : C ⥤ C).map ((T : C ⥤ C).map e.inv ≫ a.a ≫ e.hom) ≫
          ((T : C ⥤ C).map e.inv ≫ a.a ≫ e.hom) := by
        simp only [Functor.map_comp, Category.assoc]
        rw [← Category.assoc ((T : C ⥤ C).map e.hom) ((T : C ⥤ C).map e.inv), he,
          Category.id_comp]

/-- The transported algebra is isomorphic to the original algebra over the given carrier iso. -/
def isoOfCarrierIso {T : Monad C} (a : T.Algebra) {B : C} (e : a.A ≅ B) :
    a ≅ ofCarrierIso a e :=
  isoMk e (by
    -- Expose the transported carrier and its conjugated structure square.
    change (T : C ⥤ C).map e.hom ≫ ((T : C ⥤ C).map e.inv ≫ a.a ≫ e.hom) =
      a.a ≫ e.hom
    rw [← Functor.map_comp_assoc, e.hom_inv_id, Functor.map_id, Category.id_comp])

/-- Transport algebra morphisms along carrier isomorphisms at both ends. -/
def mapOfCarrierIso {T : Monad C} {a b : T.Algebra} {X Y : C}
    (e : a.A ≅ X) (e' : b.A ≅ Y) (f : a ⟶ b) :
    ofCarrierIso a e ⟶ ofCarrierIso b e' :=
  (isoOfCarrierIso a e).inv ≫ f ≫ (isoOfCarrierIso b e').hom

@[simp] lemma mapOfCarrierIso_f {T : Monad C} {a b : T.Algebra} {X Y : C}
    (e : a.A ≅ X) (e' : b.A ≅ Y) (f : a ⟶ b) :
    (mapOfCarrierIso e e' f).f = e.inv ≫ f.f ≫ e'.hom := by
  -- Expose the actual underlying transport morphism, including its carrier endpoints.
  change e.inv ≫ f.f ≫ e'.hom = e.inv ≫ f.f ≫ e'.hom
  rfl

@[simp] lemma ofCarrierIso_A {T : Monad C} (a : T.Algebra) {B : C} (e : a.A ≅ B) :
    (ofCarrierIso a e).A = B := rfl

@[simp] lemma ofCarrierIso_a {T : Monad C} (a : T.Algebra) {B : C} (e : a.A ≅ B) :
    (ofCarrierIso a e).a = (T : C ⥤ C).map e.inv ≫ a.a ≫ e.hom := rfl

end CategoryTheory.Monad.Algebra
