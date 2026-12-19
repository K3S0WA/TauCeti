/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monad.AlgebraCarrierIso

public section

namespace CategoryTheory.Monad.Algebra

open CategoryTheory

universe v u
variable {C : Type u} [Category.{v} C]

/-- A concrete ordinary-import instance of carrier transport, on a free algebra. -/
def transportedFreeAlgebra (T : Monad C) (X : C) : T.Algebra :=
  ofCarrierIso (T.free.obj X) (Iso.refl _)

/-- A genuine free-algebra morphism transported across reflected carrier isomorphisms. -/
def transportedFreeMap (T : Monad C) {X Y : C} (f : X ⟶ Y) :
    transportedFreeAlgebra T X ⟶ transportedFreeAlgebra T Y :=
  mapOfCarrierIso (Iso.refl _) (Iso.refl _) ((T.free).map f)

example (T : Monad C) (a : T.Algebra) {B : C} (e : a.A ≅ B) :
    (ofCarrierIso a e).a = (T : C ⥤ C).map e.inv ≫ a.a ≫ e.hom :=
  ofCarrierIso_a a e

#print axioms ofCarrierIso
#print axioms ofCarrierIso_A
#print axioms ofCarrierIso_a
#print axioms transportedFreeAlgebra
#print axioms isoOfCarrierIso
#print axioms mapOfCarrierIso
#print axioms transportedFreeMap

end CategoryTheory.Monad.Algebra
