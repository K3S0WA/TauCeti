/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monad.Algebra

/-!
# Full algebra transport across monad isomorphisms

Complete Eilenberg–Moore structures and morphisms are transported without changing carriers.
-/

@[expose] public section

universe v u

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.StrictRecognition

open CategoryTheory
open CategoryTheory.Monad

variable {C : Type u} [Category.{v} C]

/-- Transport a full algebra along a monad isomorphism without changing its carrier. -/
def transportAlgebra {T S : Monad C} (e : T ≅ S) (a : T.Algebra) : S.Algebra :=
  (Monad.algebraEquivOfIsoMonads e).functor.obj a

/-- Transport a full algebra back along the inverse monad isomorphism. -/
def untransportAlgebra {T S : Monad C} (e : T ≅ S) (b : S.Algebra) : T.Algebra :=
  (Monad.algebraEquivOfIsoMonads e).inverse.obj b

@[simp] lemma transportAlgebra_A {T S : Monad C} (e : T ≅ S) (a : T.Algebra) :
    (transportAlgebra e a).A = a.A := rfl

@[simp] lemma untransportAlgebra_A {T S : Monad C} (e : T ≅ S) (b : S.Algebra) :
    (untransportAlgebra e b).A = b.A := rfl

@[simp] lemma transportAlgebra_a {T S : Monad C} (e : T ≅ S) (a : T.Algebra) :
    (transportAlgebra e a).a = e.inv.app a.A ≫ a.a := rfl

@[simp] lemma untransportAlgebra_a {T S : Monad C} (e : T ≅ S) (b : S.Algebra) :
    (untransportAlgebra e b).a = e.hom.app b.A ≫ b.a := rfl

/-- Full algebras are equal when their carriers and transported structure squares agree. -/
theorem algebraExt {T : Monad C} {a b : T.Algebra} (hA : a.A = b.A)
    (ha : hA ▸ a.a = b.a) : a = b := by
  cases a
  cases b
  cases hA
  cases ha
  rfl

/-- The two strict algebra transports are inverse on complete algebra structures. -/
@[simp] theorem untransport_transport {T S : Monad C} (e : T ≅ S) (a : T.Algebra) :
    untransportAlgebra e (transportAlgebra e a) = a := by
  refine algebraExt (a := untransportAlgebra e (transportAlgebra e a)) (b := a) rfl ?_
  -- Reduce algebra extensionality to the conjugated structure square.
  change e.hom.app a.A ≫ e.inv.app a.A ≫ a.a = a.a
  have h : e.hom.app a.A ≫ e.inv.app a.A = 𝟙 _ :=
    Iso.hom_inv_id_app (MonadIso.toNatIso e) a.A
  rw [← Category.assoc, h, Category.id_comp]

/-- The inverse transports are inverse on complete algebra structures. -/
@[simp] theorem transport_untransport {T S : Monad C} (e : T ≅ S) (b : S.Algebra) :
    transportAlgebra e (untransportAlgebra e b) = b := by
  refine algebraExt (a := transportAlgebra e (untransportAlgebra e b)) (b := b) rfl ?_
  -- Reduce the inverse extensionality goal to its structure square.
  change e.inv.app b.A ≫ e.hom.app b.A ≫ b.a = b.a
  have h : e.inv.app b.A ≫ e.hom.app b.A = 𝟙 _ :=
    Iso.inv_hom_id_app (MonadIso.toNatIso e) b.A
  rw [← Category.assoc, h, Category.id_comp]

/-- Transport an algebra morphism with unchanged underlying square. -/
def transportHom {T S : Monad C} (e : T ≅ S) {a b : T.Algebra} (f : a ⟶ b) :
    transportAlgebra e a ⟶ transportAlgebra e b :=
  (Monad.algebraEquivOfIsoMonads e).functor.map f

/-- Transport an algebra morphism back with unchanged underlying square. -/
def untransportHom {T S : Monad C} (e : T ≅ S) {a b : S.Algebra}
    (f : a ⟶ b) : untransportAlgebra e a ⟶ untransportAlgebra e b :=
  (Monad.algebraEquivOfIsoMonads e).inverse.map f

@[simp] lemma transportHom_f {T S : Monad C} (e : T ≅ S) {a b : T.Algebra}
    (f : a ⟶ b) : (transportHom e f).f = f.f := rfl

@[simp] lemma untransportHom_f {T S : Monad C} (e : T ≅ S) {a b : S.Algebra}
    (f : a ⟶ b) : (untransportHom e f).f = f.f := rfl

end CategoryTheory.MorphismProperty.AlgebraicWFS.StrictRecognition
