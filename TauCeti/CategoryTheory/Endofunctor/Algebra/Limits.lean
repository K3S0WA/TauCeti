/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Creates
public import TauCeti.CategoryTheory.Endofunctor.Pointed

/-!
# Limits in categories of algebras for endofunctors

The forgetful functor from algebras for an endofunctor creates every limit that exists in the base.
The structure map on a limit is induced by the original structure maps. For algebras for a pointed
endofunctor, naturality of the pointing and the original unit laws prove the unit law on the limit.

The construction follows Richard Garner, Magdalena Kędziorek and Emily Riehl, *Lifting accessible
model structures*, proof of Lemma 2.11. No preservation by the underlying endofunctor is required.
-/

public section

namespace CategoryTheory

open Category CategoryTheory.Functor CategoryTheory.Limits

universe v u v₁ u₁

variable {C : Type u₁} [Category.{v₁} C]

namespace Endofunctor.Algebra

variable {R : C ⥤ C}
variable {J : Type u} [Category.{v} J]

namespace ForgetCreatesLimits

variable (D : J ⥤ Endofunctor.Algebra R) (c : Cone (D ⋙ forget R)) (t : IsLimit c)

/-- The natural transformation formed by the structure maps of a diagram of algebras. -/
@[expose, simps]
def γ : D ⋙ forget R ⋙ R ⟶ D ⋙ forget R where
  app j := (D.obj j).str
  naturality _X _Y f := (D.map f).h

/-- The cone whose limit-induced map is the algebra structure on the limit. -/
@[expose, implicit_reducible, simps!]
def newCone : Cone (D ⋙ forget R) where
  pt := R.obj c.pt
  π := (Functor.constComp _ _ R).inv ≫ whiskerRight c.π R ≫ γ D

/-- The algebra on the apex of a limit cone of underlying objects. -/
@[expose, implicit_reducible, simps]
def conePoint : Endofunctor.Algebra R where
  a := c.pt
  str := t.lift (newCone D c)

/-- The canonical lift of a cone of underlying objects to a cone of algebras. -/
@[expose, implicit_reducible, simps]
def liftedCone : Cone D where
  pt := conePoint D c t
  π :=
    { app := fun j =>
        { f := c.π.app j
          h :=
            (newCone_π_app D c j).symm.trans (t.fac (newCone D c) j).symm }
      naturality := fun X Y f => by
        simp only [Functor.const_obj_map]
        refine (Category.id_comp _).trans ?_
        apply Hom.ext
        exact (c.w f).symm }

/-- The canonical lifted cone of algebras is limiting. -/
@[expose, simps]
def liftedConeIsLimit : IsLimit (liftedCone D c t) where
  lift s :=
    { f := t.lift ((forget R).mapCone s)
      h :=
        t.hom_ext fun j => by
          let f : s.pt.a ⟶ c.pt := t.lift ((forget R).mapCone s)
          let p : c.pt ⟶ (D.obj j).a := c.π.app j
          have hf : f ≫ p = (s.π.app j).f := t.fac ((forget R).mapCone s) j
          have hp : t.lift (newCone D c) ≫ p = R.map p ≫ (D.obj j).str :=
            (t.fac (newCone D c) j).trans (newCone_π_app D c j)
          -- Use the explicitly typed maps to expose the limit-induced structure.
          change (R.map f ≫ t.lift (newCone D c)) ≫ p = (s.pt.str ≫ f) ≫ p
          rw [Category.assoc, Category.assoc, hp, ← R.map_comp_assoc, hf]
          exact (s.π.app j).h }
  fac s j := Hom.ext (t.fac ((forget R).mapCone s) j)
  uniq s m J := by
    apply Hom.ext
    let f : s.pt.a ⟶ c.pt := t.lift ((forget R).mapCone s)
    change m.f = f
    apply t.hom_ext
    intro j
    let p : c.pt ⟶ (D.obj j).a := c.π.app j
    have hf : f ≫ p = (s.π.app j).f := t.fac ((forget R).mapCone s) j
    change m.f ≫ p = f ≫ p
    exact (congr_arg Endofunctor.Algebra.Hom.f (J j)).trans hf.symm

end ForgetCreatesLimits

/-- The forgetful functor from algebras for an endofunctor creates all limits. -/
noncomputable instance forgetCreatesLimits : CreatesLimitsOfSize.{v, u} (forget R) where
  CreatesLimitsOfShape :=
    { CreatesLimit := fun {D} =>
        createsLimitOfReflectsIso fun c t =>
          { liftedCone := ForgetCreatesLimits.liftedCone D c t
            validLift := Cone.ext (Iso.refl _) fun j => (Category.id_comp (c.π.app j)).symm
            makesLimit := ForgetCreatesLimits.liftedConeIsLimit _ _ _ } }

end Endofunctor.Algebra

namespace PointedEndofunctor.Algebra

variable {R : C ⥤ C} {η : 𝟭 C ⟶ R}

/-- A pointed algebra morphism whose underlying morphism is an isomorphism is an isomorphism. -/
theorem iso_of_iso {A B : PointedEndofunctor.Algebra R η} (f : A ⟶ B) [IsIso f.f] :
    IsIso f :=
  ⟨⟨{ f := inv f.f
      comm := by simp }, Hom.ext (by simp), Hom.ext (by simp)⟩⟩

/-- The forgetful functor from pointed algebras is faithful. -/
instance forget_faithful (R : C ⥤ C) (η : 𝟭 C ⟶ R) : (forget R η).Faithful where
  map_injective h := Hom.ext h

/-- The forgetful functor from pointed algebras reflects isomorphisms. -/
instance forget_reflects_iso (R : C ⥤ C) (η : 𝟭 C ⟶ R) :
    (forget R η).ReflectsIsomorphisms where
  reflects := iso_of_iso

variable {J : Type u} [Category.{v} J]

namespace ForgetCreatesLimits

variable (D : J ⥤ PointedEndofunctor.Algebra R η) (c : Cone (D ⋙ forget R η))
variable (t : IsLimit c)

/-- The natural transformation formed by the structure maps of a diagram of pointed algebras. -/
@[expose, simps]
def γ : D ⋙ forget R η ⋙ R ⟶ D ⋙ forget R η where
  app j := (D.obj j).str
  naturality _X _Y f := (D.map f).comm

/-- The cone whose limit-induced map is the pointed algebra structure on the limit. -/
@[expose, implicit_reducible, simps!]
def newCone : Cone (D ⋙ forget R η) where
  pt := R.obj c.pt
  π := (Functor.constComp _ _ R).inv ≫ whiskerRight c.π R ≫ γ D

/-- The pointed algebra on the apex of a limit cone of underlying objects. -/
@[expose, implicit_reducible, simps]
def conePoint : PointedEndofunctor.Algebra R η where
  obj := c.pt
  str := t.lift (newCone D c)
  unit :=
    t.hom_ext fun j => by
      let p : c.pt ⟶ (D.obj j).obj := c.π.app j
      -- Use an explicitly typed cone leg before invoking naturality of the pointing.
      have hp : t.lift (newCone D c) ≫ p = R.map p ≫ (D.obj j).str :=
        (t.fac (newCone D c) j).trans (newCone_π_app D c j)
      change (η.app c.pt ≫ t.lift (newCone D c)) ≫ p = 𝟙 c.pt ≫ p
      rw [Category.assoc, hp]
      refine (η.naturality_assoc p (D.obj j).str).symm.trans ?_
      simp only [(D.obj j).unit, Functor.id_map, Category.id_comp]
      exact Category.comp_id p

/-- The canonical lift of a cone of underlying objects to a cone of pointed algebras. -/
@[expose, implicit_reducible, simps]
def liftedCone : Cone D where
  pt := conePoint D c t
  π :=
    { app := fun j =>
        { f := c.π.app j
          comm :=
            (newCone_π_app D c j).symm.trans (t.fac (newCone D c) j).symm }
      naturality := fun X Y f => by
        simp only [Functor.const_obj_map]
        refine (Category.id_comp _).trans ?_
        apply Hom.ext
        exact (c.w f).symm }

/-- The canonical lifted cone of pointed algebras is limiting. -/
@[expose, simps]
def liftedConeIsLimit : IsLimit (liftedCone D c t) where
  lift s :=
    { f := t.lift ((forget R η).mapCone s)
      comm :=
        t.hom_ext fun j => by
          let f : s.pt.obj ⟶ c.pt := t.lift ((forget R η).mapCone s)
          let p : c.pt ⟶ (D.obj j).obj := c.π.app j
          have hf : f ≫ p = (s.π.app j).f := t.fac ((forget R η).mapCone s) j
          have hp : t.lift (newCone D c) ≫ p = R.map p ≫ (D.obj j).str :=
            (t.fac (newCone D c) j).trans (newCone_π_app D c j)
          -- Use the explicitly typed maps to expose the limit-induced structure.
          change (R.map f ≫ t.lift (newCone D c)) ≫ p = (s.pt.str ≫ f) ≫ p
          rw [Category.assoc, Category.assoc, hp, ← R.map_comp_assoc, hf]
          exact (s.π.app j).comm }
  fac s j := Hom.ext (t.fac ((forget R η).mapCone s) j)
  uniq s m J := by
    apply Hom.ext
    let f : s.pt.obj ⟶ c.pt := t.lift ((forget R η).mapCone s)
    change m.f = f
    apply t.hom_ext
    intro j
    let p : c.pt ⟶ (D.obj j).obj := c.π.app j
    have hf : f ≫ p = (s.π.app j).f := t.fac ((forget R η).mapCone s) j
    change m.f ≫ p = f ≫ p
    exact (congr_arg PointedEndofunctor.Algebra.Hom.f (J j)).trans hf.symm

end ForgetCreatesLimits

/-- The forgetful functor from algebras for a pointed endofunctor creates all limits. -/
noncomputable instance forgetCreatesLimits : CreatesLimitsOfSize.{v, u} (forget R η) where
  CreatesLimitsOfShape :=
    { CreatesLimit := fun {D} =>
        createsLimitOfReflectsIso fun c t =>
          { liftedCone := ForgetCreatesLimits.liftedCone D c t
            validLift := Cone.ext (Iso.refl _) fun j => (Category.id_comp (c.π.app j)).symm
            makesLimit := ForgetCreatesLimits.liftedConeIsLimit _ _ _ } }

end PointedEndofunctor.Algebra

end CategoryTheory
