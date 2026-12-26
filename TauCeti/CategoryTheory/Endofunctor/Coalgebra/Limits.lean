/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Endofunctor.Pointed
public import Mathlib.CategoryTheory.Limits.Creates

/-!
# Colimits of coalgebras for endofunctors

The forgetful functor from coalgebras for an endofunctor creates every colimit which exists in the
base category. No preservation hypothesis on the endofunctor is needed: the coalgebra structure on
the colimit is induced by the original structure maps. This is the coalgebra dual of the limit
construction in the proof of GKR, Lemma 2.11.

The same construction gives colimits of coalgebras for a copointed endofunctor. Naturality of the
counit and the original counit identities prove the counit identity on the colimit. The copointed
forgetful functor is also faithful and reflects isomorphisms.
-/

@[expose] public section

namespace CategoryTheory

open Category CategoryTheory.Functor CategoryTheory.Limits

universe v u v₁ u₁

variable {C : Type u₁} [Category.{v₁} C]

namespace Endofunctor.Coalgebra

variable {F : C ⥤ C} {J : Type u} [Category.{v} J]

namespace ForgetCreatesColimits

variable (D : J ⥤ Coalgebra F) (c : Cocone (D ⋙ forget F)) (t : IsColimit c)

/-- The natural transformation given by the coalgebra structure maps. -/
@[simps]
def γ : D ⋙ forget F ⟶ D ⋙ forget F ⋙ F where
  app j := (D.obj j).str
  naturality _X _Y f := (D.map f).h.symm

/-- The cocone on `F` applied to the colimit point, induced by the coalgebra structures. -/
@[simps! ι_app]
def newCocone : Cocone (D ⋙ forget F) where
  pt := F.obj c.pt
  ι := γ D ≫ whiskerRight c.ι F ≫ (Functor.constComp J _ F).hom

/-- The coalgebra structure map induced on the colimit point. -/
def lambda : c.pt ⟶ F.obj c.pt :=
  t.desc (newCocone D c)

/-- The defining equation of the induced coalgebra structure map. -/
@[reassoc]
theorem commuting (j : J) :
    c.ι.app j ≫ lambda D c t = (D.obj j).str ≫ F.map (c.ι.app j) :=
  (t.fac (newCocone D c) j).trans (newCocone_ι_app D c j)

/-- The coalgebra structure on the colimit of the underlying diagram. -/
@[simps]
abbrev coconePoint : Coalgebra F where
  V := c.pt
  str := lambda D c t

/-- The colimit cocone lifted to coalgebras. -/
@[simps]
abbrev liftedCocone : Cocone D where
  pt := coconePoint D c t
  ι :=
    { app := fun j =>
        { f := c.ι.app j
          h := (commuting D c t j).symm }
      naturality := fun X Y f => by
        apply Hom.ext
        dsimp
        exact (c.w f).trans (Category.comp_id _).symm }

/-- The lifted cocone is colimiting. -/
@[simps]
def liftedCoconeIsColimit : IsColimit (liftedCocone D c t) where
  desc s :=
    { f := t.desc ((forget F).mapCocone s)
      h := t.hom_ext fun j => by
        refine (commuting_assoc D c t j _).trans ?_
        refine (Category.assoc (D.obj j).str (F.map (c.ι.app j))
          (F.map (t.desc ((forget F).mapCocone s)))).trans ?_
        refine (congrArg (fun k => (D.obj j).str ≫ k) (F.map_comp _ _).symm).trans ?_
        refine (congrArg (fun k => (D.obj j).str ≫ F.map k)
          (t.fac ((forget F).mapCocone s) j)).trans ?_
        refine (s.ι.app j).h.trans ?_
        refine (congrArg (fun k => k ≫ s.pt.str)
          (t.fac ((forget F).mapCocone s) j).symm).trans ?_
        exact Category.assoc _ _ _ }
  fac s j := by
    apply Hom.ext
    exact t.fac ((forget F).mapCocone s) j
  uniq s m J := by
    apply Hom.ext
    apply t.hom_ext
    intro j
    exact (congrArg Hom.f (J j)).trans (t.fac ((forget F).mapCocone s) j).symm

end ForgetCreatesColimits

/-- The forgetful functor from endofunctor coalgebras creates all colimits in the base. -/
noncomputable instance forgetCreatesColimits : CreatesColimitsOfSize.{v, u} (forget F) where
  CreatesColimitsOfShape :=
    { CreatesColimit := fun {D} =>
        createsColimitOfReflectsIso fun c t =>
          { liftedCocone := ForgetCreatesColimits.liftedCocone D c t
            validLift := Cocone.ext (Iso.refl c.pt) fun j => Category.comp_id (c.ι.app j)
            makesColimit := ForgetCreatesColimits.liftedCoconeIsColimit _ _ _ } }

end Endofunctor.Coalgebra

namespace CopointedEndofunctor.Coalgebra

variable {L : C ⥤ C} {ε : L ⟶ 𝟭 C} {J : Type u} [Category.{v} J]

/-- The forgetful functor from copointed coalgebras is faithful. -/
instance forget_faithful : (forget L ε).Faithful where
  map_injective h := Hom.ext h

/-- The forgetful functor from copointed coalgebras reflects isomorphisms. -/
instance forget_reflects_iso : (forget L ε).ReflectsIsomorphisms where
  reflects {_ _} f [IsIso f.f] :=
    ⟨⟨{ f := inv f.f
        comm := by
          rw [IsIso.eq_inv_comp f.f, ← Category.assoc, ← f.comm, Category.assoc]
          simp }, Hom.ext (IsIso.hom_inv_id f.f), Hom.ext (IsIso.inv_hom_id f.f)⟩⟩

namespace ForgetCreatesColimits

variable (D : J ⥤ Coalgebra L ε) (c : Cocone (D ⋙ forget L ε)) (t : IsColimit c)

/-- The natural transformation given by the copointed coalgebra structure maps. -/
@[simps]
def γ : D ⋙ forget L ε ⟶ D ⋙ forget L ε ⋙ L where
  app j := (D.obj j).str
  naturality _X _Y f := (D.map f).comm.symm

/-- The cocone on `L` applied to the colimit point, induced by the coalgebra structures. -/
@[simps! ι_app]
def newCocone : Cocone (D ⋙ forget L ε) where
  pt := L.obj c.pt
  ι := γ D ≫ whiskerRight c.ι L ≫ (Functor.constComp J _ L).hom

/-- The copointed coalgebra structure map induced on the colimit point. -/
def lambda : c.pt ⟶ L.obj c.pt :=
  t.desc (newCocone D c)

/-- The defining equation of the induced copointed coalgebra structure map. -/
@[reassoc]
theorem commuting (j : J) :
    c.ι.app j ≫ lambda D c t = (D.obj j).str ≫ L.map (c.ι.app j) :=
  (t.fac (newCocone D c) j).trans (newCocone_ι_app D c j)

/-- The copointed coalgebra structure on the colimit of the underlying diagram. -/
@[simps]
abbrev coconePoint : Coalgebra L ε where
  obj := c.pt
  str := lambda D c t
  counit := t.hom_ext fun j => by
    simp only [Category.comp_id]
    refine (commuting_assoc D c t j _).trans ?_
    refine (Category.assoc (D.obj j).str (L.map (c.ι.app j)) (ε.app c.pt)).trans ?_
    refine (congrArg (fun k => (D.obj j).str ≫ k) (ε.naturality (c.ι.app j))).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun k => k ≫ c.ι.app j) (D.obj j).counit).trans (Category.id_comp _))

/-- The colimit cocone lifted to copointed coalgebras. -/
@[simps]
abbrev liftedCocone : Cocone D where
  pt := coconePoint D c t
  ι :=
    { app := fun j =>
        { f := c.ι.app j
          comm := (commuting D c t j).symm }
      naturality := fun X Y f => by
        apply Hom.ext
        dsimp
        exact (c.w f).trans (Category.comp_id _).symm }

/-- The lifted cocone is colimiting. -/
@[simps]
def liftedCoconeIsColimit : IsColimit (liftedCocone D c t) where
  desc s :=
    { f := t.desc ((forget L ε).mapCocone s)
      comm := t.hom_ext fun j => by
        refine (commuting_assoc D c t j _).trans ?_
        refine (Category.assoc (D.obj j).str (L.map (c.ι.app j))
          (L.map (t.desc ((forget L ε).mapCocone s)))).trans ?_
        refine (congrArg (fun k => (D.obj j).str ≫ k) (L.map_comp _ _).symm).trans ?_
        refine (congrArg (fun k => (D.obj j).str ≫ L.map k)
          (t.fac ((forget L ε).mapCocone s) j)).trans ?_
        refine (s.ι.app j).comm.trans ?_
        refine (congrArg (fun k => k ≫ s.pt.str)
          (t.fac ((forget L ε).mapCocone s) j).symm).trans ?_
        exact Category.assoc _ _ _ }
  fac s j := by
    apply Hom.ext
    exact t.fac ((forget L ε).mapCocone s) j
  uniq s m J := by
    apply Hom.ext
    apply t.hom_ext
    intro j
    exact (congrArg Hom.f (J j)).trans (t.fac ((forget L ε).mapCocone s) j).symm

end ForgetCreatesColimits

/-- The forgetful functor from copointed coalgebras creates all colimits in the base. -/
noncomputable instance forgetCreatesColimits : CreatesColimitsOfSize.{v, u} (forget L ε) where
  CreatesColimitsOfShape :=
    { CreatesColimit := fun {D} =>
        createsColimitOfReflectsIso fun c t =>
          { liftedCocone := ForgetCreatesColimits.liftedCocone D c t
            validLift := Cocone.ext (Iso.refl c.pt) fun j => Category.comp_id (c.ι.app j)
            makesColimit := ForgetCreatesColimits.liftedCoconeIsColimit _ _ _ } }

end CopointedEndofunctor.Coalgebra

end CategoryTheory
