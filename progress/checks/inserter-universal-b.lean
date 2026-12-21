/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Inserter.Basic
public import Mathlib.CategoryTheory.Whiskering

/-!
# The universal property of inserters

For functors `F G : C ⥤ D`, an inserter cone on a category `X` consists of a functor
`H : X ⥤ C` and a natural transformation `H ⋙ F ⟶ H ⋙ G`. These cones form a category in
the expected way: a morphism is a natural transformation between the underlying functors which
is compatible with the two structural natural transformations.

The universal property of `Inserter F G` says that the category of such cones is equivalent to
the functor category `X ⥤ Inserter F G`. We construct both functors of this equivalence
explicitly. The forward functor is the canonical lift, while the inverse extracts a cone using
`Inserter.proj` and `Inserter.τ`. The unit and counit are also explicit, and their components
have identity underlying morphisms.
-/

@[expose] public section

namespace CategoryTheory.Inserter

open CategoryTheory _root_.CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D]

/-- The category of inserter cones on `X` for a parallel pair `F G : C ⥤ D`.

Its objects are pairs of a functor `H : X ⥤ C` and a natural transformation
`H ⋙ F ⟶ H ⋙ G`; its morphisms are compatible natural transformations. -/
abbrev Cone (F G : C ⥤ D) (X : Type*) [Category* X] :=
  Inserter ((whiskeringRight X C D).obj F) ((whiskeringRight X C D).obj G)

section Lift

variable {X : Type*} [Category* X] (F G : C ⥤ D)

/-- Lift an inserter cone to a functor valued in the inserter. -/
def lift (E : Cone F G X) : X ⥤ Inserter F G where
  obj x := { obj := E.obj.obj x, hom := E.hom.app x }
  map f := { hom := E.obj.map f, comm := E.hom.naturality f }
  map_id x := hom_ext (E.obj.map_id x)
  map_comp f g := hom_ext (E.obj.map_comp f g)

@[simp] lemma lift_obj_obj (E : Cone F G X) (x : X) :
    ((lift F G E).obj x).obj = E.obj.obj x :=
  rfl

@[simp] lemma lift_obj_hom (E : Cone F G X) (x : X) :
    ((lift F G E).obj x).hom = E.hom.app x :=
  rfl

@[simp] lemma lift_map_hom (E : Cone F G X) {x y : X} (f : x ⟶ y) :
    ((lift F G E).map f).hom = E.obj.map f :=
  rfl

/-- The cone carried by a functor valued in an inserter, extracted using the canonical
projection and structural natural transformation. -/
def toCone (E : X ⥤ Inserter F G) : Cone F G X where
  obj := E ⋙ proj F G
  hom := whiskerLeft E (τ F G)

@[simp] lemma toCone_obj (E : X ⥤ Inserter F G) :
    (toCone F G E).obj = E ⋙ proj F G :=
  rfl

@[simp] lemma toCone_hom_app (E : X ⥤ Inserter F G) (x : X) :
    (toCone F G E).hom.app x = (E.obj x).hom :=
  rfl

/-- Lifting is functorial in compatible natural transformations between cones. -/
def liftFunctor : Cone F G X ⥤ (X ⥤ Inserter F G) where
  obj := lift F G
  map α :=
    { app := fun x => { hom := α.hom.app x, comm := NatTrans.congr_app α.comm x }
      naturality X Y f := hom_ext (α.hom.naturality f) }
  map_id E := by
    ext x
    rfl
  map_comp α β := by
    ext x
    rfl

/-- Extraction of inserter cones is functorial. -/
def toConeFunctor : (X ⥤ Inserter F G) ⥤ Cone F G X where
  obj := toCone F G
  map α :=
    { hom := whiskerRight α (proj F G)
      comm := by
        ext x
        exact (α.app x).comm }
  map_id E := by
    apply hom_ext
    ext x
    rfl
  map_comp α β := by
    apply hom_ext
    ext x
    rfl

@[simp] lemma liftFunctor_obj (E : Cone F G X) :
    (liftFunctor F G).obj E = lift F G E :=
  rfl

@[simp] lemma liftFunctor_map_app_hom {E E' : Cone F G X} (α : E ⟶ E') (x : X) :
    (((liftFunctor F G).map α).app x).hom = α.hom.app x :=
  rfl

@[simp] lemma toConeFunctor_obj (E : X ⥤ Inserter F G) :
    (toConeFunctor F G).obj E = toCone F G E :=
  rfl

@[simp] lemma toConeFunctor_map_hom_app {E E' : X ⥤ Inserter F G} (α : E ⟶ E') (x : X) :
    (((toConeFunctor F G).map α).hom.app x) = (α.app x).hom :=
  rfl

end Lift

section Equivalence

variable {X : Type*} [Category* X] (F G : C ⥤ D)

/-- The isomorphism from a cone to the cone extracted from its lift. Its underlying natural
transformation is the identity at every object of `X`. -/
def unitApp (E : Cone F G X) : E ≅ toCone F G (lift F G E) :=
  mkIso
    (NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro x y f
      simp [toCone, lift]))
    (by
      ext x
      simp [toCone, lift, NatIso.ofComponents])

/-- The isomorphism from the lift of the extracted cone to the original functor. Its component
at every object of `X` is an inserter isomorphism with identity underlying morphism. -/
def counitApp (E : X ⥤ Inserter F G) : lift F G (toCone F G E) ≅ E :=
  NatIso.ofComponents
    (fun x => mkIso (Iso.refl (E.obj x).obj) (by simp [toCone, lift]))
    (by
      intro x y f
      apply hom_ext
      simp [toCone, lift, mkIso])

/-- The unit of the universal-property equivalence of an inserter. -/
def unitIso : 𝟭 (Cone F G X) ≅ liftFunctor F G ⋙ toConeFunctor F G :=
  NatIso.ofComponents (unitApp F G) (by
    intro E E' α
    apply hom_ext
    ext x
    simp [unitApp, liftFunctor, toConeFunctor, NatIso.ofComponents, mkIso])

/-- The counit of the universal-property equivalence of an inserter. -/
def counitIso : toConeFunctor F G ⋙ liftFunctor F G ≅ 𝟭 (X ⥤ Inserter F G) :=
  NatIso.ofComponents (counitApp F G) (by
    intro E E' α
    ext x
    simp [counitApp, liftFunctor, toConeFunctor, NatIso.ofComponents, mkIso])

/-- The universal property of an inserter: cones on `X` are equivalent to functors from `X`
to the inserter. The inverse is given explicitly by `proj` and `τ`. -/
def universalProperty : Cone F G X ≌ (X ⥤ Inserter F G) where
  functor := liftFunctor F G
  inverse := toConeFunctor F G
  unitIso := unitIso F G
  counitIso := counitIso F G
  functor_unitIso_comp E := by
    ext x
    simp [unitIso, counitIso, unitApp, counitApp, liftFunctor, toConeFunctor,
      NatIso.ofComponents, mkIso]

end Equivalence

end CategoryTheory.Inserter
