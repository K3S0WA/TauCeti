/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.Algebraic
public import TauCeti.CategoryTheory.Endofunctor.Pointed
public import TauCeti.CategoryTheory.MorphismProperty.Realization
public import Mathlib.CategoryTheory.Monad.Algebra

/-!
# Coalgebras and their lifting operations for an algebraic weak factorization system

Coalgebra arrows are full coalgebras for the first-factor comonad, indexed by their exact source
and target. Compatible squares are commutative squares whose vertical sides are coalgebra
morphisms. The identity operation and the GKR two-step composite lifting operation are constructed
from canonical structured lifts against free second-factor algebras.
-/

public section

namespace CategoryTheory.MorphismProperty.AlgebraicWFS

open CategoryTheory
open FunctorialFactorizationData

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  (A : AlgebraicWFS L R)


/-- Forget the associativity equation of a monad algebra. -/
@[expose]
def toPointedAlgebra (a : A.toMonad.Algebra) :
    PointedEndofunctor.Algebra A.rFun A.point where
  obj := a.A
  str := a.a
  unit := a.unit

/-- The canonical cofree coalgebra on an arrow, regarded as data on its first factor. -/
@[expose]
def firstFactorCoalgebra (f : Arrow C) : A.toComonad.Coalgebra :=
  A.toComonad.cofree.obj f

/-- The canonical free algebra on an arrow, regarded as data on its second factor. -/
@[expose]
def secondFactorAlgebra (f : Arrow C) : A.toMonad.Algebra :=
  A.toMonad.free.obj f

@[simp]
lemma secondFactorAlgebra_A (f : Arrow C) :
    (secondFactorAlgebra A f).A = A.fact.rFun.obj f := rfl

@[simp]
lemma secondFactorAlgebra_A_hom (f : Arrow C) :
    (secondFactorAlgebra A f).A.hom = A.fact.p.app f := rfl

/-- A full first-factor coalgebra on a morphism with prescribed source and target. -/
structure CoalgebraArrow (X Y : C) where
  /-- The ordinary underlying morphism. -/
  hom : X ⟶ Y
  /-- The coalgebra structure on the exact arrow determined by `hom`. -/
  str : Arrow.mk hom ⟶ A.fact.lFun.obj (Arrow.mk hom)
  /-- The counit equation. -/
  counit : str ≫ A.fact.copoint.app (Arrow.mk hom) = 𝟙 _
  /-- The coassociativity equation, in the orientation of `Comonad.Coalgebra`. -/
  coassoc : str ≫ A.δ.app (Arrow.mk hom) = str ≫ A.fact.lFun.map str

namespace CoalgebraArrow

variable {X Y Z W : C}

/-- The exact arrow underlying an indexed coalgebra. -/
abbrev arrow (f : CoalgebraArrow A X Y) : Arrow C := Arrow.mk f.hom

/-- The indexed coalgebra as an Eilenberg--Moore coalgebra. -/
@[expose]
def toCoalgebra (f : CoalgebraArrow A X Y) : A.toComonad.Coalgebra where
  A := f.arrow
  a := f.str
  counit := f.counit
  coassoc := f.coassoc

@[simp] lemma toCoalgebra_A (f : CoalgebraArrow A X Y) : f.toCoalgebra.A = f.arrow := rfl
@[simp] lemma toCoalgebra_A_left (f : CoalgebraArrow A X Y) : f.toCoalgebra.A.left = X := rfl
@[simp] lemma toCoalgebra_A_right (f : CoalgebraArrow A X Y) : f.toCoalgebra.A.right = Y := rfl
@[simp] lemma toCoalgebra_A_hom (f : CoalgebraArrow A X Y) : f.toCoalgebra.A.hom = f.hom := rfl
@[simp] lemma toCoalgebra_a (f : CoalgebraArrow A X Y) : f.toCoalgebra.a = f.str := rfl

/-- Forget coassociativity, retaining the exact underlying arrow. -/
@[expose]
def toCopointedCoalgebra (f : CoalgebraArrow A X Y) :
    CopointedEndofunctor.Coalgebra A.fact.lFun A.fact.copoint where
  obj := f.arrow
  str := f.str
  counit := f.counit

@[simp] lemma toCopointedCoalgebra_obj (f : CoalgebraArrow A X Y) :
    f.toCopointedCoalgebra.obj = f.arrow := rfl
@[simp] lemma toCopointedCoalgebra_str (f : CoalgebraArrow A X Y) :
    f.toCopointedCoalgebra.str = f.str := rfl

/-- The left component of a first-factor coalgebra structure is the identity. -/
lemma str_left (f : CoalgebraArrow A X Y) : f.str.left = 𝟙 X :=
  CopointedEndofunctor.Coalgebra.str_left f.toCopointedCoalgebra

/-- The right component is a section of the second factor. -/
lemma str_right_copoint (f : CoalgebraArrow A X Y) :
    f.str.right ≫ A.p.app f.arrow = 𝟙 Y :=
  CopointedEndofunctor.Coalgebra.str_right_copoint f.toCopointedCoalgebra

/-- The right component splits the first-factor square. -/
lemma hom_str_right (f : CoalgebraArrow A X Y) :
    f.hom ≫ f.str.right = A.i.app f.arrow :=
  CopointedEndofunctor.Coalgebra.hom_str_right f.toCopointedCoalgebra

/-- The section underlying a first-factor coalgebra, with its exact computed endpoints. -/
abbrev sectionMap (f : CoalgebraArrow A X Y) : Y ⟶ A.fact.Z.obj f.arrow := f.str.right

@[simp] lemma sectionMap_eq_str_right (f : CoalgebraArrow A X Y) : f.sectionMap = f.str.right := rfl

/-- A compatible square between two indexed coalgebras. -/
structure Hom (f : CoalgebraArrow A X Y) (g : CoalgebraArrow A Z W) where
  /-- The top component of the underlying square. -/
  left : X ⟶ Z
  /-- The bottom component of the underlying square. -/
  right : Y ⟶ W
  /-- The underlying square commutes. -/
  w : f.hom ≫ right = left ≫ g.hom
  /-- The square is a morphism of comonad coalgebras. -/
  h : f.str ≫ A.fact.lFun.map (Arrow.homMk (f := f.arrow) (g := g.arrow) left right w.symm) =
    Arrow.homMk (f := f.arrow) (g := g.arrow) left right w.symm ≫ g.str

/-- The underlying arrow morphism of a compatible square. -/
abbrev Hom.arrowHom {f : CoalgebraArrow A X Y} {g : CoalgebraArrow A Z W}
    (φ : Hom A f g) : f.arrow ⟶ g.arrow := Arrow.homMk φ.left φ.right φ.w.symm

@[simp] lemma Hom.arrowHom_left {f : CoalgebraArrow A X Y} {g : CoalgebraArrow A Z W}
    (φ : Hom A f g) : φ.arrowHom.left = φ.left := rfl
@[simp] lemma Hom.arrowHom_right {f : CoalgebraArrow A X Y} {g : CoalgebraArrow A Z W}
    (φ : Hom A f g) : φ.arrowHom.right = φ.right := rfl

/-- A compatible square as an Eilenberg--Moore coalgebra morphism. -/
@[expose]
def Hom.toCoalgebraHom {f : CoalgebraArrow A X Y} {g : CoalgebraArrow A Z W}
    (φ : Hom A f g) : f.toCoalgebra ⟶ g.toCoalgebra where
  f := φ.arrowHom
  h := φ.h

/-- The retraction underlying a monad algebra, with its exact computed endpoints. -/
abbrev algebraRetractionMap (b : A.toMonad.Algebra) : A.fact.Z.obj b.A ⟶ b.A.left := b.a.left

/-- The left lifting operation determined by a full coalgebra. -/
@[expose]
def liftMap (f : CoalgebraArrow A X Y) (b : A.toMonad.Algebra)
    (φ : f.arrow ⟶ b.A) : Y ⟶ b.A.left :=
  f.sectionMap ≫ A.fact.Z.map φ ≫ algebraRetractionMap A b

@[simp] lemma liftMap_eq (f : CoalgebraArrow A X Y) (b : A.toMonad.Algebra)
    (φ : f.arrow ⟶ b.A) :
    liftMap A f b φ = f.sectionMap ≫ A.fact.Z.map φ ≫ algebraRetractionMap A b := rfl

lemma liftMap_fac_left (f : CoalgebraArrow A X Y) (b : A.toMonad.Algebra)
    (φ : f.arrow ⟶ b.A) : f.hom ≫ liftMap A f b φ = φ.left :=
  A.fact.structuredLiftMap_fac_left f.toCopointedCoalgebra (A.toPointedAlgebra b) φ

lemma liftMap_fac_right (f : CoalgebraArrow A X Y) (b : A.toMonad.Algebra)
    (φ : f.arrow ⟶ b.A) : liftMap A f b φ ≫ b.A.hom = φ.right :=
  A.fact.structuredLiftMap_fac_right f.toCopointedCoalgebra (A.toPointedAlgebra b) φ

/-- Structured lifts are natural in morphisms of monad algebras. -/
lemma liftMap_naturality_algebra (f : CoalgebraArrow A X Y) {b b' : A.toMonad.Algebra}
    (k : b ⟶ b') (φ : f.arrow ⟶ b.A) :
    liftMap A f b φ ≫ k.f.left = liftMap A f b' (φ ≫ k.f) := by
  have hk := congrArg Arrow.Hom.left k.h
  -- The left component is the needed retraction naturality.
  change A.fact.Z.map k.f ≫ algebraRetractionMap A b' =
    algebraRetractionMap A b ≫ k.f.left at hk
  dsimp only [liftMap, arrow]
  simp only [Category.assoc]
  rw [← hk]
  rw [A.fact.Z.map_comp]
  simp only [Category.assoc]

/-- Structured lifts are natural in morphisms of comonad coalgebras. -/
lemma liftMap_naturality_coalgebra {f : CoalgebraArrow A X Y} {g : CoalgebraArrow A Z W}
    (k : Hom A f g) (b : A.toMonad.Algebra) (φ : g.arrow ⟶ b.A) :
    liftMap A f b (k.arrowHom ≫ φ) = k.right ≫ liftMap A g b φ := by
  have hk := congrArg Arrow.Hom.right k.h
  -- The right component commutes with the two sections.
  change f.sectionMap ≫ A.fact.Z.map k.arrowHom = k.right ≫ g.sectionMap at hk
  dsimp only [Hom.arrowHom] at hk
  dsimp only [liftMap, arrow, Hom.arrowHom]
  rw [A.fact.Z.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hk]

/-- The canonical arrow to the free algebra on the second factor. -/
abbrev freeSquare (f : CoalgebraArrow A X Y) :
    f.arrow ⟶ (A.secondFactorAlgebra f.arrow).A := A.point.app f.arrow

@[simp] lemma freeSquare_left (f : CoalgebraArrow A X Y) :
    f.freeSquare.left = A.i.app f.arrow := rfl
@[simp] lemma freeSquare_right (f : CoalgebraArrow A X Y) : f.freeSquare.right = 𝟙 Y := rfl

/-- Evaluating at the free algebra recovers the coalgebra section. -/
lemma liftMap_freeSquare (f : CoalgebraArrow A X Y) :
    liftMap A f (A.secondFactorAlgebra f.arrow) f.freeSquare = f.sectionMap := by
  have h := congrArg Arrow.Hom.left (A.right_unit f.arrow)
  -- This is exactly `(R.map η_f).left ≫ μ_f.left = 1`.
  change A.fact.Z.map (A.point.app (Arrow.mk f.hom)) ≫
    (A.μ.app (Arrow.mk f.hom)).left = 𝟙 _ at h
  change f.sectionMap ≫ A.fact.Z.map (A.point.app (Arrow.mk f.hom)) ≫
    (A.μ.app (Arrow.mk f.hom)).left = f.sectionMap
  exact (congrArg (fun t ↦ f.sectionMap ≫ t) h).trans (Category.comp_id f.sectionMap)

end CoalgebraArrow

/-- The first component of comultiplication is the identity. -/
lemma comultiplication_app_left (f : Arrow C) : (A.δ.app f).left = 𝟙 f.left := by
  have h := congrArg Arrow.Hom.left (A.left_counit f)
  change (A.δ.app f).left ≫ 𝟙 f.left = 𝟙 f.left at h
  exact (Category.comp_id _).symm.trans h

/-- The middle component of comultiplication, with exact computed endpoints. -/
abbrev comultiplicationRight (f : Arrow C) : A.fact.Z.obj f ⟶ A.fact.Z.obj (A.fact.lFun.obj f) :=
  (A.δ.app f).right

/-- The middle component of multiplication, with exact computed endpoints. -/
abbrev multiplicationLeft (f : Arrow C) : A.fact.Z.obj (A.fact.rFun.obj f) ⟶ A.fact.Z.obj f :=
  (A.μ.app f).left

/-- The counit square, typed against the underlying first-factor functor. -/
abbrev copointArrow (f : Arrow C) : A.fact.lFun.obj f ⟶ f := A.fact.copoint.app f

/-- The unit square, typed against the underlying second-factor functor. -/
abbrev pointArrow (f : Arrow C) : f ⟶ A.fact.rFun.obj f := A.point.app f

/-- The arrow-level structure of a monad algebra, with its exact computed endpoints. -/
abbrev monadAlgebraStructure (b : A.toMonad.Algebra) : A.fact.rFun.obj b.A ⟶ b.A := b.a

lemma monadAlgebra_unit (b : A.toMonad.Algebra) :
    pointArrow A b.A ≫ monadAlgebraStructure A b = 𝟙 b.A := b.unit

lemma monadAlgebra_assoc (b : A.toMonad.Algebra) :
    A.μ.app b.A ≫ monadAlgebraStructure A b =
      A.fact.rFun.map (monadAlgebraStructure A b) ≫ monadAlgebraStructure A b := b.assoc

/-- A natural algebra lifting operation on an exact arrow. -/
structure LiftOperation (f : Arrow C) where
  /-- The chosen diagonal against every monad algebra and square. -/
  lift : (b : A.toMonad.Algebra) → (f ⟶ b.A) → (f.right ⟶ b.A.left)
  /-- The left triangle of each chosen diagonal. -/
  fac_left (b : A.toMonad.Algebra) (φ : f ⟶ b.A) : f.hom ≫ lift b φ = φ.left
  /-- The right triangle of each chosen diagonal. -/
  fac_right (b : A.toMonad.Algebra) (φ : f ⟶ b.A) : lift b φ ≫ b.A.hom = φ.right
  /-- Naturality in morphisms of monad algebras. -/
  naturality {b b' : A.toMonad.Algebra} (k : b ⟶ b') (φ : f ⟶ b.A) :
    lift b φ ≫ k.f.left = lift b' (φ ≫ k.f)

namespace LiftOperation

variable {f : Arrow C}

/-- The canonical second-factor algebra, with the factorization's exact carrier. -/
abbrev freeAlgebra (f : Arrow C) : A.toMonad.Algebra where
  A := A.fact.rFun.obj f
  a := A.μ.app f
  unit := A.left_unit f
  assoc := (A.assoc f).symm

/-- The free-algebra morphism induced by a square. -/
@[expose]
def freeHom (f : Arrow C) (b : A.toMonad.Algebra) (φ : f ⟶ b.A) : freeAlgebra A f ⟶ b where
  f := A.fact.rFun.map φ ≫ monadAlgebraStructure A b
  h := by
    change A.fact.rFun.map (A.fact.rFun.map φ ≫ monadAlgebraStructure A b) ≫
      monadAlgebraStructure A b = A.μ.app f ≫ A.fact.rFun.map φ ≫ monadAlgebraStructure A b
    rw [Functor.map_comp]
    calc
      (A.fact.rFun.map (A.fact.rFun.map φ) ≫
          A.fact.rFun.map (monadAlgebraStructure A b)) ≫ monadAlgebraStructure A b =
          A.fact.rFun.map (A.fact.rFun.map φ) ≫
            (A.fact.rFun.map (monadAlgebraStructure A b) ≫ monadAlgebraStructure A b) :=
        Category.assoc _ _ _
      _ = A.fact.rFun.map (A.fact.rFun.map φ) ≫
          (A.μ.app b.A ≫ monadAlgebraStructure A b) :=
        congrArg (fun t ↦ A.fact.rFun.map (A.fact.rFun.map φ) ≫ t)
          (monadAlgebra_assoc A b).symm
      _ = (A.fact.rFun.map (A.fact.rFun.map φ) ≫ A.μ.app b.A) ≫
          monadAlgebraStructure A b := (Category.assoc _ _ _).symm
      _ = (A.μ.app f ≫ A.fact.rFun.map φ) ≫ monadAlgebraStructure A b :=
        congrArg (fun t ↦ t ≫ monadAlgebraStructure A b) (A.μ.naturality φ)
      _ = A.μ.app f ≫ A.fact.rFun.map φ ≫ monadAlgebraStructure A b :=
        Category.assoc _ _ _

lemma freeHom_f (f : Arrow C) (b : A.toMonad.Algebra) (φ : f ⟶ b.A) :
    (freeHom A f b φ).f = A.fact.rFun.map φ ≫ monadAlgebraStructure A b := rfl

lemma freeHom_f_left (f : Arrow C) (b : A.toMonad.Algebra) (φ : f ⟶ b.A) :
    (freeHom A f b φ).f.left = A.fact.Z.map φ ≫ CoalgebraArrow.algebraRetractionMap A b := rfl

lemma point_comp_freeHom (f : Arrow C) (b : A.toMonad.Algebra) (φ : f ⟶ b.A) :
    pointArrow A f ≫ (freeHom A f b φ).f = φ := by
  change pointArrow A f ≫ A.fact.rFun.map φ ≫ monadAlgebraStructure A b = φ
  rw [← A.point.naturality_assoc, monadAlgebra_unit]
  simp

/-- The section recovered by evaluation at the free algebra on `R f`. -/
abbrev sectionMap (o : LiftOperation A f) : f.right ⟶ A.fact.Z.obj f :=
  o.lift (freeAlgebra A f) (pointArrow A f)

lemma sectionMap_fac_left (o : LiftOperation A f) : f.hom ≫ o.sectionMap = A.fact.i.app f :=
  o.fac_left (freeAlgebra A f) (pointArrow A f)

lemma sectionMap_fac_right (o : LiftOperation A f) :
    o.sectionMap ≫ A.fact.p.app f = 𝟙 f.right :=
  o.fac_right (freeAlgebra A f) (pointArrow A f)

/-- The recovered copointed coalgebra structure. -/
abbrev str (o : LiftOperation A f) : f ⟶ A.fact.lFun.obj f :=
  Arrow.homMk (𝟙 f.left) o.sectionMap (by simpa using o.sectionMap_fac_left.symm)

/-- Naturality at the free-algebra unit expands every lift into the recovered section formula. -/
lemma lift_eq_sectionMap (o : LiftOperation A f) (b : A.toMonad.Algebra) (φ : f ⟶ b.A) :
    o.lift b φ = o.sectionMap ≫ A.fact.Z.map φ ≫ CoalgebraArrow.algebraRetractionMap A b := by
  calc
    o.lift b φ = o.lift b (pointArrow A f ≫ (freeHom A f b φ).f) :=
      congrArg (o.lift b) (point_comp_freeHom A f b φ).symm
    _ = o.lift (freeAlgebra A f) (pointArrow A f) ≫ (freeHom A f b φ).f.left :=
      (o.naturality (freeHom A f b φ) (pointArrow A f)).symm
    _ = o.sectionMap ≫ A.fact.Z.map φ ≫ CoalgebraArrow.algebraRetractionMap A b := by
      rw [freeHom_f_left]
      rfl

/-- The square against `R (L f)` occurring in the self-coherence equation. -/
@[expose]
def coherentSquare (o : LiftOperation A f) : f ⟶ (freeAlgebra A (A.fact.lFun.obj f)).A :=
  Arrow.homMk (A.fact.i.app f ≫ comultiplicationRight A f) o.sectionMap (by
    have h := congrArg Arrow.Hom.right (A.left_counit f)
    change comultiplicationRight A f ≫ A.fact.p.app (A.fact.lFun.obj f) =
      𝟙 (Arrow.rightFunc.obj (A.fact.lFun.obj f)) at h
    change (A.fact.i.app f ≫ comultiplicationRight A f) ≫
      A.fact.p.app (A.fact.lFun.obj f) = f.hom ≫ o.sectionMap
    rw [Category.assoc, h]
    exact (Category.comp_id _).trans o.sectionMap_fac_left.symm)

@[simp] lemma coherentSquare_left (o : LiftOperation A f) :
    o.coherentSquare.left = A.fact.i.app f ≫ comultiplicationRight A f := rfl

@[simp] lemma coherentSquare_right (o : LiftOperation A f) :
    o.coherentSquare.right = o.sectionMap := rfl

/-- Self-coherence of a natural lifting operation: the dual of BG (2.9) at the unit square. -/
def CoherentSelf (o : LiftOperation A f) : Prop :=
  o.sectionMap ≫ comultiplicationRight A f =
    o.lift (freeAlgebra A (A.fact.lFun.obj f)) o.coherentSquare

/-- The recovered structure followed by the unit at `L f` is the coherence square. -/
lemma coherentSquare_eq_str_comp_point (o : LiftOperation A f) :
    o.coherentSquare = o.str ≫ pointArrow A (A.fact.lFun.obj f) := by
  apply Arrow.hom_ext
  · have h := congrArg Arrow.Hom.left (A.Δ_point f)
    change A.fact.i.app f ≫ (A.Δ.app f).left = A.fact.i.app (A.fact.lFun.obj f) at h
    rw [A.Δ_left] at h
    exact h.trans (Category.id_comp _).symm
  · change o.sectionMap = o.sectionMap ≫ 𝟙 (A.fact.Z.obj f)
    exact (Category.comp_id o.sectionMap).symm

/-- Two counit triangles packaged as a copointed coalgebra. -/
@[expose]
def toCopointedCoalgebra (o : LiftOperation A f) :
    CopointedEndofunctor.Coalgebra A.fact.lFun A.fact.copoint where
  obj := f
  str := o.str
  counit := by
    apply Arrow.hom_ext
    · change 𝟙 f.left ≫ 𝟙 f.left = 𝟙 f.left
      exact Category.id_comp _
    · exact o.sectionMap_fac_right

/-- Self-coherence supplies precisely the missing full coalgebra law. -/
@[expose]
def toCoalgebra (o : LiftOperation A f) (h : o.CoherentSelf) : A.toComonad.Coalgebra where
  A := f
  a := o.str
  counit := o.toCopointedCoalgebra.counit
  coassoc := by
    apply Arrow.hom_ext
    · have hδ := A.comultiplication_app_left f
      have hs := CopointedEndofunctor.Coalgebra.str_left o.toCopointedCoalgebra
      change o.str.left = 𝟙 f.left at hs
      change o.str.left ≫ (A.δ.app f).left = o.str.left ≫ o.str.left
      rw [hδ, hs]
      rfl
    · change o.sectionMap ≫ comultiplicationRight A f = o.sectionMap ≫ A.fact.Z.map o.str
      rw [h, lift_eq_sectionMap]
      change o.sectionMap ≫ A.fact.Z.map o.coherentSquare ≫
        multiplicationLeft A (A.fact.lFun.obj f) = o.sectionMap ≫ A.fact.Z.map o.str
      rw [o.coherentSquare_eq_str_comp_point, A.fact.Z.map_comp]
      have hu := congrArg Arrow.Hom.left (A.right_unit (A.fact.lFun.obj f))
      change A.fact.Z.map (pointArrow A (A.fact.lFun.obj f)) ≫
        multiplicationLeft A (A.fact.lFun.obj f) = 𝟙 _ at hu
      simp only [Category.assoc]
      rw [hu, Category.comp_id]

/-- The operation associated to a full indexed coalgebra. -/
@[expose]
def ofCoalgebraArrow {X Y : C} (c : CoalgebraArrow A X Y) : LiftOperation A c.arrow where
  lift := CoalgebraArrow.liftMap A c
  fac_left := CoalgebraArrow.liftMap_fac_left A c
  fac_right := CoalgebraArrow.liftMap_fac_right A c
  naturality := CoalgebraArrow.liftMap_naturality_algebra A c

/-- The canonical lift computes by postcomposing the coalgebra section with the algebra map. -/
@[simp] lemma ofCoalgebraArrow_lift {X Y : C} (c : CoalgebraArrow A X Y)
    (b : A.toMonad.Algebra) (φ : c.arrow ⟶ b.A) :
    (ofCoalgebraArrow A c).lift b φ = c.sectionMap ≫ A.fact.Z.map φ ≫
      CoalgebraArrow.algebraRetractionMap A b := rfl

@[simp] lemma ofCoalgebraArrow_sectionMap {X Y : C} (c : CoalgebraArrow A X Y) :
    (ofCoalgebraArrow A c).sectionMap = c.sectionMap := by
  change CoalgebraArrow.liftMap A c (freeAlgebra A c.arrow) (pointArrow A c.arrow) = c.sectionMap
  exact CoalgebraArrow.liftMap_freeSquare A c

/-- Every full coalgebra satisfies self-coherence for its canonical lifting operation. -/
lemma coherentSelf_ofCoalgebraArrow {X Y : C} (c : CoalgebraArrow A X Y) :
    (ofCoalgebraArrow A c).CoherentSelf := by
  have hs : (ofCoalgebraArrow A c).str = c.str := by
    apply Arrow.hom_ext
    · exact (CoalgebraArrow.str_left A c).symm
    · exact ofCoalgebraArrow_sectionMap A c
  have hc := congrArg Arrow.Hom.right c.coassoc
  change c.sectionMap ≫ comultiplicationRight A c.arrow =
    c.sectionMap ≫ A.fact.Z.map c.str at hc
  unfold CoherentSelf
  rw [ofCoalgebraArrow_sectionMap]
  change c.sectionMap ≫ comultiplicationRight A c.arrow =
    c.sectionMap ≫ A.fact.Z.map (ofCoalgebraArrow A c).coherentSquare ≫
      multiplicationLeft A (A.fact.lFun.obj c.arrow)
  rw [(ofCoalgebraArrow A c).coherentSquare_eq_str_comp_point, hs, A.fact.Z.map_comp]
  have hu := congrArg Arrow.Hom.left (A.right_unit (A.fact.lFun.obj c.arrow))
  change A.fact.Z.map (pointArrow A (A.fact.lFun.obj c.arrow)) ≫
    multiplicationLeft A (A.fact.lFun.obj c.arrow) = 𝟙 _ at hu
  simp only [Category.assoc]
  rw [hu, Category.comp_id]
  exact hc

/-- The identity lifting operation, choosing the top map of the given square. -/
@[expose]
def identity (X : C) : LiftOperation A (Arrow.mk (𝟙 X)) where
  lift _ φ := φ.left
  fac_left _ _ := Category.id_comp _
  fac_right _ φ := by simp
  naturality _ _ := rfl

/-- The identity operation satisfies self-coherence by computing both sides to the same map. -/
lemma coherentSelf_identity (X : C) : (identity A X).CoherentSelf := by
  change A.fact.i.app (Arrow.mk (𝟙 X)) ≫ comultiplicationRight A (Arrow.mk (𝟙 X)) =
    A.fact.i.app (Arrow.mk (𝟙 X)) ≫ comultiplicationRight A (Arrow.mk (𝟙 X))
  rfl

end LiftOperation

namespace CoalgebraArrow

/-- Package a self-coherent operation on an exactly indexed arrow as a full indexed coalgebra. -/
@[expose]
def ofLiftOperation {X Y : C} {hom : X ⟶ Y} (o : LiftOperation A (Arrow.mk hom))
    (h : o.CoherentSelf) : CoalgebraArrow A X Y where
  hom := hom
  str := o.str
  counit := o.toCopointedCoalgebra.counit
  coassoc := (LiftOperation.toCoalgebra A o h).coassoc

@[simp] lemma ofLiftOperation_hom {X Y : C} {hom : X ⟶ Y}
    (o : LiftOperation A (Arrow.mk hom)) (h : o.CoherentSelf) :
    (ofLiftOperation A o h).hom = hom := rfl

@[simp] lemma ofLiftOperation_str {X Y : C} {hom : X ⟶ Y}
    (o : LiftOperation A (Arrow.mk hom)) (h : o.CoherentSelf) :
    (ofLiftOperation A o h).str = o.str := rfl

/-- The canonical full coalgebra on an identity morphism. -/
@[expose]
def identityCoalgebra (X : C) : CoalgebraArrow A X X :=
  ofLiftOperation A (LiftOperation.identity A X) (LiftOperation.coherentSelf_identity A X)

@[simp] lemma identityCoalgebra_hom (X : C) : (identityCoalgebra A X).hom = 𝟙 X := rfl

@[simp] lemma identityCoalgebra_sectionMap (X : C) :
    (identityCoalgebra A X).sectionMap = A.fact.i.app (Arrow.mk (𝟙 X)) := rfl

/-- The identity compatible square on an indexed coalgebra. -/
@[expose]
def homId (f : CoalgebraArrow A X Y) : Hom A f f where
  left := 𝟙 X
  right := 𝟙 Y
  w := by simp
  h := by
    change f.str ≫ A.fact.lFun.map (𝟙 f.arrow) = 𝟙 f.arrow ≫ f.str
    simp

/-- The canonical full coalgebra on an exact first factor. -/
abbrev firstFactorCoalgebra (f : Arrow C) : CoalgebraArrow A f.left (A.fact.Z.obj f) where
  hom := A.fact.i.app f
  str := (AlgebraicWFS.firstFactorCoalgebra A f).a
  counit := (AlgebraicWFS.firstFactorCoalgebra A f).counit
  coassoc := (AlgebraicWFS.firstFactorCoalgebra A f).coassoc

@[simp] lemma firstFactorCoalgebra_hom (f : Arrow C) :
    (firstFactorCoalgebra A f).hom = A.fact.i.app f := rfl

@[simp] lemma firstFactorCoalgebra_sectionMap (f : Arrow C) :
    (firstFactorCoalgebra A f).sectionMap = comultiplicationRight A f := rfl

/-- The first square in the GKR two-step lift for a composite. -/
@[expose]
def compFirstSquare {X Y Z : C} (f : CoalgebraArrow A X Y) (g : CoalgebraArrow A Y Z)
    (b : A.toMonad.Algebra) (φ : Arrow.mk (f.hom ≫ g.hom) ⟶ b.A) : f.arrow ⟶ b.A :=
  Arrow.homMk φ.left (g.hom ≫ φ.right) (φ.w.trans (Category.assoc _ _ _))

@[simp] lemma compFirstSquare_left {X Y Z : C} (f : CoalgebraArrow A X Y)
    (g : CoalgebraArrow A Y Z) (b : A.toMonad.Algebra)
    (φ : Arrow.mk (f.hom ≫ g.hom) ⟶ b.A) :
    (compFirstSquare A f g b φ).left = φ.left := rfl

@[simp] lemma compFirstSquare_right {X Y Z : C} (f : CoalgebraArrow A X Y)
    (g : CoalgebraArrow A Y Z) (b : A.toMonad.Algebra)
    (φ : Arrow.mk (f.hom ≫ g.hom) ⟶ b.A) :
    (compFirstSquare A f g b φ).right = g.hom ≫ φ.right := rfl

/-- After filling the first composite square, this is the square for the second coalgebra. -/
@[expose]
def compSecondSquare {X Y Z : C} (f : CoalgebraArrow A X Y) (g : CoalgebraArrow A Y Z)
    (b : A.toMonad.Algebra) (φ : Arrow.mk (f.hom ≫ g.hom) ⟶ b.A) : g.arrow ⟶ b.A :=
  Arrow.homMk ((LiftOperation.ofCoalgebraArrow A f).lift b (compFirstSquare A f g b φ)) φ.right
    ((LiftOperation.ofCoalgebraArrow A f).fac_right b (compFirstSquare A f g b φ))

@[simp] lemma compSecondSquare_left {X Y Z : C} (f : CoalgebraArrow A X Y)
    (g : CoalgebraArrow A Y Z) (b : A.toMonad.Algebra)
    (φ : Arrow.mk (f.hom ≫ g.hom) ⟶ b.A) :
    (compSecondSquare A f g b φ).left =
      (LiftOperation.ofCoalgebraArrow A f).lift b (compFirstSquare A f g b φ) := rfl

@[simp] lemma compSecondSquare_right {X Y Z : C} (f : CoalgebraArrow A X Y)
    (g : CoalgebraArrow A Y Z) (b : A.toMonad.Algebra)
    (φ : Arrow.mk (f.hom ≫ g.hom) ⟶ b.A) :
    (compSecondSquare A f g b φ).right = φ.right := rfl

lemma compFirstSquare_naturality {X Y Z : C} (f : CoalgebraArrow A X Y)
    (g : CoalgebraArrow A Y Z) {b b' : A.toMonad.Algebra} (k : b ⟶ b')
    (φ : Arrow.mk (f.hom ≫ g.hom) ⟶ b.A) :
    compFirstSquare A f g b' (φ ≫ k.f) = compFirstSquare A f g b φ ≫ k.f := by
  apply Arrow.hom_ext
  · rfl
  · exact (Category.assoc _ _ _).symm

lemma compFirstLift_naturality {X Y Z : C} (f : CoalgebraArrow A X Y)
    (g : CoalgebraArrow A Y Z) {b b' : A.toMonad.Algebra} (k : b ⟶ b')
    (φ : Arrow.mk (f.hom ≫ g.hom) ⟶ b.A) :
    (LiftOperation.ofCoalgebraArrow A f).lift b (compFirstSquare A f g b φ) ≫ k.f.left =
      (LiftOperation.ofCoalgebraArrow A f).lift b' (compFirstSquare A f g b' (φ ≫ k.f)) := by
  calc
    _ = (LiftOperation.ofCoalgebraArrow A f).lift b'
        (compFirstSquare A f g b φ ≫ k.f) :=
      (LiftOperation.ofCoalgebraArrow A f).naturality k (compFirstSquare A f g b φ)
    _ = _ := congrArg ((LiftOperation.ofCoalgebraArrow A f).lift b')
      (compFirstSquare_naturality A f g k φ).symm

lemma compSecondSquare_naturality {X Y Z : C} (f : CoalgebraArrow A X Y)
    (g : CoalgebraArrow A Y Z) {b b' : A.toMonad.Algebra} (k : b ⟶ b')
    (φ : Arrow.mk (f.hom ≫ g.hom) ⟶ b.A) :
    compSecondSquare A f g b' (φ ≫ k.f) = compSecondSquare A f g b φ ≫ k.f := by
  apply Arrow.hom_ext
  · exact (compFirstLift_naturality A f g k φ).symm
  · rfl

/-- The GKR composite of the canonical lifting operations of two full coalgebras. -/
@[expose]
def compOperation {X Y Z : C} (f : CoalgebraArrow A X Y) (g : CoalgebraArrow A Y Z) :
    LiftOperation A (Arrow.mk (f.hom ≫ g.hom)) where
  lift b φ := (LiftOperation.ofCoalgebraArrow A g).lift b (compSecondSquare A f g b φ)
  fac_left b φ := by
    change (f.hom ≫ g.hom) ≫ (LiftOperation.ofCoalgebraArrow A g).lift b
      (compSecondSquare A f g b φ) = φ.left
    calc
      (f.hom ≫ g.hom) ≫ (LiftOperation.ofCoalgebraArrow A g).lift b
          (compSecondSquare A f g b φ) =
          f.hom ≫ (g.hom ≫ (LiftOperation.ofCoalgebraArrow A g).lift b
            (compSecondSquare A f g b φ)) := Category.assoc _ _ _
      _ = f.hom ≫ (LiftOperation.ofCoalgebraArrow A f).lift b
          (compFirstSquare A f g b φ) :=
        congrArg (fun t ↦ f.hom ≫ t)
          ((LiftOperation.ofCoalgebraArrow A g).fac_left b (compSecondSquare A f g b φ))
      _ = φ.left := (LiftOperation.ofCoalgebraArrow A f).fac_left b (compFirstSquare A f g b φ)
  fac_right b φ := (LiftOperation.ofCoalgebraArrow A g).fac_right b (compSecondSquare A f g b φ)
  naturality {b b'} k φ := by
    calc
      _ = (LiftOperation.ofCoalgebraArrow A g).lift b'
          (compSecondSquare A f g b φ ≫ k.f) :=
        (LiftOperation.ofCoalgebraArrow A g).naturality k (compSecondSquare A f g b φ)
      _ = _ := congrArg ((LiftOperation.ofCoalgebraArrow A g).lift b')
        (compSecondSquare_naturality A f g k φ).symm

@[simp] lemma compOperation_lift {X Y Z : C} (f : CoalgebraArrow A X Y)
    (g : CoalgebraArrow A Y Z) (b : A.toMonad.Algebra)
    (φ : Arrow.mk (f.hom ≫ g.hom) ⟶ b.A) :
    (compOperation A f g).lift b φ =
      (LiftOperation.ofCoalgebraArrow A g).lift b (compSecondSquare A f g b φ) := rfl


/-- The square against `R (L g)` in the general coherence condition. -/
@[expose]
def coherentSquareAt {f : Arrow C} (o : LiftOperation A f) (g : Arrow C)
    (σ : f ⟶ (LiftOperation.freeAlgebra A g).A) :
    f ⟶ (LiftOperation.freeAlgebra A (A.fact.lFun.obj g)).A :=
  let u : f.left ⟶ A.fact.Z.obj g := σ.left
  Arrow.homMk (u ≫ comultiplicationRight A g) (o.lift _ σ) (by
    have h := congrArg Arrow.Hom.right (A.left_counit g)
    change comultiplicationRight A g ≫ A.fact.p.app (A.fact.lFun.obj g) =
      𝟙 (Arrow.rightFunc.obj (A.fact.lFun.obj g)) at h
    change (u ≫ comultiplicationRight A g) ≫ A.fact.p.app (A.fact.lFun.obj g) =
      f.hom ≫ o.lift _ σ
    rw [Category.assoc, h]
    exact (Category.comp_id _).trans (o.fac_left _ _).symm)

@[simp] lemma coherentSquareAt_left {f : Arrow C} (o : LiftOperation A f) (g : Arrow C)
    (σ : f ⟶ (LiftOperation.freeAlgebra A g).A) :
    (coherentSquareAt A o g σ).left = σ.left ≫ comultiplicationRight A g := rfl

@[simp] lemma coherentSquareAt_right {f : Arrow C} (o : LiftOperation A f) (g : Arrow C)
    (σ : f ⟶ (LiftOperation.freeAlgebra A g).A) :
    (coherentSquareAt A o g σ).right = o.lift _ σ := rfl

/-- The general dual of Bourke--Garner's condition (2.9). -/
@[expose]
def GeneralCoherent {f : Arrow C} (o : LiftOperation A f) : Prop :=
  ∀ (g : Arrow C) (σ : f ⟶ (LiftOperation.freeAlgebra A g).A),
    o.lift _ σ ≫ comultiplicationRight A g = o.lift _ (coherentSquareAt A o g σ)

/-- General coherence specializes precisely to self-coherence. -/
lemma coherentSelf_of_general {f : Arrow C} (o : LiftOperation A f)
    (h : GeneralCoherent A o) : o.CoherentSelf :=
  h f (pointArrow A f)

/-- The counit, expressed between the indexed cofree vertical arrow and the exact free algebra. -/
@[expose]
def cofreeCounit (g : Arrow C) :
    (firstFactorCoalgebra A (A.fact.rFun.obj g)).arrow ⟶ (LiftOperation.freeAlgebra A g).A :=
  copointArrow A (A.fact.rFun.obj g)

/-- The distributive-law square between indexed cofree/free vertical arrows. -/
@[expose]
def cofreeComparison (g : Arrow C) :
    (firstFactorCoalgebra A (A.fact.rFun.obj g)).arrow ⟶
      (LiftOperation.freeAlgebra A (A.fact.lFun.obj g)).A := A.Δ.app g

/-- The cofree lift at the counit square on a second factor is the multiplication component. -/
@[simp] lemma firstFactor_copoint_lift (g : Arrow C) :
    (LiftOperation.ofCoalgebraArrow A (firstFactorCoalgebra A (A.fact.rFun.obj g))).lift
      (LiftOperation.freeAlgebra A g) (cofreeCounit A g) =
        multiplicationLeft A g := by
  have h := congrArg Arrow.Hom.right (A.right_counit (A.fact.rFun.obj g))
  change comultiplicationRight A (A.fact.rFun.obj g) ≫
    A.fact.Z.map (cofreeCounit A g) = 𝟙 _ at h
  change comultiplicationRight A (A.fact.rFun.obj g) ≫
    A.fact.Z.map (cofreeCounit A g) ≫ multiplicationLeft A g =
      multiplicationLeft A g
  -- Reassociate so that the right-counit equation applies to the two maps followed by `μ`.
  simp only [← Category.assoc, h, Category.id_comp]

/-- The left component of the counit square is the identity on the middle object. -/
@[simp] lemma cofreeCounit_left (g : Arrow C) :
    (cofreeCounit A g).left = 𝟙 (A.fact.Z.obj g) := rfl

/-- The left component of the comparison square is the right component of comultiplication. -/
@[simp] lemma cofreeComparison_left (g : Arrow C) :
    (cofreeComparison A g).left = comultiplicationRight A g := A.Δ_left g

/-- The right component of the comparison square is the left component of multiplication. -/
@[simp] lemma cofreeComparison_right (g : Arrow C) :
    (cofreeComparison A g).right = multiplicationLeft A g := A.Δ_right g

/-- In the counit case the coherent square is the distributive-law component. -/
@[simp] lemma coherentSquareAt_copoint (g : Arrow C) :
    coherentSquareAt A (LiftOperation.ofCoalgebraArrow A
      (firstFactorCoalgebra A (A.fact.rFun.obj g))) g (cofreeCounit A g) =
        cofreeComparison A g := by
  apply Arrow.hom_ext
  · rw [coherentSquareAt_left, cofreeComparison_left]
    exact (congrArg (fun t ↦ t ≫ comultiplicationRight A g)
      (cofreeCounit_left A g)).trans (Category.id_comp _)
  · rw [coherentSquareAt_right, firstFactor_copoint_lift, cofreeComparison_right]

/-- General coherence of the canonical operation at a counit is a `Δ_μ` component equation. -/
lemma coherent_firstFactor_copoint (g : Arrow C) :
    (LiftOperation.ofCoalgebraArrow A (firstFactorCoalgebra A (A.fact.rFun.obj g))).lift
      (LiftOperation.freeAlgebra A g) (cofreeCounit A g) ≫
        comultiplicationRight A g =
    (LiftOperation.ofCoalgebraArrow A (firstFactorCoalgebra A (A.fact.rFun.obj g))).lift
      (LiftOperation.freeAlgebra A (A.fact.lFun.obj g))
      (coherentSquareAt A (LiftOperation.ofCoalgebraArrow A
        (firstFactorCoalgebra A (A.fact.rFun.obj g))) g (cofreeCounit A g)) := by
  rw [firstFactor_copoint_lift, coherentSquareAt_copoint]
  change multiplicationLeft A g ≫ comultiplicationRight A g =
    comultiplicationRight A (A.fact.rFun.obj g) ≫ A.fact.Z.map (cofreeComparison A g) ≫
      multiplicationLeft A (A.fact.lFun.obj g)
  have h := congrArg Arrow.Hom.left (A.Δ_μ g)
  simp only [Arrow.comp_left, lFun_map_left, rFun_map_left, A.Δ_left] at h
  exact h

/-- The universal coalgebra morphism induced by a square to a second factor. -/
@[expose]
def cofreeHom {X Y : C} (c : CoalgebraArrow A X Y) (g : Arrow C)
    (σ : c.arrow ⟶ (LiftOperation.freeAlgebra A g).A) :
    Hom A c (firstFactorCoalgebra A (A.fact.rFun.obj g)) := by
  let square := c.str ≫ A.fact.lFun.map σ
  exact
    { left := square.left
      right := square.right
      w := square.w.symm
      h := by
        change c.str ≫ A.fact.lFun.map (c.str ≫ A.fact.lFun.map σ) =
          (c.str ≫ A.fact.lFun.map σ) ≫ A.δ.app (A.fact.rFun.obj g)
        calc
          c.str ≫ A.fact.lFun.map (c.str ≫ A.fact.lFun.map σ) =
              (c.str ≫ A.fact.lFun.map c.str) ≫ (A.fact.lFun ⋙ A.fact.lFun).map σ := by
            simp only [Functor.map_comp, Functor.comp_map, Category.assoc]
          _ = (c.str ≫ A.δ.app c.arrow) ≫ (A.fact.lFun ⋙ A.fact.lFun).map σ :=
            congrArg (fun t ↦ t ≫ (A.fact.lFun ⋙ A.fact.lFun).map σ) c.coassoc.symm
          _ = c.str ≫ (A.δ.app c.arrow ≫ (A.fact.lFun ⋙ A.fact.lFun).map σ) :=
            Category.assoc _ _ _
          _ = c.str ≫ (A.fact.lFun.map σ ≫ A.δ.app (A.fact.rFun.obj g)) :=
            congrArg (fun t ↦ c.str ≫ t) (A.δ.naturality σ).symm
          _ = (c.str ≫ A.fact.lFun.map σ) ≫ A.δ.app (A.fact.rFun.obj g) :=
            (Category.assoc _ _ _).symm }

@[simp] lemma cofreeHom_arrowHom {X Y : C} (c : CoalgebraArrow A X Y) (g : Arrow C)
    (σ : c.arrow ⟶ (LiftOperation.freeAlgebra A g).A) :
    (cofreeHom A c g σ).arrowHom = c.str ≫ A.fact.lFun.map σ := rfl

/-- The top component of the universal coalgebra square is the top component of the input square. -/
@[simp] lemma cofreeHom_left {X Y : C} (c : CoalgebraArrow A X Y) (g : Arrow C)
    (σ : c.arrow ⟶ (LiftOperation.freeAlgebra A g).A) :
    (cofreeHom A c g σ).left = σ.left := by
  -- Only the left projection of `c.str ≫ L.map σ` and `L.map` is unfolded here.
  change c.str.left ≫ σ.left = σ.left
  exact (congrArg (fun t ↦ t ≫ σ.left) (str_left A c)).trans (Category.id_comp _)

/-- The bottom component of the universal coalgebra section followed by the middle map. -/
@[simp] lemma cofreeHom_right {X Y : C} (c : CoalgebraArrow A X Y) (g : Arrow C)
    (σ : c.arrow ⟶ (LiftOperation.freeAlgebra A g).A) :
    (cofreeHom A c g σ).right = c.sectionMap ≫ A.fact.Z.map σ := rfl

@[simp] lemma cofreeHom_copoint {X Y : C} (c : CoalgebraArrow A X Y) (g : Arrow C)
    (σ : c.arrow ⟶ (LiftOperation.freeAlgebra A g).A) :
    (cofreeHom A c g σ).arrowHom ≫ cofreeCounit A g = σ := by
  -- Unfold only the indexed counit wrapper; `copoint.naturality` is stated for this raw square.
  change (c.str ≫ A.fact.lFun.map σ) ≫ A.fact.copoint.app (A.fact.rFun.obj g) = σ
  rw [Category.assoc, A.fact.copoint.naturality σ, ← Category.assoc, c.counit,
    Category.id_comp, Functor.id_map]

@[simp] lemma cofreeHom_Δ {X Y : C} (c : CoalgebraArrow A X Y) (g : Arrow C)
    (σ : c.arrow ⟶ (LiftOperation.freeAlgebra A g).A) :
    (cofreeHom A c g σ).arrowHom ≫ cofreeComparison A g =
      coherentSquareAt A (LiftOperation.ofCoalgebraArrow A c) g σ := by
  apply Arrow.hom_ext
  · simp only [Arrow.comp_left, Hom.arrowHom_left, cofreeHom_left,
      coherentSquareAt_left, cofreeComparison_left]
    rfl
  · simp only [Arrow.comp_right, Hom.arrowHom_right, cofreeHom_right,
      coherentSquareAt_right, cofreeComparison_right, LiftOperation.ofCoalgebraArrow_lift]
    exact Category.assoc _ _ _

/-- Every canonical operation of a full indexed coalgebra is generally coherent. -/
theorem generalCoherent_ofCoalgebraArrow {X Y : C} (c : CoalgebraArrow A X Y) :
    GeneralCoherent A (LiftOperation.ofCoalgebraArrow A c) := by
  intro g σ
  let θ := cofreeHom A c g σ
  have hcop := cofreeHom_copoint A c g σ
  have hnat₁ := CoalgebraArrow.liftMap_naturality_coalgebra A θ
    (LiftOperation.freeAlgebra A g) (cofreeCounit A g)
  have h₁ : (LiftOperation.ofCoalgebraArrow A c).lift (LiftOperation.freeAlgebra A g) σ ≫
      comultiplicationRight A g =
      (θ.right ≫ (LiftOperation.ofCoalgebraArrow A
        (firstFactorCoalgebra A (A.fact.rFun.obj g))).lift (LiftOperation.freeAlgebra A g)
          (cofreeCounit A g)) ≫ comultiplicationRight A g :=
    (congrArg (fun t ↦ (LiftOperation.ofCoalgebraArrow A c).lift
      (LiftOperation.freeAlgebra A g) t ≫ comultiplicationRight A g) hcop.symm).trans
        (congrArg (fun t ↦ t ≫ comultiplicationRight A g) hnat₁)
  have h₂ := Category.assoc θ.right ((LiftOperation.ofCoalgebraArrow A
    (firstFactorCoalgebra A (A.fact.rFun.obj g))).lift (LiftOperation.freeAlgebra A g)
      (cofreeCounit A g)) (comultiplicationRight A g)
  have hc := coherent_firstFactor_copoint A g
  rw [coherentSquareAt_copoint] at hc
  have h₃ := congrArg (fun t ↦ θ.right ≫ t) hc
  have hnat₂ := CoalgebraArrow.liftMap_naturality_coalgebra A θ
    (LiftOperation.freeAlgebra A (A.fact.lFun.obj g)) (cofreeComparison A g)
  have hsq := congrArg ((LiftOperation.ofCoalgebraArrow A c).lift
    (LiftOperation.freeAlgebra A (A.fact.lFun.obj g))) (cofreeHom_Δ A c g σ)
  exact h₁.trans (h₂.trans (h₃.trans (hnat₂.symm.trans hsq)))

end CoalgebraArrow

end CategoryTheory.MorphismProperty.AlgebraicWFS
