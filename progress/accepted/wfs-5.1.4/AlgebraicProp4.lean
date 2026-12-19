/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.Algebraic
public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicClovenRight
public import Mathlib.CategoryTheory.Monad.Algebra

/-!
# Bourke--Garner Proposition 4: reconstruction from algebra composition

This file develops the backward algebra direction of Proposition 4.  The input is a monad
extension of the pointed second factor of a fixed functorial factorization and a composition law
on its full Eilenberg--Moore algebras.  No algebraic weak factorization system is assumed.
-/

public section

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.Prop4

open CategoryTheory FunctorialFactorizationData

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}

/-- A monad extending the pointed second-factor endofunctor of a fixed functorial factorization.
This is precisely the `(R,η,μ)` part of an AWFS; no first-factor comultiplication or distributive
law occurs in the input. -/
structure RightMonad (F : FunctorialFactorizationData L R) where
  μ : F.rFun ⋙ F.rFun ⟶ F.rFun
  left_unit (f : Arrow C) : (F.point).app ((F.rFun).obj f) ≫ μ.app f = 𝟙 _
  right_unit (f : Arrow C) : (F.rFun).map ((F.point).app f) ≫ μ.app f = 𝟙 _
  assoc (f : Arrow C) : (F.rFun).map (μ.app f) ≫ μ.app f = μ.app ((F.rFun).obj f) ≫ μ.app f

namespace RightMonad

variable {F : FunctorialFactorizationData L R} (M : RightMonad F)

/-- Package a second-factor monad extension as an ordinary monad on arrows. -/
@[expose] def toMonad : Monad (Arrow C) where
  toFunctor := F.rFun
  η := F.point
  μ := M.μ
  assoc := M.assoc
  left_unit := M.left_unit
  right_unit := M.right_unit

@[simp] lemma toMonad_toFunctor : (M.toMonad : Arrow C ⥤ Arrow C) = F.rFun := rfl
@[simp] lemma toMonad_η : M.toMonad.η = F.point := rfl
@[simp] lemma toMonad_μ : M.toMonad.μ = M.μ := rfl

end RightMonad

/-- A full algebra for a second-factor monad on the Exact arrow `f`. -/
structure AlgebraOn {F : FunctorialFactorizationData L R} (M : RightMonad F) (f : Arrow C) where
  str : (F.rFun).obj f ⟶ f
  unit : (F.point).app f ≫ str = 𝟙 f
  assoc : M.μ.app f ≫ str = (F.rFun).map str ≫ str

namespace AlgebraOn

variable {F : FunctorialFactorizationData L R} {M : RightMonad F} {f : Arrow C}

/-- The corresponding ordinary Eilenberg--Moore algebra. -/
@[expose] def toMonadAlgebra (a : AlgebraOn M f) : M.toMonad.Algebra where
  A := f
  a := a.str
  unit := a.unit
  assoc := a.assoc

@[simp] lemma toMonadAlgebra_A (a : AlgebraOn M f) : a.toMonadAlgebra.A = f := rfl
@[simp] lemma toMonadAlgebra_a (a : AlgebraOn M f) : a.toMonadAlgebra.a = a.str := rfl

/-- Equality of full algebras is equality of their structure squares. -/
@[ext] theorem ext {a b : AlgebraOn M f} (h : a.str = b.str) : a = b := by
  cases a
  cases b
  cases h
  rfl

/-- Forget the monad associativity law, retaining the pointed algebra. -/
@[expose] def toClovR (a : AlgebraOn M f) : ClovR F where
  obj := f
  str := a.str
  unit := a.unit

/-- The right component of an algebra structure is the identity. -/
@[simp] lemma str_right (a : AlgebraOn M f) : a.str.right = 𝟙 f.right :=
  PointedEndofunctor.Algebra.str_right a.toClovR

/-- The retraction encoded by a full algebra. -/
abbrev retraction (a : AlgebraOn M f) : F.Z.obj f ⟶ f.left := a.str.left

@[simp] lemma i_retraction (a : AlgebraOn M f) : F.i.app f ≫ a.retraction = 𝟙 f.left :=
  PointedEndofunctor.Algebra.point_str_left a.toClovR

@[simp] lemma retraction_hom (a : AlgebraOn M f) : a.retraction ≫ f.hom = F.p.app f :=
  PointedEndofunctor.Algebra.str_left_hom a.toClovR

end AlgebraOn

/-- An algebra indexed by the endpoints of its underlying ordinary arrow. -/
structure VerticalAlgebra {F : FunctorialFactorizationData L R} (M : RightMonad F) (X Y : C) where
  hom : X ⟶ Y
  algebra : AlgebraOn M (Arrow.mk hom)

namespace VerticalAlgebra

variable {F : FunctorialFactorizationData L R} {M : RightMonad F} {X Y : C}

/-- The exact arrow underlying an indexed algebra. -/
@[expose] def toArrow (f : VerticalAlgebra M X Y) : Arrow C := Arrow.mk f.hom

@[simp] lemma toArrow_left (f : VerticalAlgebra M X Y) : f.toArrow.left = X := rfl
@[simp] lemma toArrow_right (f : VerticalAlgebra M X Y) : f.toArrow.right = Y := rfl
@[simp] lemma toArrow_hom (f : VerticalAlgebra M X Y) : f.toArrow.hom = f.hom := rfl

/-- The structure square of an indexed algebra. -/
abbrev str (f : VerticalAlgebra M X Y) : (F.rFun).obj f.toArrow ⟶ f.toArrow := f.algebra.str

/-- Equality of indexed algebras from equality of ordinary arrows and heterogeneous equality of
full algebra structures. -/
@[ext] theorem ext {f g : VerticalAlgebra M X Y} (hhom : f.hom = g.hom)
    (halg : f.algebra ≍ g.algebra) : f = g := by
  cases f
  cases g
  cases hhom
  cases eq_of_heq halg
  rfl

end VerticalAlgebra

/-- A cell between indexed full algebras. -/
structure Cell {F : FunctorialFactorizationData L R} {M : RightMonad F}
    {a b c d : C} (p : a ⟶ b) (q : c ⟶ d)
    (l : VerticalAlgebra M a c) (r : VerticalAlgebra M b d) where
  square : l.toArrow ⟶ r.toArrow
  left : square.left = p
  right : square.right = q
  comm : (F.rFun).map square ≫ r.algebra.str = l.algebra.str ≫ square

namespace Cell

variable {F : FunctorialFactorizationData L R} {M : RightMonad F}
  {a b c d : C} {p : a ⟶ b} {q : c ⟶ d}
  {l : VerticalAlgebra M a c} {r : VerticalAlgebra M b d}

/-- The ordinary algebra morphism represented by a cell. -/
@[expose] def toMonadHom (α : Cell p q l r) :
    l.algebra.toMonadAlgebra ⟶ r.algebra.toMonadAlgebra where
  f := α.square
  h := α.comm

/-- Cell equality from the underlying arrow square. -/
@[ext] theorem ext {α β : Cell p q l r} (h : α.square = β.square) : α = β := by
  cases α
  cases β
  cases h
  rfl

/-- Cells with fixed boundary are unique. -/
instance : Subsingleton (Cell p q l r) where
  allEq α β := by
    apply ext
    apply Arrow.hom_ext
    · exact α.left.trans β.left.symm
    · exact α.right.trans β.right.symm

/-- Horizontal identity on a full algebra. -/
@[expose] def hId (f : VerticalAlgebra M a c) : Cell (𝟙 a) (𝟙 c) f f where
  square := 𝟙 f.toArrow
  left := rfl
  right := rfl
  comm := by
    simp only [Functor.map_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

end Cell

/-- A square compatible with exact-arrow full algebra structures. -/
structure AlgebraHomOn {F : FunctorialFactorizationData L R} {M : RightMonad F}
    {f g : Arrow C} (a : AlgebraOn M f) (b : AlgebraOn M g) (square : f ⟶ g) where
  comm : F.rFun.map square ≫ b.str = a.str ≫ square

namespace AlgebraHomOn

variable {F : FunctorialFactorizationData L R} {M : RightMonad F}
  {f g : Arrow C} {a : AlgebraOn M f} {b : AlgebraOn M g} {square : f ⟶ g}

/-- The corresponding ordinary Eilenberg--Moore algebra morphism. -/
@[expose] def toMonadHom (α : AlgebraHomOn a b square) :
    a.toMonadAlgebra ⟶ b.toMonadAlgebra where
  f := square
  h := α.comm

end AlgebraHomOn

/-- Commutativity of the square obtained by vertically pasting two commutative squares. -/
theorem verticalComm {X Y Z X' Y' Z' : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} {p : X ⟶ X'} {q : Y ⟶ Y'} {r : Z ⟶ Z'}
    (wf : p ≫ f' = f ≫ q) (wg : q ≫ g' = g ≫ r) :
    p ≫ (f' ≫ g') = (f ≫ g) ≫ r := by
  calc
    p ≫ (f' ≫ g') = (p ≫ f') ≫ g' := (Category.assoc _ _ _).symm
    _ = (f ≫ q) ≫ g' := congrArg (fun k => k ≫ g') wf
    _ = f ≫ (q ≫ g') := Category.assoc _ _ _
    _ = f ≫ (g ≫ r) := congrArg (fun k => f ≫ k) wg
    _ = (f ≫ g) ≫ r := (Category.assoc _ _ _).symm

/-- The actual vertical-composition data on full algebras in Proposition 4.  The composite
structure is placed on `f ≫ g` by construction; the laws compare the resulting indexed algebras,
not merely their retraction maps. -/
structure CompositionOps {F : FunctorialFactorizationData L R} (M : RightMonad F) where
  identity (X : C) : AlgebraOn M (Arrow.mk (𝟙 X))
  comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (a : AlgebraOn M (Arrow.mk f)) (b : AlgebraOn M (Arrow.mk g)) :
    AlgebraOn M (Arrow.mk (f ≫ g))

namespace CompositionOps

variable {F : FunctorialFactorizationData L R} {M : RightMonad F} (D : CompositionOps M)

/-- The indexed vertical identity. -/
@[expose] def id (X : C) : VerticalAlgebra M X X := ⟨𝟙 X, D.identity X⟩

/-- Vertical composition of indexed full algebras. -/
@[expose] def vcomp {X Y Z : C} (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    VerticalAlgebra M X Z := ⟨f.hom ≫ g.hom, D.comp f.algebra g.algebra⟩

@[simp] lemma id_hom (X : C) : (D.id X).hom = 𝟙 X := rfl
@[simp] lemma vcomp_hom {X Y Z : C} (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    (D.vcomp f g).hom = f.hom ≫ g.hom := rfl
@[simp] lemma vcomp_algebra {X Y Z : C} (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    (D.vcomp f g).algebra = D.comp f.algebra g.algebra := rfl

end CompositionOps

/-- The associative, unital, vertically natural composition law of a concrete algebra double
category.  These are composition laws, not comonad or distributivity conclusions. -/
structure Composition {F : FunctorialFactorizationData L R} (M : RightMonad F)
    extends CompositionOps M where
  id_comp {X Y : C} (f : VerticalAlgebra M X Y) :
    CompositionOps.vcomp toCompositionOps (CompositionOps.id toCompositionOps X) f = f
  comp_id {X Y : C} (f : VerticalAlgebra M X Y) :
    CompositionOps.vcomp toCompositionOps f (CompositionOps.id toCompositionOps Y) = f
  assoc {X Y Z W : C} (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z)
    (h : VerticalAlgebra M Z W) :
    CompositionOps.vcomp toCompositionOps (CompositionOps.vcomp toCompositionOps f g) h =
      CompositionOps.vcomp toCompositionOps f (CompositionOps.vcomp toCompositionOps g h)
  vId {X Y : C} (p : X ⟶ Y) :
    Cell p p (CompositionOps.id toCompositionOps X) (CompositionOps.id toCompositionOps Y)
  vCompOn {X Y Z X' Y' Z' : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    {a : AlgebraOn M (Arrow.mk f)} {b : AlgebraOn M (Arrow.mk g)}
    {a' : AlgebraOn M (Arrow.mk f')} {b' : AlgebraOn M (Arrow.mk g')}
    {p : X ⟶ X'} {q : Y ⟶ Y'} {r : Z ⟶ Z'}
    (wf : p ≫ f' = f ≫ q) (wg : q ≫ g' = g ≫ r)
    (α : AlgebraHomOn a a' (Arrow.homMk p q wf))
    (β : AlgebraHomOn b b' (Arrow.homMk q r wg)) :
    AlgebraHomOn (toCompositionOps.comp a b) (toCompositionOps.comp a' b')
      (Arrow.homMk p r (verticalComm wf wg))
namespace Composition

variable {F : FunctorialFactorizationData L R} {M : RightMonad F} (D : Composition M)

/-- The underlying identity operation. -/
abbrev id (X : C) : VerticalAlgebra M X X := D.toCompositionOps.id X

/-- The underlying binary operation. -/
abbrev vcomp {X Y Z : C} (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    VerticalAlgebra M X Z := D.toCompositionOps.vcomp f g

end Composition

namespace RightMonad

variable {F : FunctorialFactorizationData L R} (M : RightMonad F)

/-- The free full algebra on an arrow, supported by the exact second-factor arrow. -/
@[expose] def freeAlgebraOn (f : Arrow C) : AlgebraOn M (F.rFun.obj f) where
  str := M.μ.app f
  unit := M.left_unit f
  assoc := (M.assoc f).symm

/-- The free full algebra as an indexed vertical arrow on the second factor. -/
@[expose] def freeVerticalAlgebra (f : Arrow C) :
    VerticalAlgebra M (F.Z.obj f) f.right where
  hom := F.p.app f
  algebra := M.freeAlgebraOn f

@[simp] lemma freeVerticalAlgebra_hom (f : Arrow C) :
    (M.freeVerticalAlgebra f).hom = F.p.app f := rfl
@[simp] lemma freeVerticalAlgebra_str (f : Arrow C) :
    (M.freeVerticalAlgebra f).str = M.μ.app f := rfl

/-- The right component of multiplication is the identity. -/
@[simp] lemma multiplication_right (f : Arrow C) : (M.μ.app f).right = 𝟙 f.right := by
  have h := congrArg Arrow.Hom.right (M.left_unit f)
  exact (Category.id_comp _).symm.trans h

end RightMonad

namespace AlgebraOn

variable {F : FunctorialFactorizationData L R} {M : RightMonad F} {f g : Arrow C}

/-- The universal full-algebra morphism out of the free algebra on `f`. -/
@[expose] def freeHom (a : AlgebraOn M g) (square : f ⟶ g) :
    M.toMonad.free.obj f ⟶ a.toMonadAlgebra where
  f := F.rFun.map square ≫ a.str
  h := by
    change F.rFun.map (F.rFun.map square ≫ a.str) ≫ a.str =
      M.μ.app f ≫ (F.rFun.map square ≫ a.str)
    simp only [Functor.map_comp, Category.assoc, ← a.assoc]
    exact M.μ.naturality_assoc square a.str

@[simp] lemma freeHom_f (a : AlgebraOn M g) (square : f ⟶ g) :
    (freeHom a square).f = F.rFun.map square ≫ a.str := rfl

/-- Precomposing the universal free-algebra morphism with the point recovers the input square. -/
@[simp] lemma point_comp_freeHom (a : AlgebraOn M g) (square : f ⟶ g) :
    F.point.app f ≫ (freeHom a square).f = square := by
  change F.point.app f ≫ (F.rFun.map square ≫ a.str) = square
  rw [← Category.assoc, ← F.point.naturality square, Category.assoc, a.unit]
  simp only [Functor.id_map]
  exact Category.comp_id square

end AlgebraOn

namespace RightMonad

variable {F : FunctorialFactorizationData L R} (M : RightMonad F)

/-- The free-algebra map induced by an ordinary arrow square. -/
@[expose] def freeCell {f g : Arrow C} (φ : f ⟶ g) :
    Cell (F.Z.map φ) φ.right (M.freeVerticalAlgebra f) (M.freeVerticalAlgebra g) where
  square := F.rFun.map φ
  left := rfl
  right := rfl
  comm := M.μ.naturality φ

@[simp] lemma freeCell_square {f g : Arrow C} (φ : f ⟶ g) :
    (M.freeCell φ).square = F.rFun.map φ := rfl

/-- Precomposition of a free map with the point is the original square followed by the point. -/
@[simp] lemma point_comp_freeCell {f g : Arrow C} (φ : f ⟶ g) :
    F.point.app f ≫ (M.freeCell φ).square = φ ≫ F.point.app g := by
  rw [freeCell_square]
  change F.point.app f ≫ F.rFun.map φ = φ ≫ F.point.app g
  simpa only [Functor.id_map, Category.id_comp] using (F.point.naturality φ).symm

/-- The universal map induced between free algebras by an exact arrow square. -/
theorem freeHomOn {f g : Arrow C} (φ : f ⟶ g) :
    AlgebraHomOn (M.freeAlgebraOn f) (M.freeAlgebraOn g) (F.rFun.map φ) where
  comm := M.μ.naturality φ

@[simp] lemma point_comp_freeHomOn {f g : Arrow C} (φ : f ⟶ g) :
    F.point.app f ≫ F.rFun.map φ = φ ≫ F.point.app g := by
  simpa only [Functor.id_map, Category.id_comp] using (F.point.naturality φ).symm

/-- The canonical full algebra on an identity arrow for a monad over the codomain. -/
@[expose] def canonicalIdentityAlgebra (X : C) : AlgebraOn M (Arrow.mk (𝟙 X)) where
  str := Arrow.homMk (F.p.app (Arrow.mk (𝟙 X))) (𝟙 X) (by simp)
  unit := by
    apply Arrow.hom_ext
    · change F.i.app (Arrow.mk (𝟙 X)) ≫ F.p.app (Arrow.mk (𝟙 X)) = 𝟙 X
      exact F.fac_app
    · change 𝟙 X ≫ 𝟙 X = 𝟙 X
      exact Category.id_comp _
  assoc := by
    apply Arrow.hom_ext
    · let idArrow := Arrow.mk (𝟙 X)
      let s : F.rFun.obj idArrow ⟶ idArrow :=
        Arrow.homMk (F.p.app idArrow) (𝟙 X) (by simp [idArrow])
      change (M.μ.app idArrow).left ≫ F.p.app idArrow =
        F.Z.map s ≫ F.p.app idArrow
      have hμ : (M.μ.app idArrow).left ≫ F.p.app idArrow =
          F.p.app (F.rFun.obj idArrow) := by
        have h := (M.μ.app idArrow).w
        change (M.μ.app idArrow).left ≫ F.p.app idArrow =
          F.p.app (F.rFun.obj idArrow) ≫ (M.μ.app idArrow).right at h
        rw [M.multiplication_right] at h
        exact h.trans (Category.comp_id (F.p.app (F.rFun.obj idArrow)))
      have hp : F.Z.map s ≫ F.p.app idArrow = F.p.app (F.rFun.obj idArrow) := by
        have h := F.p.naturality s
        change F.Z.map s ≫ F.p.app idArrow =
          F.p.app (F.rFun.obj idArrow) ≫ s.right at h
        exact h.trans (Category.comp_id (F.p.app (F.rFun.obj idArrow)))
      exact hμ.trans hp.symm
    · change (M.μ.app (Arrow.mk (𝟙 X))).right ≫ 𝟙 X = 𝟙 X ≫ 𝟙 X
      rw [M.multiplication_right, Category.comp_id]
      change 𝟙 X ≫ 𝟙 X = 𝟙 X
      exact Category.id_comp _

/-- The canonical identity algebra as an indexed vertical arrow. -/
@[expose] def canonicalIdentityVerticalAlgebra (X : C) : VerticalAlgebra M X X where
  hom := 𝟙 X
  algebra := M.canonicalIdentityAlgebra X

/-- The right-connected cell from any algebra to the canonical identity algebra on its target. -/
@[expose] def targetCell {X Y : C} (f : VerticalAlgebra M X Y) :
    Cell f.hom (𝟙 Y) f (M.canonicalIdentityVerticalAlgebra Y) where
  square := Arrow.homMk f.hom (𝟙 Y) (by
    change f.hom ≫ 𝟙 Y = f.hom ≫ 𝟙 Y
    rfl)
  left := rfl
  right := rfl
  comm := by
    apply Arrow.hom_ext
    · let s : f.toArrow ⟶ Arrow.mk (𝟙 Y) := Arrow.homMk f.hom (𝟙 Y) (by simp)
      change F.Z.map s ≫ F.p.app (Arrow.mk (𝟙 Y)) =
        f.algebra.retraction ≫ f.hom
      have h := F.p.naturality s
      change F.Z.map s ≫ F.p.app (Arrow.mk (𝟙 Y)) = F.p.app f.toArrow ≫ s.right at h
      exact (h.trans (Category.comp_id _)).trans f.algebra.retraction_hom.symm
    · change 𝟙 Y ≫ 𝟙 Y = f.algebra.str.right ≫ 𝟙 Y
      rw [f.algebra.str_right, Category.comp_id]
      change 𝟙 Y = 𝟙 Y ≫ 𝟙 Y
      exact (Category.id_comp _).symm

/-- Any full algebra structure on an identity arrow is the canonical one. -/
theorem canonicalIdentityAlgebra_unique {X : C} (a : AlgebraOn M (Arrow.mk (𝟙 X))) :
    a = M.canonicalIdentityAlgebra X := by
  apply AlgebraOn.ext
  let f : VerticalAlgebra M X X := ⟨𝟙 X, a⟩
  let θ := M.targetCell f
  apply Arrow.hom_ext
  · have h := congrArg Arrow.Hom.left θ.comm
    change F.Z.map θ.square ≫ F.p.app (Arrow.mk (𝟙 X)) =
      a.str.left ≫ θ.square.left at h
    have hp := F.p.naturality θ.square
    change F.Z.map θ.square ≫ F.p.app (Arrow.mk (𝟙 X)) =
      F.p.app (Arrow.mk (𝟙 X)) ≫ θ.square.right at hp
    have h0 : F.p.app (Arrow.mk (𝟙 X)) ≫ θ.square.right =
        a.str.left ≫ θ.square.left := hp.symm.trans h
    have h1 := h0
    simp only [θ.left, θ.right] at h1
    change F.p.app (Arrow.mk (𝟙 X)) ≫ 𝟙 X = a.str.left ≫ 𝟙 X at h1
    exact ((cancel_mono (𝟙 X)).1 h1).symm
  · change a.str.right = 𝟙 X
    exact a.str_right

/-- The nullary operation of any concrete composition law is therefore forced to be canonical. -/
theorem composition_identity_eq (D : Composition M) (X : C) :
    D.id X = M.canonicalIdentityVerticalAlgebra X := by
  apply VerticalAlgebra.ext (f := D.id X) (g := M.canonicalIdentityVerticalAlgebra X) rfl
  exact heq_of_eq (M.canonicalIdentityAlgebra_unique (D.toCompositionOps.identity X))

end RightMonad

namespace Composition

variable {F : FunctorialFactorizationData L R} {M : RightMonad F} (D : Composition M)
include D

/-- The composite of the two free algebras occurring in Proposition 4, on its exact composite
second-factor arrow. -/
@[expose] def compositeFree (f : Arrow C) :
    AlgebraOn M (Arrow.mk (F.p.app (Arrow.mk (F.i.app f)) ≫ F.p.app f)) :=
  D.toCompositionOps.comp (M.freeAlgebraOn (F.lFun.obj f)) (M.freeAlgebraOn f)

/-- The ordinary square whose free extension produces the comultiplication. -/
@[expose] def extensionSquare (f : Arrow C) :
    f ⟶ (D.compositeFree f).toMonadAlgebra.A :=
  Arrow.homMk (F.i.app (F.lFun.obj f)) (𝟙 f.right) (by
    change F.i.app (Arrow.mk (F.i.app f)) ≫
      (F.p.app (Arrow.mk (F.i.app f)) ≫ F.p.app f) = f.hom ≫ 𝟙 f.right
    rw [Category.comp_id]
    have hfac : (F.lFun.obj f).hom ≫ F.p.app f = f.hom := F.fac_app (f := f)
    rw [← Category.assoc]
    change (F.i.app (Arrow.mk (F.i.app f)) ≫ F.p.app (Arrow.mk (F.i.app f))) ≫
      F.p.app f = f.hom
    rw [F.fac_app (f := Arrow.mk (F.i.app f))]
    exact hfac)

/-- The universal free-algebra map into the composite. -/
@[expose] noncomputable def freeToComposite (f : Arrow C) :
    M.toMonad.free.obj f ⟶ (D.compositeFree f).toMonadAlgebra :=
  AlgebraOn.freeHom (D.compositeFree f) (D.extensionSquare f)

@[simp] lemma point_comp_freeToComposite (f : Arrow C) :
    F.point.app f ≫ (D.freeToComposite f).f = D.extensionSquare f := by
  exact AlgebraOn.point_comp_freeHom _ _

@[simp] lemma freeToComposite_right (f : Arrow C) :
    (D.freeToComposite f).f.right = 𝟙 f.right := by
  change (D.extensionSquare f).right ≫ (D.compositeFree f).str.right = 𝟙 f.right
  rw [AlgebraOn.str_right]
  exact Category.comp_id _

/-- The comultiplication square supplied by free extension into the composite algebra. -/
@[expose] noncomputable def comultiplicationComponent (f : Arrow C) :
    F.lFun.obj f ⟶ F.lFun.obj (F.lFun.obj f) :=
  Arrow.homMk (𝟙 f.left) (D.freeToComposite f).f.left (by
    have h := congrArg Arrow.Hom.left (D.point_comp_freeToComposite f)
    change F.i.app f ≫ (D.freeToComposite f).f.left = F.i.app (F.lFun.obj f) at h
    exact (Category.id_comp _).trans h.symm)

@[simp] lemma comultiplicationComponent_left (f : Arrow C) :
    (D.comultiplicationComponent f).left = 𝟙 f.left := rfl

@[simp] lemma comultiplicationComponent_right (f : Arrow C) :
    (D.comultiplicationComponent f).right = (D.freeToComposite f).f.left := rfl

/-- The free square on the composite of two free algebras, obtained by actual vertical pasting. -/
theorem compositeMap {f g : Arrow C} (φ : f ⟶ g) :
    AlgebraHomOn (D.compositeFree f) (D.compositeFree g)
      (Arrow.homMk (F.Z.map (F.lFun.map φ)) φ.right
        (verticalComm (F.rFun.map (F.lFun.map φ)).w (F.rFun.map φ).w)) :=
  D.vCompOn (F.rFun.map (F.lFun.map φ)).w (F.rFun.map φ).w
    (M.freeHomOn (F.lFun.map φ)) (M.freeHomOn φ)

/-- The first comparison of free maps used to prove naturality. -/
@[expose] noncomputable def naturalityLeftMap {f g : Arrow C} (φ : f ⟶ g) :
    M.toMonad.free.obj f ⟶ (D.compositeFree g).toMonadAlgebra :=
  D.freeToComposite f ≫ (D.compositeMap φ).toMonadHom

/-- The second comparison of free maps used to prove naturality. -/
@[expose] noncomputable def naturalityRightMap {f g : Arrow C} (φ : f ⟶ g) :
    M.toMonad.free.obj f ⟶ (D.compositeFree g).toMonadAlgebra :=
  (M.freeHomOn φ).toMonadHom ≫ D.freeToComposite g

/-- The two naturality comparisons agree after precomposition with the unit. -/
lemma point_naturalityLeftMap_eq {f g : Arrow C} (φ : f ⟶ g) :
    F.point.app f ≫ (D.naturalityLeftMap φ).f =
      F.point.app f ≫ (D.naturalityRightMap φ).f := by
  let v : Arrow.mk (F.p.app (Arrow.mk (F.i.app f)) ≫ F.p.app f) ⟶
      Arrow.mk (F.p.app (Arrow.mk (F.i.app g)) ≫ F.p.app g) :=
    Arrow.homMk (F.Z.map (F.lFun.map φ)) φ.right
      (verticalComm (F.rFun.map (F.lFun.map φ)).w (F.rFun.map φ).w)
  have hleft : F.point.app f ≫ (D.naturalityLeftMap φ).f =
      D.extensionSquare f ≫ v := by
    change F.point.app f ≫ ((D.freeToComposite f).f ≫ v) = _
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (fun k => k ≫ v) (D.point_comp_freeToComposite f))
  have hright : F.point.app f ≫ (D.naturalityRightMap φ).f =
      φ ≫ D.extensionSquare g := by
    change F.point.app f ≫ (F.rFun.map φ ≫ (D.freeToComposite g).f) = _
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (fun k => k ≫ (D.freeToComposite g).f) (RightMonad.point_comp_freeHomOn φ))).trans
      ((Category.assoc _ _ _).trans
        (congrArg (fun k => φ ≫ k) (D.point_comp_freeToComposite g)))
  have hs : D.extensionSquare f ≫ v = φ ≫ D.extensionSquare g := by
    apply Arrow.hom_ext
    · exact (F.i.naturality (F.lFun.map φ)).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
  exact hleft.trans (hs.trans hright.symm)

/-- Freeness identifies the two natural constructions of a map into the composite algebra. -/
theorem naturalityLeftMap_eq_right {f g : Arrow C} (φ : f ⟶ g) :
    D.naturalityLeftMap φ = D.naturalityRightMap φ := by
  apply (M.toMonad.adj.homEquiv f (D.compositeFree g).toMonadAlgebra).injective
  simp only [Adjunction.homEquiv_unit, Monad.adj_unit, Monad.forget_map]
  exact D.point_naturalityLeftMap_eq φ

/-- Naturality of the reconstructed comultiplication. -/
@[expose] noncomputable def comultiplication : F.lFun ⟶ F.lFun ⋙ F.lFun where
  app := D.comultiplicationComponent
  naturality f g φ := by
    apply Arrow.hom_ext
    · change φ.left ≫ 𝟙 g.left = 𝟙 f.left ≫ φ.left
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · have h := congrArg (fun k => k.f.left) (D.naturalityLeftMap_eq_right φ)
      change (D.freeToComposite f).f.left ≫ F.Z.map (F.lFun.map φ) =
        F.Z.map φ ≫ (D.freeToComposite g).f.left at h
      exact h.symm

@[simp] lemma comultiplication_app (f : Arrow C) :
    D.comultiplication.app f = D.comultiplicationComponent f := rfl

end Composition

namespace RightMonad

variable {F : FunctorialFactorizationData L R} (M : RightMonad F)

/-- The horizontal identity square as an exact free-algebra morphism. -/
theorem idFreeHomOn (f : Arrow C) :
    AlgebraHomOn (M.freeAlgebraOn f) (M.freeAlgebraOn f)
      (Arrow.homMk (𝟙 (F.rFun.obj f).left) (𝟙 (F.rFun.obj f).right) (by simp)) where
  comm := by
    have hs : (Arrow.homMk (𝟙 (F.rFun.obj f).left) (𝟙 (F.rFun.obj f).right) (by simp) :
        F.rFun.obj f ⟶ F.rFun.obj f) = 𝟙 (F.rFun.obj f) := by
      apply Arrow.hom_ext <;> rfl
    rw [hs, Functor.map_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- Two free-algebra maps agree on their left components when their targets are identified and
their unit adjuncts have the same two ordinary components.  This is the typed form needed when
composition associativity, rather than a unit law, identifies the two target algebras. -/
theorem free_map_left_eq_of_unit {f : Arrow C} {X Y : C}
    (b₀ b₁ : VerticalAlgebra M X Y)
    (θ₀ : M.toMonad.free.obj f ⟶ b₀.algebra.toMonadAlgebra)
    (θ₁ : M.toMonad.free.obj f ⟶ b₁.algebra.toMonadAlgebra)
    (σ₀ : f ⟶ b₀.toArrow) (σ₁ : f ⟶ b₁.toArrow)
    (hb : b₀ = b₁) (h₀ : F.point.app f ≫ θ₀.f = σ₀) (h₁ : F.point.app f ≫ θ₁.f = σ₁)
    (hleft : σ₀.left = σ₁.left) (hright : σ₀.right = σ₁.right) :
    θ₀.f.left = θ₁.f.left := by
  cases hb
  have hs : σ₀ = σ₁ := by
    apply Arrow.hom_ext
    · exact hleft
    · exact hright
  have heq : θ₀ = θ₁ := by
    apply (M.toMonad.adj.homEquiv f b₀.algebra.toMonadAlgebra).injective
    have hu (θ : M.toMonad.free.obj f ⟶ b₀.algebra.toMonadAlgebra) :
        (M.toMonad.adj.homEquiv f b₀.algebra.toMonadAlgebra) θ = F.point.app f ≫ θ.f := by
      rw [Adjunction.homEquiv_unit, Monad.adj_unit]
      rfl
    exact (hu θ₀).trans (h₀.trans (hs.trans (h₁.symm.trans (hu θ₁).symm)))
  exact congrArg (fun k => k.f.left) heq

/-- If a free-algebra map has the point as its unit adjunct after identifying its target with the
free algebra, its left component is the identity.  The statement is valid before eliminating the
target equality: only an ordinary component, not an ill-typed equality of morphisms with different
codomains, is returned. -/
theorem free_map_left_eq_id_of_unit {f : Arrow C}
    (b : VerticalAlgebra M (F.Z.obj f) f.right)
    (θ : M.toMonad.free.obj f ⟶ b.algebra.toMonadAlgebra) (σ : f ⟶ b.toArrow)
    (hb : b = M.freeVerticalAlgebra f) (hθ : F.point.app f ≫ θ.f = σ)
    (hleft : σ.left = F.i.app f) (hright : σ.right = 𝟙 f.right) :
    θ.f.left = 𝟙 (F.Z.obj f) := by
  cases hb
  have hs : σ = F.point.app f := by
    apply Arrow.hom_ext
    · exact hleft
    · exact hright
  let ι := AlgebraOn.freeHom (M.freeVerticalAlgebra f).algebra (F.point.app f)
  have hi : F.point.app f ≫ ι.f = F.point.app f :=
    AlgebraOn.point_comp_freeHom (M.freeVerticalAlgebra f).algebra (F.point.app f)
  have heq : θ = ι := by
    apply (M.toMonad.adj.homEquiv f (M.freeVerticalAlgebra f).algebra.toMonadAlgebra).injective
    have hu (α : M.toMonad.free.obj f ⟶ (M.freeVerticalAlgebra f).algebra.toMonadAlgebra) :
        (M.toMonad.adj.homEquiv f (M.freeVerticalAlgebra f).algebra.toMonadAlgebra) α =
          F.point.app f ≫ α.f := by
      rw [Adjunction.homEquiv_unit, Monad.adj_unit]
      rfl
    exact (hu θ).trans (hθ.trans (hs.trans ((hu ι).trans hi).symm))
  have hc := congrArg (fun k => k.f.left) heq
  have hr := congrArg Arrow.Hom.left (M.right_unit f)
  exact hc.trans hr

end RightMonad

namespace Composition

variable {F : FunctorialFactorizationData L R} {M : RightMonad F} (D : Composition M)
include D

/-- The right-connected square on a free algebra, with the composition law's identity algebra as
its target.  Uniqueness of identity algebra structures identifies that target canonically. -/
theorem targetFreeHomOn (f : Arrow C) :
    AlgebraHomOn (M.freeAlgebraOn f) (D.toCompositionOps.identity f.right)
      (Arrow.homMk (F.p.app f) (𝟙 f.right) (by simp)) := by
  rw [M.canonicalIdentityAlgebra_unique (D.toCompositionOps.identity f.right)]
  exact ⟨(M.targetCell (M.freeVerticalAlgebra f)).comm⟩

/-- The exact composite algebra obtained by collapsing the first free algebra to its target
identity. -/
abbrev leftCollapsedAlgebra (f : Arrow C) :=
  D.toCompositionOps.comp
    (D.toCompositionOps.identity (F.rFun.obj (F.lFun.obj f)).right) (M.freeAlgebraOn f)

/-- The explicit square produced by pasting the target-identity cell with the horizontal identity
on the second free algebra. -/
@[expose] def leftCollapseSquare (f : Arrow C) :
    (D.compositeFree f).toMonadAlgebra.A ⟶ (D.leftCollapsedAlgebra f).toMonadAlgebra.A :=
  Arrow.homMk (F.p.app (Arrow.mk (F.i.app f))) (𝟙 f.right)
    (verticalComm
      (Arrow.homMk (F.p.app (F.lFun.obj f)) (𝟙 (F.rFun.obj (F.lFun.obj f)).right)
        (by simp) : F.rFun.obj (F.lFun.obj f) ⟶ Arrow.mk (𝟙 _)).w
      (Arrow.homMk (𝟙 (F.rFun.obj f).left) (𝟙 (F.rFun.obj f).right) (by simp)).w)

/-- Pasting the target-identity cell with the horizontal identity on the second free algebra. -/
theorem leftCollapseMap (f : Arrow C) :
    AlgebraHomOn (D.compositeFree f) (D.leftCollapsedAlgebra f) (D.leftCollapseSquare f) :=
  D.vCompOn _ _ (D.targetFreeHomOn (F.lFun.obj f)) (M.idFreeHomOn f)

/-- The indexed form of the left-collapsed composite, to which the composition unit law applies. -/
abbrev leftCollapsedVertical (f : Arrow C) :=
  D.vcomp (D.id (F.rFun.obj (F.lFun.obj f)).right) (M.freeVerticalAlgebra f)

/-- The free-extension/pasting map whose left component proves the left counit triangle. -/
@[expose] noncomputable def leftCollapse (f : Arrow C) :
    M.toMonad.free.obj f ⟶ (D.leftCollapsedVertical f).algebra.toMonadAlgebra :=
  D.freeToComposite f ≫ (D.leftCollapseMap f).toMonadHom

/-- The unit square into the left-collapsed composite. -/
@[expose] def collapsedPointLeft (f : Arrow C) : f ⟶ (D.leftCollapsedVertical f).toArrow :=
  Arrow.homMk (F.i.app f) (𝟙 f.right) (by
    change F.i.app f ≫ (𝟙 (F.Z.obj f) ≫ F.p.app f) = f.hom ≫ 𝟙 f.right
    rw [Category.id_comp, F.fac_app, Category.comp_id])

@[simp] lemma point_comp_leftCollapse (f : Arrow C) :
    F.point.app f ≫ (D.leftCollapse f).f = D.collapsedPointLeft f := by
  have h0 := D.point_comp_freeToComposite f
  have hs : D.extensionSquare f ≫ D.leftCollapseSquare f = D.collapsedPointLeft f := by
    apply Arrow.hom_ext
    · exact F.fac_app (f := Arrow.mk (F.i.app f))
    · change 𝟙 f.right ≫ 𝟙 f.right = 𝟙 f.right
      exact Category.id_comp _
  change F.point.app f ≫ ((D.freeToComposite f).f ≫ (D.leftCollapseMap f).toMonadHom.f) = _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun k => k ≫ (D.leftCollapseMap f).toMonadHom.f) h0).trans hs)

/-- The left counit triangle of the reconstructed first-factor comonad. -/
theorem left_counit (f : Arrow C) :
    D.comultiplication.app f ≫ F.copoint.app (F.lFun.obj f) = 𝟙 _ := by
  apply Arrow.hom_ext
  · change 𝟙 f.left ≫ 𝟙 f.left = 𝟙 f.left
    exact Category.id_comp _
  · exact M.free_map_left_eq_id_of_unit (D.leftCollapsedVertical f) (D.leftCollapse f)
      (D.collapsedPointLeft f) (D.id_comp (M.freeVerticalAlgebra f))
      (D.point_comp_leftCollapse f) rfl rfl

end Composition

namespace Composition

variable {F : FunctorialFactorizationData L R} {M : RightMonad F} (D : Composition M)
include D

/-- The exact composite algebra obtained by retaining the second free algebra and collapsing it
to its target identity on the right. -/
abbrev rightCollapsedAlgebra (f : Arrow C) :=
  D.toCompositionOps.comp (M.freeAlgebraOn f) (D.toCompositionOps.identity f.right)

/-- The explicit square produced by pasting the free map on the counit with the target-identity
cell on the second free algebra. -/
@[expose] def rightCollapseSquare (f : Arrow C) :
    (D.compositeFree f).toMonadAlgebra.A ⟶ (D.rightCollapsedAlgebra f).toMonadAlgebra.A :=
  Arrow.homMk (F.Z.map (F.copoint.app f)) (𝟙 f.right)
    (verticalComm (F.rFun.map (F.copoint.app f)).w
      (Arrow.homMk (F.p.app f) (𝟙 f.right) (by simp) :
        F.rFun.obj f ⟶ Arrow.mk (𝟙 f.right)).w)

/-- Pasting the free map on the counit with the target-identity cell. -/
theorem rightCollapseMap (f : Arrow C) :
    AlgebraHomOn (D.compositeFree f) (D.rightCollapsedAlgebra f) (D.rightCollapseSquare f) :=
  D.vCompOn _ _ (M.freeHomOn (F.copoint.app f)) (D.targetFreeHomOn f)

/-- The indexed form of the right-collapsed composite, to which the right unit law applies. -/
abbrev rightCollapsedVertical (f : Arrow C) :=
  D.vcomp (M.freeVerticalAlgebra f) (D.id f.right)

/-- The free-extension/pasting map whose left component proves the right counit triangle. -/
@[expose] noncomputable def rightCollapse (f : Arrow C) :
    M.toMonad.free.obj f ⟶ (D.rightCollapsedVertical f).algebra.toMonadAlgebra :=
  D.freeToComposite f ≫ (D.rightCollapseMap f).toMonadHom

/-- The unit square into the right-collapsed composite. -/
@[expose] def collapsedPointRight (f : Arrow C) : f ⟶ (D.rightCollapsedVertical f).toArrow :=
  Arrow.homMk (F.i.app f) (𝟙 f.right) (by
    change F.i.app f ≫ (F.p.app f ≫ 𝟙 f.right) = f.hom ≫ 𝟙 f.right
    calc
      F.i.app f ≫ (F.p.app f ≫ 𝟙 f.right) = (F.i.app f ≫ F.p.app f) ≫ 𝟙 f.right :=
        (Category.assoc _ _ _).symm
      _ = f.hom ≫ 𝟙 f.right := congrArg (fun k => k ≫ 𝟙 f.right) (F.fac_app (f := f)))

@[simp] lemma point_comp_rightCollapse (f : Arrow C) :
    F.point.app f ≫ (D.rightCollapse f).f = D.collapsedPointRight f := by
  have h0 := D.point_comp_freeToComposite f
  have hs : D.extensionSquare f ≫ D.rightCollapseSquare f = D.collapsedPointRight f := by
    apply Arrow.hom_ext
    · change F.i.app (Arrow.mk (F.i.app f)) ≫ F.Z.map (F.copoint.app f) = F.i.app f
      exact (F.i.naturality (F.copoint.app f)).symm.trans (Category.id_comp _)
    · change 𝟙 f.right ≫ 𝟙 f.right = 𝟙 f.right
      exact Category.id_comp _
  change F.point.app f ≫ ((D.freeToComposite f).f ≫ (D.rightCollapseMap f).toMonadHom.f) = _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun k => k ≫ (D.rightCollapseMap f).toMonadHom.f) h0).trans hs)

/-- The right counit triangle of the reconstructed first-factor comonad. -/
theorem right_counit (f : Arrow C) :
    D.comultiplication.app f ≫ F.lFun.map (F.copoint.app f) = 𝟙 _ := by
  apply Arrow.hom_ext
  · change 𝟙 f.left ≫ (F.copoint.app f).left = 𝟙 f.left
    exact Category.id_comp _
  · change (D.freeToComposite f).f.left ≫ F.Z.map (F.copoint.app f) = 𝟙 (F.Z.obj f)
    exact M.free_map_left_eq_id_of_unit (D.rightCollapsedVertical f) (D.rightCollapse f)
      (D.collapsedPointRight f) (D.comp_id (M.freeVerticalAlgebra f))
      (D.point_comp_rightCollapse f) rfl rfl

end Composition

namespace Composition

variable {F : FunctorialFactorizationData L R} {M : RightMonad F} (D : Composition M)
include D

/-- The canonical form of the universal free-extension square, with identity right component. -/
@[expose] noncomputable def freeToCompositeSquare (f : Arrow C) :
    (M.freeAlgebraOn f).toMonadAlgebra.A ⟶ (D.compositeFree f).toMonadAlgebra.A :=
  Arrow.homMk (D.freeToComposite f).f.left (𝟙 f.right) (by
    have h := (D.freeToComposite f).f.w
    rw [D.freeToComposite_right f] at h
    exact h)

/-- The canonical and raw free-extension squares agree. -/
lemma freeToCompositeSquare_eq (f : Arrow C) :
    D.freeToCompositeSquare f = (D.freeToComposite f).f := by
  apply Arrow.hom_ext
  · rfl
  · exact (D.freeToComposite_right f).symm

/-- The universal free-extension map regarded as an exact algebra morphism. -/
theorem freeToCompositeHomOn (f : Arrow C) :
    AlgebraHomOn (M.freeAlgebraOn f) (D.compositeFree f) (D.freeToCompositeSquare f) where
  comm := by
    rw [D.freeToCompositeSquare_eq]
    exact (D.freeToComposite f).h

/-- The right-associated triple of free algebras used for coassociativity. -/
abbrev rightAssocVertical (f : Arrow C) :=
  D.vcomp (M.freeVerticalAlgebra (F.lFun.obj (F.lFun.obj f)))
    (D.vcomp (M.freeVerticalAlgebra (F.lFun.obj f)) (M.freeVerticalAlgebra f))

/-- The left-associated triple of free algebras used for coassociativity. -/
abbrev leftAssocVertical (f : Arrow C) :=
  D.vcomp
    (D.vcomp (M.freeVerticalAlgebra (F.lFun.obj (F.lFun.obj f)))
      (M.freeVerticalAlgebra (F.lFun.obj f))) (M.freeVerticalAlgebra f)

/-- The square produced by pasting the free map on comultiplication with the free-extension map. -/
@[expose] noncomputable def rightAssocSquare (f : Arrow C) :
    (D.compositeFree f).toMonadAlgebra.A ⟶ (D.rightAssocVertical f).algebra.toMonadAlgebra.A :=
  Arrow.homMk (F.Z.map (D.comultiplication.app f)) (𝟙 f.right)
    (verticalComm (F.rFun.map (D.comultiplication.app f)).w (D.freeToCompositeSquare f).w)

/-- Pasting the free map on comultiplication with the free-extension map. -/
theorem rightAssocMap (f : Arrow C) :
    AlgebraHomOn (D.compositeFree f) (D.rightAssocVertical f).algebra (D.rightAssocSquare f) :=
  D.vCompOn _ _ (M.freeHomOn (D.comultiplication.app f)) (D.freeToCompositeHomOn f)

/-- The square produced by pasting the free extension at `Lf` with the identity. -/
@[expose] noncomputable def leftAssocSquare (f : Arrow C) :
    (D.compositeFree f).toMonadAlgebra.A ⟶ (D.leftAssocVertical f).algebra.toMonadAlgebra.A :=
  Arrow.homMk (D.freeToComposite (F.lFun.obj f)).f.left (𝟙 f.right)
    (verticalComm (D.freeToCompositeSquare (F.lFun.obj f)).w
      (Arrow.homMk (𝟙 (F.rFun.obj f).left) (𝟙 (F.rFun.obj f).right) (by simp)).w)

/-- Pasting the free extension at `Lf` with the identity. -/
theorem leftAssocMap (f : Arrow C) :
    AlgebraHomOn (D.compositeFree f) (D.leftAssocVertical f).algebra (D.leftAssocSquare f) :=
  D.vCompOn _ _ (D.freeToCompositeHomOn (F.lFun.obj f)) (M.idFreeHomOn f)

/-- The free-extension/pasting map for the right-associated coassociativity comparison. -/
@[expose] noncomputable def rightAssoc (f : Arrow C) :
    M.toMonad.free.obj f ⟶ (D.rightAssocVertical f).algebra.toMonadAlgebra :=
  D.freeToComposite f ≫ (D.rightAssocMap f).toMonadHom

/-- The free-extension/pasting map for the left-associated coassociativity comparison. -/
@[expose] noncomputable def leftAssoc (f : Arrow C) :
    M.toMonad.free.obj f ⟶ (D.leftAssocVertical f).algebra.toMonadAlgebra :=
  D.freeToComposite f ≫ (D.leftAssocMap f).toMonadHom

/-- The common unit square into the right-associated triple. -/
@[expose] def rightAssocPoint (f : Arrow C) : f ⟶ (D.rightAssocVertical f).toArrow :=
  Arrow.homMk (F.i.app (F.lFun.obj (F.lFun.obj f))) (𝟙 f.right) (by
    change F.i.app (Arrow.mk (F.i.app (Arrow.mk (F.i.app f)))) ≫
      (F.p.app (Arrow.mk (F.i.app (Arrow.mk (F.i.app f)))) ≫
        (F.p.app (Arrow.mk (F.i.app f)) ≫ F.p.app f)) = f.hom ≫ 𝟙 f.right
    rw [Category.comp_id]
    simp only [← Category.assoc, F.fac_app, Arrow.mk_hom])

/-- The common unit square into the left-associated triple. -/
@[expose] def leftAssocPoint (f : Arrow C) : f ⟶ (D.leftAssocVertical f).toArrow :=
  Arrow.homMk (F.i.app (F.lFun.obj (F.lFun.obj f))) (𝟙 f.right) (by
    change F.i.app (Arrow.mk (F.i.app (Arrow.mk (F.i.app f)))) ≫
      ((F.p.app (Arrow.mk (F.i.app (Arrow.mk (F.i.app f)))) ≫
        F.p.app (Arrow.mk (F.i.app f))) ≫ F.p.app f) = f.hom ≫ 𝟙 f.right
    rw [Category.comp_id]
    simp only [← Category.assoc, F.fac_app, Arrow.mk_hom])

@[simp] lemma point_comp_rightAssoc (f : Arrow C) :
    F.point.app f ≫ (D.rightAssoc f).f = D.rightAssocPoint f := by
  have h0 := D.point_comp_freeToComposite f
  have hs : D.extensionSquare f ≫ D.rightAssocSquare f = D.rightAssocPoint f := by
    apply Arrow.hom_ext
    · change F.i.app (Arrow.mk (F.i.app f)) ≫ F.Z.map (D.comultiplication.app f) =
        F.i.app (Arrow.mk (F.i.app (Arrow.mk (F.i.app f))))
      exact (F.i.naturality (D.comultiplication.app f)).symm.trans (Category.id_comp _)
    · change 𝟙 f.right ≫ 𝟙 f.right = 𝟙 f.right
      exact Category.id_comp _
  change F.point.app f ≫ ((D.freeToComposite f).f ≫ (D.rightAssocMap f).toMonadHom.f) = _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun k => k ≫ (D.rightAssocMap f).toMonadHom.f) h0).trans hs)

@[simp] lemma point_comp_leftAssoc (f : Arrow C) :
    F.point.app f ≫ (D.leftAssoc f).f = D.leftAssocPoint f := by
  have h0 := D.point_comp_freeToComposite f
  have hs : D.extensionSquare f ≫ D.leftAssocSquare f = D.leftAssocPoint f := by
    apply Arrow.hom_ext
    · change F.i.app (Arrow.mk (F.i.app f)) ≫ (D.freeToComposite (F.lFun.obj f)).f.left =
        F.i.app (Arrow.mk (F.i.app (Arrow.mk (F.i.app f))))
      have h := congrArg Arrow.Hom.left (D.point_comp_freeToComposite (F.lFun.obj f))
      change F.i.app (F.lFun.obj f) ≫ (D.freeToComposite (F.lFun.obj f)).f.left =
        F.i.app (F.lFun.obj (F.lFun.obj f)) at h
      exact h
    · change 𝟙 f.right ≫ 𝟙 f.right = 𝟙 f.right
      exact Category.id_comp _
  change F.point.app f ≫ ((D.freeToComposite f).f ≫ (D.leftAssocMap f).toMonadHom.f) = _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun k => k ≫ (D.leftAssocMap f).toMonadHom.f) h0).trans hs)

/-- Coassociativity of the reconstructed first-factor comultiplication. -/
theorem coassoc (f : Arrow C) :
    D.comultiplication.app f ≫ F.lFun.map (D.comultiplication.app f) =
      D.comultiplication.app f ≫ D.comultiplication.app (F.lFun.obj f) := by
  apply Arrow.hom_ext
  · change 𝟙 f.left ≫ 𝟙 f.left = 𝟙 f.left ≫ 𝟙 f.left
    rfl
  · change (D.freeToComposite f).f.left ≫ F.Z.map (D.comultiplication.app f) =
      (D.freeToComposite f).f.left ≫ (D.freeToComposite (F.lFun.obj f)).f.left
    exact M.free_map_left_eq_of_unit (D.rightAssocVertical f) (D.leftAssocVertical f)
      (D.rightAssoc f) (D.leftAssoc f) (D.rightAssocPoint f) (D.leftAssocPoint f)
      (D.assoc (M.freeVerticalAlgebra (F.lFun.obj (F.lFun.obj f)))
        (M.freeVerticalAlgebra (F.lFun.obj f)) (M.freeVerticalAlgebra f)).symm
      (D.point_comp_rightAssoc f) (D.point_comp_leftAssoc f) rfl rfl

end Composition

namespace Composition

variable {F : FunctorialFactorizationData L R} {M : RightMonad F} (D : Composition M)
include D

/-- The canonical square underlying the distributive law, with comultiplication and multiplication
middle maps as its two ordinary components. -/
@[expose] noncomputable def distributivityComponent (f : Arrow C) :
    (F.rFun ⋙ F.lFun).obj f ⟶ (F.lFun ⋙ F.rFun).obj f :=
  Arrow.homMk (D.comultiplication.app f).right (M.μ.app f).left (by
    have hδ := congrArg Arrow.Hom.right (D.left_counit f)
    have hμ := congrArg Arrow.Hom.left (M.left_unit f)
    exact hδ.trans hμ.symm)

@[simp] lemma distributivityComponent_left (f : Arrow C) :
    (D.distributivityComponent f).left = (D.comultiplication.app f).right := rfl

@[simp] lemma distributivityComponent_right (f : Arrow C) :
    (D.distributivityComponent f).right = (M.μ.app f).left := rfl

/-- Naturality of the canonical distributivity square follows from naturality of comultiplication
and multiplication. -/
@[expose] noncomputable def distributivity : F.rFun ⋙ F.lFun ⟶ F.lFun ⋙ F.rFun where
  app := D.distributivityComponent
  naturality f g φ := by
    apply Arrow.hom_ext
    · exact congrArg Arrow.Hom.right (D.comultiplication.naturality φ)
    · exact congrArg Arrow.Hom.left (M.μ.naturality φ)

@[simp] lemma distributivity_app (f : Arrow C) :
    D.distributivity.app f = D.distributivityComponent f := rfl

/-- Compatibility of the distributivity square with the second-factor unit. -/
theorem Δ_point (f : Arrow C) :
    F.lFun.map (F.point.app f) ≫ D.distributivity.app f = F.point.app (F.lFun.obj f) := by
  apply Arrow.hom_ext
  · change F.i.app f ≫ (D.freeToComposite f).f.left = F.i.app (Arrow.mk (F.i.app f))
    exact congrArg Arrow.Hom.left (D.point_comp_freeToComposite f)
  · exact congrArg Arrow.Hom.left (M.right_unit f)

/-- Compatibility of the distributivity square with the first-factor counit. -/
theorem Δ_copoint (f : Arrow C) :
    D.distributivity.app f ≫ F.rFun.map (F.copoint.app f) = F.copoint.app (F.rFun.obj f) := by
  apply Arrow.hom_ext
  · exact congrArg Arrow.Hom.right (D.right_counit f)
  · have h := (M.μ.app f).w
    rw [M.multiplication_right] at h
    exact h.trans (Category.comp_id (F.p.app (F.rFun.obj f)))

end Composition

namespace Composition

variable {F : FunctorialFactorizationData L R} {M : RightMonad F} (D : Composition M)
include D

/-- The indexed form of the composite of the two free algebras. -/
abbrev compositeFreeVertical (f : Arrow C) :=
  D.vcomp (M.freeVerticalAlgebra (F.lFun.obj f)) (M.freeVerticalAlgebra f)

end Composition

namespace RightMonad

variable {F : FunctorialFactorizationData L R} (M : RightMonad F)

/-- Canonical form of a free-algebra multiplication square, with identity right component. -/
@[expose] def multiplicationSquare (f : Arrow C) :
    (F.rFun ⋙ F.rFun).obj f ⟶ F.rFun.obj f :=
  Arrow.homMk (M.μ.app f).left (𝟙 f.right) (by
    have h := (M.μ.app f).w
    rw [M.multiplication_right] at h
    exact h)

/-- The canonical and raw multiplication squares agree. -/
lemma multiplicationSquare_eq (f : Arrow C) : (M.multiplicationSquare f) = M.μ.app f := by
  apply Arrow.hom_ext
  · rfl
  · exact (M.multiplication_right f).symm

/-- Multiplication as a morphism between the corresponding free algebras. -/
theorem multiplicationHomOn (f : Arrow C) :
    AlgebraHomOn (M.freeAlgebraOn (F.rFun.obj f)) (M.freeAlgebraOn f)
      ((M.multiplicationSquare f)) where
  comm := by
    rw [(M.multiplicationSquare_eq _)]
    exact M.assoc f

@[simp] lemma point_comp_multiplication (f : Arrow C) :
    F.point.app (F.rFun.obj f) ≫ (M.multiplicationSquare f) = 𝟙 (F.rFun.obj f) := by
  rw [(M.multiplicationSquare_eq _)]
  exact M.left_unit f

end RightMonad

namespace Composition

variable {F : FunctorialFactorizationData L R} {M : RightMonad F} (D : Composition M)

/-- The intermediate composite before applying multiplication at `Lf`. -/
abbrev distributivityIntermediateVertical (f : Arrow C) :=
  D.vcomp (M.freeVerticalAlgebra (F.rFun.obj (F.lFun.obj f))) (M.freeVerticalAlgebra f)

/-- Pasting `RΔf` with multiplication at `f`. -/
@[expose] noncomputable def distributivityMulIdSquare (f : Arrow C) :
    (D.compositeFree (F.rFun.obj f)).toMonadAlgebra.A ⟶
      (D.distributivityIntermediateVertical f).algebra.toMonadAlgebra.A :=
  Arrow.homMk (F.Z.map (D.distributivity.app f)) (𝟙 f.right)
    (verticalComm (F.rFun.map (D.distributivity.app f)).w ((M.multiplicationSquare f)).w)

/-- The algebra morphism obtained by pasting `RΔf` with multiplication at `f`. -/
theorem distributivityMulIdMap (f : Arrow C) :
    AlgebraHomOn (D.compositeFree (F.rFun.obj f))
      (D.distributivityIntermediateVertical f).algebra (D.distributivityMulIdSquare f) :=
  D.vCompOn (F.rFun.map (D.distributivity.app f)).w ((M.multiplicationSquare f)).w
    (M.freeHomOn (D.distributivity.app f)) ((M.multiplicationHomOn f))

/-- Pasting multiplication at `Lf` with the identity on `Rf`. -/
@[expose] def multiplicationIdSquare (f : Arrow C) :
    (D.distributivityIntermediateVertical f).algebra.toMonadAlgebra.A ⟶
      (D.compositeFree f).toMonadAlgebra.A :=
  Arrow.homMk (M.μ.app (F.lFun.obj f)).left (𝟙 f.right)
    (verticalComm ((M.multiplicationSquare (F.lFun.obj f))).w
      (Arrow.homMk (𝟙 (F.rFun.obj f).left) (𝟙 (F.rFun.obj f).right) (by simp) :
      F.rFun.obj f ⟶ F.rFun.obj f).w)

/-- The algebra morphism obtained by pasting multiplication at `Lf` with the identity. -/
theorem multiplicationIdMap (f : Arrow C) :
    AlgebraHomOn (D.distributivityIntermediateVertical f).algebra (D.compositeFree f)
      (D.multiplicationIdSquare f) :=
  D.vCompOn ((M.multiplicationSquare (F.lFun.obj f))).w
    (Arrow.homMk (𝟙 (F.rFun.obj f).left) (𝟙 (F.rFun.obj f).right) (by simp) :
      F.rFun.obj f ⟶ F.rFun.obj f).w
    ((M.multiplicationHomOn (F.lFun.obj f))) (M.idFreeHomOn f)

/-- Multiplication at `f`, followed by the free extension into the composite. -/
@[expose] noncomputable def distributivityLeftMap (f : Arrow C) :
    M.toMonad.free.obj (F.rFun.obj f) ⟶ (D.compositeFree f).toMonadAlgebra :=
  ((M.multiplicationHomOn f)).toMonadHom ≫ D.freeToComposite f

/-- The alternative free-extension/pasting path into the same composite. -/
@[expose] noncomputable def distributivityRightMap (f : Arrow C) :
    M.toMonad.free.obj (F.rFun.obj f) ⟶ (D.compositeFree f).toMonadAlgebra :=
  D.freeToComposite (F.rFun.obj f) ≫ (D.distributivityMulIdMap f).toMonadHom ≫
    (D.multiplicationIdMap f).toMonadHom

@[simp] lemma point_comp_distributivityLeftMap (f : Arrow C) :
    F.point.app (F.rFun.obj f) ≫ (D.distributivityLeftMap f).f =
      D.freeToCompositeSquare f := by
  have h0 := (M.point_comp_multiplication f)
  change F.point.app (F.rFun.obj f) ≫
    ((M.multiplicationSquare f) ≫ (D.freeToComposite f).f) = _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun k => k ≫ (D.freeToComposite f).f) h0).trans
      ((Category.id_comp _).trans (D.freeToCompositeSquare_eq f).symm))

@[simp] lemma point_comp_distributivityRightMap (f : Arrow C) :
    F.point.app (F.rFun.obj f) ≫ (D.distributivityRightMap f).f =
      D.freeToCompositeSquare f := by
  have h0 := D.point_comp_freeToComposite (F.rFun.obj f)
  have hs : D.extensionSquare (F.rFun.obj f) ≫ D.distributivityMulIdSquare f ≫
      D.multiplicationIdSquare f = D.freeToCompositeSquare f := by
    apply Arrow.hom_ext
    · change F.i.app (F.lFun.obj (F.rFun.obj f)) ≫ F.Z.map (D.distributivity.app f) ≫
        (M.μ.app (F.lFun.obj f)).left = (D.freeToComposite f).f.left
      have hi := F.i.naturality (D.distributivity.app f)
      have hμ := congrArg Arrow.Hom.left (M.left_unit (F.lFun.obj f))
      change F.i.app (F.rFun.obj (F.lFun.obj f)) ≫ (M.μ.app (F.lFun.obj f)).left =
        𝟙 (F.rFun.obj (F.lFun.obj f)).left at hμ
      have hstep : (F.i.app ((F.rFun ⋙ F.lFun).obj f) ≫
          F.Z.map (D.distributivity.app f)) ≫ (M.μ.app (F.lFun.obj f)).left =
          (D.distributivity.app f).left := by
        calc
          (F.i.app ((F.rFun ⋙ F.lFun).obj f) ≫ F.Z.map (D.distributivity.app f)) ≫
              (M.μ.app (F.lFun.obj f)).left =
              ((D.distributivity.app f).left ≫ F.i.app (F.rFun.obj (F.lFun.obj f))) ≫
                (M.μ.app (F.lFun.obj f)).left :=
            congrArg (fun k => k ≫ (M.μ.app (F.lFun.obj f)).left) hi.symm
          _ = (D.distributivity.app f).left ≫
              (F.i.app (F.rFun.obj (F.lFun.obj f)) ≫ (M.μ.app (F.lFun.obj f)).left) :=
            Category.assoc _ _ _
          _ = (D.distributivity.app f).left ≫ 𝟙 (F.rFun.obj (F.lFun.obj f)).left :=
            congrArg (fun k => (D.distributivity.app f).left ≫ k) hμ
          _ = (D.distributivity.app f).left := Category.comp_id _
      have hleft : (D.distributivity.app f).left = (D.freeToComposite f).f.left :=
        D.distributivityComponent_left f
      exact (Category.assoc _ _ _).symm.trans (hstep.trans hleft)
    · change 𝟙 f.right ≫ 𝟙 f.right ≫ 𝟙 f.right = 𝟙 f.right
      rw [Category.id_comp, Category.id_comp]
  change F.point.app (F.rFun.obj f) ≫
    ((D.freeToComposite (F.rFun.obj f)).f ≫ D.distributivityMulIdSquare f ≫
      D.multiplicationIdSquare f) = _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun k => k ≫ D.distributivityMulIdSquare f ≫
      D.multiplicationIdSquare f) h0).trans hs)

/-- The common scalar identity underlying both higher distributive-law equations. -/
theorem distributivity_middle (f : Arrow C) :
    (M.μ.app f).left ≫ (D.comultiplication.app f).right =
      (D.comultiplication.app (F.rFun.obj f)).right ≫
        F.Z.map (D.distributivity.app f) ≫ (M.μ.app (F.lFun.obj f)).left := by
  have h := M.free_map_left_eq_of_unit (D.compositeFreeVertical f) (D.compositeFreeVertical f)
    (D.distributivityLeftMap f) (D.distributivityRightMap f)
    (D.freeToCompositeSquare f) (D.freeToCompositeSquare f) rfl
    (D.point_comp_distributivityLeftMap f) (D.point_comp_distributivityRightMap f) rfl rfl
  change ((M.multiplicationSquare f)).left ≫ (D.freeToComposite f).f.left =
    (D.freeToComposite (F.rFun.obj f)).f.left ≫ (D.distributivityMulIdSquare f).left ≫
      (D.multiplicationIdSquare f).left at h
  change (M.μ.app f).left ≫ (D.comultiplication.app f).right =
    (D.comultiplication.app (F.rFun.obj f)).right ≫
      F.Z.map (D.distributivity.app f) ≫ (M.μ.app (F.lFun.obj f)).left at h
  exact h

/-- Compatibility of the distributivity square with multiplication. -/
theorem Δ_μ (f : Arrow C) :
    F.lFun.map (M.μ.app f) ≫ D.distributivity.app f =
      D.distributivity.app (F.rFun.obj f) ≫ F.rFun.map (D.distributivity.app f) ≫
        M.μ.app (F.lFun.obj f) := by
  apply Arrow.hom_ext
  · exact D.distributivity_middle f
  · have h : F.Z.map (M.μ.app f) ≫ (M.μ.app f).left =
        (M.μ.app (F.rFun.obj f)).left ≫ (M.μ.app f).left := congrArg Arrow.Hom.left (M.assoc f)
    have hi := h.trans (Category.comp_id
      ((M.μ.app (F.rFun.obj f)).left ≫ (M.μ.app f).left)).symm |>.trans (Category.assoc _ _ _)
    simpa only [Arrow.comp_left, Arrow.comp_right, lFun_map_right, rFun_map_left,
      rFun_map_right, distributivity_app, distributivityComponent_right,
      M.multiplication_right, rFun_obj_left, rFun_obj_right, lFun_obj_left, lFun_obj_right,
      Functor.comp_obj, Category.assoc] using hi

/-- Compatibility of the distributivity square with comultiplication. -/
theorem Δ_δ (f : Arrow C) :
    D.distributivity.app f ≫ F.rFun.map (D.comultiplication.app f) =
      D.comultiplication.app (F.rFun.obj f) ≫ F.lFun.map (D.distributivity.app f) ≫
        D.distributivity.app (F.lFun.obj f) := by
  apply Arrow.hom_ext
  · have h := congrArg Arrow.Hom.right (D.coassoc f)
    simpa only [Arrow.comp_left, Arrow.comp_right, lFun_map_left, lFun_map_right,
      rFun_map_left, comultiplication_app, comultiplicationComponent_left,
      comultiplicationComponent_right, distributivity_app, distributivityComponent_left,
      rFun_obj_left, rFun_obj_right, lFun_obj_left, lFun_obj_right, Functor.comp_obj,
      Category.id_comp, Category.assoc] using h
  · exact D.distributivity_middle f

end Composition

namespace Composition

variable {F : FunctorialFactorizationData L R} {M : RightMonad F} (D : Composition M)
include D

/-- Bourke--Garner Proposition 4: extend the given second-factor monad to a genuine algebraic weak
factorization system using vertical composition of its algebras. -/
@[expose] noncomputable def toAlgebraicWFS : AlgebraicWFS L R where
  fact := F
  δ := D.comultiplication
  μ := M.μ
  left_counit := D.left_counit
  right_counit := D.right_counit
  coassoc := D.coassoc
  left_unit := M.left_unit
  right_unit := M.right_unit
  assoc := M.assoc
  Δ := D.distributivity
  Δ_left f := D.distributivityComponent_left f
  Δ_right f := D.distributivityComponent_right f
  Δ_point := D.Δ_point
  Δ_copoint := D.Δ_copoint
  Δ_μ := D.Δ_μ
  Δ_δ := D.Δ_δ

@[simp] lemma toAlgebraicWFS_fact : D.toAlgebraicWFS.fact = F := rfl
@[simp] lemma toAlgebraicWFS_δ : D.toAlgebraicWFS.δ = D.comultiplication := rfl
@[simp] lemma toAlgebraicWFS_μ : D.toAlgebraicWFS.μ = M.μ := rfl
@[simp] lemma toAlgebraicWFS_Δ : D.toAlgebraicWFS.Δ = D.distributivity := rfl

/-- The reconstructed second-factor monad is exactly the input monad. -/
theorem toAlgebraicWFS_toMonad : D.toAlgebraicWFS.toMonad = M.toMonad := rfl

/-- The reconstructed first-factor comonad has the constructed natural comultiplication. -/
theorem toAlgebraicWFS_toComonad : D.toAlgebraicWFS.toComonad =
    { toFunctor := F.lFun, ε := F.copoint, δ := D.comultiplication,
      coassoc := D.coassoc, left_counit := D.left_counit, right_counit := D.right_counit } := rfl

end Composition

end CategoryTheory.MorphismProperty.AlgebraicWFS.Prop4
