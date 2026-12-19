/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Functor
public import TauCeti.CategoryTheory.DoubleCategory.CommutativeSquares

/-!
# The category of vertical arrows and squares

A strict double category has a category whose objects are its vertical arrows and whose morphisms
are its cells, composed by horizontal pasting. A strict double functor into commutative squares
then induces a functor to the ordinary arrow category. This is the arrow-level functor used in the
recognition theorem for algebraic weak factorization systems; it is not the functor `vFunctor`
between the two vertical edge categories.

The source and target identity-square predicates record the two orientations of the distinguished
cells in the recognition theorem.
-/

@[expose] public section

universe s u v w

namespace TauCeti.StrictDoubleCategory

open CategoryTheory TauCeti DoubleCategoryStruct

variable {C : Type u} [Category.{v} C] {V : Category.{w} C}
  {D : StrictDoubleCategory.{s} C (inferInstance : Category.{v} C) V}

/-- A vertical arrow of a strict double category, with its two endpoints bundled. -/
structure VerticalArrow (D : StrictDoubleCategory.{s} C (inferInstance : Category.{v} C) V) where
  /-- The source of the vertical arrow. -/
  src : C
  /-- The target of the vertical arrow. -/
  tgt : C
  /-- The underlying vertical edge. -/
  hom : Edge V src tgt

namespace VerticalArrow

/-- The identity vertical edge as an object of the vertical-arrow category. -/
@[simps]
def id (a : C) : VerticalArrow D where
  src := a
  tgt := a
  hom := edgeId V a

end VerticalArrow

/-- A morphism of vertical arrows: a cell together with its horizontal source and target. -/
structure Square (D : StrictDoubleCategory.{s} C (inferInstance : Category.{v} C) V)
    (f g : VerticalArrow D) where
  /-- The horizontal arrow on the top boundary. -/
  top : Edge (inferInstance : Category.{v} C) f.src g.src
  /-- The horizontal arrow on the bottom boundary. -/
  bottom : Edge (inferInstance : Category.{v} C) f.tgt g.tgt
  /-- The structured cell with the specified boundaries. -/
  cell : D.Cell top bottom f.hom g.hom

namespace Square

variable {f g : VerticalArrow D}

/-- The horizontal identity cell as a morphism in the vertical-arrow category. -/
@[simps]
def id (f : VerticalArrow D) : Square D f f where
  top := edgeId (inferInstance : Category.{v} C) f.src
  bottom := edgeId (inferInstance : Category.{v} C) f.tgt
  cell := D.hId f.hom

/-- Horizontal pasting of squares. -/
@[simps]
def comp {f g h : VerticalArrow D} (α : Square D f g) (β : Square D g h) :
    Square D f h where
  top := edgeComp (inferInstance : Category.{v} C) α.top β.top
  bottom := edgeComp (inferInstance : Category.{v} C) α.bottom β.bottom
  cell := D.hComp α.cell β.cell

/-- Square equality from equality of its horizontal components and heterogeneous equality of
its cells. -/
@[ext]
theorem ext {α β : Square D f g} (htop : α.top = β.top)
    (hbottom : α.bottom = β.bottom) (hcell : α.cell ≍ β.cell) : α = β := by
  cases α
  cases β
  cases htop
  cases hbottom
  cases eq_of_heq hcell
  rfl

/-- Horizontal pasting respects heterogeneous equality of cells. -/
theorem comp_heq {f g h f' g' h' : VerticalArrow D}
    (hf : f = f') (hg : g = g') (hh : h = h')
    {α : Square D f g} {α' : Square D f' g'} {β : Square D g h} {β' : Square D g' h'}
    (hα : α ≍ α') (hβ : β ≍ β') : comp α β ≍ comp α' β' := by
  cases hf
  cases hg
  cases hh
  cases eq_of_heq hα
  cases eq_of_heq hβ
  rfl

end Square

/-- The category of vertical arrows and squares, with composition given by horizontal pasting.
The category laws are the unit and associativity laws for horizontal pasting. -/
@[instance_reducible]
def verticalArrowCategory : Category.{max v s} (VerticalArrow D) where
  Hom := Square D
  id := Square.id
  comp := Square.comp
  id_comp α := by
    apply Square.ext
    · simpa only [Square.id_top, Square.comp_top] using Category.id_comp α.top
    · simpa only [Square.id_bottom, Square.comp_bottom] using Category.id_comp α.bottom
    · simpa only [Square.id, Square.comp] using
        (heq_of_eq (D.hId_hComp α.cell)).trans
          (DoubleCategoryStruct.Cell.cast_heq _ _ _ _ _)
  comp_id α := by
    apply Square.ext
    · simpa only [Square.id_top, Square.comp_top] using Category.comp_id α.top
    · simpa only [Square.id_bottom, Square.comp_bottom] using Category.comp_id α.bottom
    · simpa only [Square.id, Square.comp] using
        (heq_of_eq (D.hComp_hId α.cell)).trans
          (DoubleCategoryStruct.Cell.cast_heq _ _ _ _ _)
  assoc α β γ := by
    apply Square.ext
    · simpa only [Square.comp_top] using Category.assoc α.top β.top γ.top
    · simpa only [Square.comp_bottom] using Category.assoc α.bottom β.bottom γ.bottom
    · simpa only [Square.comp] using
        (heq_of_eq (D.hComp_assoc α.cell β.cell γ.cell)).trans
          (DoubleCategoryStruct.Cell.cast_heq _ _ _ _ _)

@[simp] theorem verticalArrowCategory_id_top (f : VerticalArrow D) :
    (@CategoryStruct.id _ (verticalArrowCategory (D := D)).toCategoryStruct f).top =
      edgeId (inferInstance : Category.{v} C) f.src := rfl

@[simp] theorem verticalArrowCategory_id_bottom (f : VerticalArrow D) :
    (@CategoryStruct.id _ (verticalArrowCategory (D := D)).toCategoryStruct f).bottom =
      edgeId (inferInstance : Category.{v} C) f.tgt := rfl

@[simp] theorem verticalArrowCategory_comp_top {f g h : VerticalArrow D}
    (α : Square D f g) (β : Square D g h) :
    (@CategoryStruct.comp _ (verticalArrowCategory (D := D)).toCategoryStruct f g h α β).top =
      edgeComp (inferInstance : Category.{v} C) α.top β.top := rfl

@[simp] theorem verticalArrowCategory_comp_bottom {f g h : VerticalArrow D}
    (α : Square D f g) (β : Square D g h) :
    (@CategoryStruct.comp _ (verticalArrowCategory (D := D)).toCategoryStruct f g h α β).bottom =
      edgeComp (inferInstance : Category.{v} C) α.bottom β.bottom := rfl

/-- The distinguished square from a vertical arrow to the identity on its target. Its top edge
is the underlying ordinary morphism supplied for that structured vertical arrow. -/
def TargetIdentitySquare (D : StrictDoubleCategory.{s} C (inferInstance : Category.{v} C) V)
    (vHom : {a b : C} → Edge V a b → Edge (inferInstance : Category.{v} C) a b)
    (f : VerticalArrow D) :=
  D.Cell (vHom f.hom) (edgeId (inferInstance : Category.{v} C) f.tgt) f.hom
    (edgeId V f.tgt)

/-- The distinguished square from the identity on a vertical arrow's source to that arrow. Its
bottom edge is the underlying ordinary morphism supplied for that structured vertical arrow. -/
def SourceIdentitySquare (D : StrictDoubleCategory.{s} C (inferInstance : Category.{v} C) V)
    (vHom : {a b : C} → Edge V a b → Edge (inferInstance : Category.{v} C) a b)
    (f : VerticalArrow D) :=
  D.Cell (edgeId (inferInstance : Category.{v} C) f.src) (vHom f.hom)
    (edgeId V f.src) f.hom

/-- Every target identity square on an identity vertical arrow is witnessed by a horizontal
identity cell when its underlying ordinary morphism is the ordinary identity. -/
def targetIdentitySquare_id
    {vHom : {a b : C} → Edge V a b → Edge (inferInstance : Category.{v} C) a b} (a : C)
    (h : vHom (edgeId V a) = edgeId (inferInstance : Category.{v} C) a) :
    TargetIdentitySquare D vHom (VerticalArrow.id a) :=
  DoubleCategoryStruct.Cell.cast h.symm rfl rfl rfl (D.hId (edgeId V a))

/-- Every source identity square on an identity vertical arrow is witnessed by a horizontal
identity cell when its underlying ordinary morphism is the ordinary identity. -/
def sourceIdentitySquare_id
    {vHom : {a b : C} → Edge V a b → Edge (inferInstance : Category.{v} C) a b} (a : C)
    (h : vHom (edgeId V a) = edgeId (inferInstance : Category.{v} C) a) :
    SourceIdentitySquare D vHom (VerticalArrow.id a) :=
  DoubleCategoryStruct.Cell.cast rfl h.symm rfl rfl (D.hId (edgeId V a))

/-- Right-connectedness: every vertical arrow has its distinguished square to the identity on
its target. -/
def HasTargetIdentitySquares (D : StrictDoubleCategory.{s} C
    (inferInstance : Category.{v} C) V)
    (vHom : {a b : C} → Edge V a b → Edge (inferInstance : Category.{v} C) a b) : Prop :=
  ∀ f : VerticalArrow D, Nonempty (TargetIdentitySquare D vHom f)

/-- Left-connectedness: every vertical arrow has its distinguished square from the identity on
its source. -/
def HasSourceIdentitySquares (D : StrictDoubleCategory.{s} C
    (inferInstance : Category.{v} C) V)
    (vHom : {a b : C} → Edge V a b → Edge (inferInstance : Category.{v} C) a b) : Prop :=
  ∀ f : VerticalArrow D, Nonempty (SourceIdentitySquare D vHom f)

end TauCeti.StrictDoubleCategory

namespace TauCeti.StrictDoubleFunctor

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct

variable {C : Type u} [Category.{v} C] {V : Category.{w} C}
  {D : StrictDoubleCategory.{s} C (inferInstance : Category.{v} C) V}
  (U : StrictDoubleFunctor D (commutativeSquares C))

local instance : Category.{max v s} (VerticalArrow D) := verticalArrowCategory (D := D)

/-- The underlying ordinary arrow of a structured vertical arrow. -/
def underlyingArrowObj (f : VerticalArrow D) : Arrow C :=
  Arrow.mk (U.vMap f.hom)

/-- The underlying commutative square of a structured square. -/
def underlyingArrowMap {f g : VerticalArrow D} (α : Square D f g) :
    underlyingArrowObj U f ⟶ underlyingArrowObj U g :=
  Arrow.homMk (U.hMap α.top) (U.hMap α.bottom)
    (commutativeSquares.w (U.map α.cell))

@[simp] theorem underlyingArrowMap_left {f g : VerticalArrow D} (α : Square D f g) :
    (underlyingArrowMap U α).left = U.hMap α.top := rfl

@[simp] theorem underlyingArrowMap_right {f g : VerticalArrow D} (α : Square D f g) :
    (underlyingArrowMap U α).right = U.hMap α.bottom := rfl

/-- The arrow-level functor on vertical arrows and squares induced by a strict double functor into
commutative squares. -/
def underlyingArrowFunctor : VerticalArrow D ⥤ Arrow C where
  obj := underlyingArrowObj U
  map := underlyingArrowMap U
  map_id f := Arrow.hom_ext _ _ (U.hMap_id f.src) (U.hMap_id f.tgt)
  map_comp α β := Arrow.hom_ext _ _ (U.hMap_comp α.top β.top)
    (U.hMap_comp α.bottom β.bottom)

@[simp] theorem underlyingArrowFunctor_obj (f : VerticalArrow D) :
    (underlyingArrowFunctor U).obj f = underlyingArrowObj U f := rfl

@[simp] theorem underlyingArrowFunctor_obj_hom (f : VerticalArrow D) :
    ((underlyingArrowFunctor U).obj f).hom = U.vMap f.hom := rfl

@[simp] theorem underlyingArrowFunctor_map {f g : VerticalArrow D} (α : Square D f g) :
    (underlyingArrowFunctor U).map α = underlyingArrowMap U α := rfl

end TauCeti.StrictDoubleFunctor
