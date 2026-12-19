/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import ComonadicPresentation

/-!
# Reindexing vertical arrows and squares in coalgebra recognition

Endpoint equalities reindex total arrows and their cells while preserving heterogeneous equality.
The construction uses only the original strict double category, not any monad or coalgebra type.
-/

@[expose] public section

universe s v u w

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition

open CategoryTheory
open TauCeti StrictDoubleCategory DoubleCategoryStruct

variable {C : Type u} (H : Category.{v} C) (V : Category.{w} C)
  {D : StrictDoubleCategory.{s} C H V}

/-- Equality transport in the original vertical edge category. -/
abbrev vcast {X Y : C} (h : X = Y) : Edge V X Y :=
  @eqToHom C V.toCategoryStruct X Y h

/-- Reindex a vertical arrow to equal endpoints, retaining its original structured edge. -/
def VerticalArrow.reendpoint (f : VerticalArrow D) {X Y : C}
    (hX : f.src = X) (hY : f.tgt = Y) : VerticalArrow D where
  src := X
  tgt := Y
  hom := edgeComp V (edgeComp V (vcast V hX.symm) f.hom) (vcast V hY)

@[simp] lemma VerticalArrow.reendpoint_src (f : VerticalArrow D) {X Y : C}
    (hX : f.src = X) (hY : f.tgt = Y) : (VerticalArrow.reendpoint H V f hX hY).src = X := rfl

@[simp] lemma VerticalArrow.reendpoint_tgt (f : VerticalArrow D) {X Y : C}
    (hX : f.src = X) (hY : f.tgt = Y) : (VerticalArrow.reendpoint H V f hX hY).tgt = Y := rfl

/-- Reindexing a vertical arrow does not change it as an object of its total category. -/
theorem VerticalArrow.reendpoint_eq (f : VerticalArrow D) {X Y : C}
    (hX : f.src = X) (hY : f.tgt = Y) : VerticalArrow.reendpoint H V f hX hY = f := by
  cases hX
  cases hY
  cases f
  simp [VerticalArrow.reendpoint, vcast]

/-- Reindex a square along vertical-object equalities and heterogeneous horizontal boundaries. -/
def Square.reindex {f g f' g' : VerticalArrow D} (hf : f = f') (hg : g = g')
    (α : Square D f g) {p : Edge H f'.src g'.src} {q : Edge H f'.tgt g'.tgt}
    (hp : α.top ≍ p) (hq : α.bottom ≍ q) : Square D f' g' := by
  cases hf
  cases hg
  cases eq_of_heq hp
  cases eq_of_heq hq
  exact α

/-- The reindexed square is heterogeneously the original structured square. -/
theorem Square.reindex_heq {f g f' g' : VerticalArrow D} (hf : f = f') (hg : g = g')
    (α : Square D f g) {p : Edge H f'.src g'.src} {q : Edge H f'.tgt g'.tgt}
    (hp : α.top ≍ p) (hq : α.bottom ≍ q) :
    Square.reindex H V hf hg α hp hq ≍ α := by
  cases hf
  cases hg
  cases eq_of_heq hp
  cases eq_of_heq hq
  rfl

@[simp] theorem Square.reindex_top {f g f' g' : VerticalArrow D}
    (hf : f = f') (hg : g = g') (α : Square D f g)
    {p : Edge H f'.src g'.src} {q : Edge H f'.tgt g'.tgt}
    (hp : α.top ≍ p) (hq : α.bottom ≍ q) :
    (Square.reindex H V hf hg α hp hq).top = p := by
  cases hf
  cases hg
  cases eq_of_heq hp
  cases eq_of_heq hq
  rfl

@[simp] theorem Square.reindex_bottom {f g f' g' : VerticalArrow D}
    (hf : f = f') (hg : g = g') (α : Square D f g)
    {p : Edge H f'.src g'.src} {q : Edge H f'.tgt g'.tgt}
    (hp : α.top ≍ p) (hq : α.bottom ≍ q) :
    (Square.reindex H V hf hg α hp hq).bottom = q := by
  cases hf
  cases hg
  cases eq_of_heq hp
  cases eq_of_heq hq
  rfl

end CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition
