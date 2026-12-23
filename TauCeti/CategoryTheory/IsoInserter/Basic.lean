/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic

/-!
# Iso-inserter categories

The iso-inserter of two parallel functors `P Q : H ⥤ G` is the category of pairs
`(h, e)`, where `h : H` and `e : P.obj h ≅ Q.obj h`. A morphism is a morphism of
the underlying objects which is compatible with the two structural isomorphisms.

The projection has a canonical section when `P = Q`, given by the identity
isomorphism. It is not generally an equivalence: distinct automorphisms can give
distinct iso-inserter objects on the same underlying object.
-/

@[expose] public section

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

variable {H : Type u₁} {G : Type u₂} [Category.{v₁} H] [Category.{v₂} G]

/-- The iso-inserter of `P Q : H ⥤ G`: objects are pairs `(h, P.obj h ≅ Q.obj h)`. -/
structure IsoInserter (P Q : H ⥤ G) where
  /-- The underlying object. -/
  obj : H
  /-- The structural isomorphism. -/
  iso : P.obj obj ≅ Q.obj obj

namespace IsoInserter

variable {P Q : H ⥤ G}

/-- A morphism of iso-inserter objects is a compatible morphism of underlying objects. -/
@[ext] structure Hom (X Y : IsoInserter P Q) where
  /-- The underlying morphism. -/
  hom : X.obj ⟶ Y.obj
  /-- Compatibility with the structural isomorphisms. -/
  comm : P.map hom ≫ Y.iso.hom = X.iso.hom ≫ Q.map hom := by cat_disch

/-- The category structure on an iso-inserter. -/
@[simps id_hom]
instance : Category (IsoInserter P Q) where
  Hom := Hom
  id X := { hom := 𝟙 X.obj }
  comp f g :=
    { hom := f.hom ≫ g.hom
      comm := by
        simp only [Functor.map_comp, Category.assoc]
        rw [g.comm, ← Category.assoc, f.comm, Category.assoc] }
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

@[simp, reassoc]
lemma comp_hom {X Y Z : IsoInserter P Q} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

@[reassoc (attr := simp)]
lemma comm {X Y : IsoInserter P Q} (f : X ⟶ Y) :
    P.map f.hom ≫ Y.iso.hom = X.iso.hom ≫ Q.map f.hom := f.comm

/-- Extensionality for iso-inserter morphisms. -/
@[ext] lemma hom_ext {X Y : IsoInserter P Q} {f g : X ⟶ Y}
    (h : f.hom = g.hom) : f = g := Hom.ext h

variable (P Q)

/-- The projection from an iso-inserter to its underlying category. -/
@[simps] def proj : IsoInserter P Q ⥤ H where
  obj X := X.obj
  map f := f.hom

instance faithful_proj : (proj P Q).Faithful where
  map_injective h := hom_ext h

/-- The structural isomorphisms form a natural isomorphism between the two inserted functors. -/
def τ : proj P Q ⋙ P ≅ proj P Q ⋙ Q :=
  NatIso.ofComponents (fun X ↦ X.iso) (fun f ↦ f.comm)

variable {P Q}

/-- Construct an isomorphism of iso-inserter objects from a compatible underlying isomorphism. -/
@[simps!] def mkIso {X Y : IsoInserter P Q} (e : X.obj ≅ Y.obj)
    (he : P.map e.hom ≫ Y.iso.hom = X.iso.hom ≫ Q.map e.hom := by cat_disch) : X ≅ Y where
  hom := ⟨e.hom, he⟩
  inv := ⟨e.inv, by simpa using P.map e.inv ≫= he.symm =≫ Q.map e.inv⟩

instance {X Y : IsoInserter P Q} (f : X ⟶ Y) [IsIso f] : IsIso f.hom :=
  (proj P Q).map_isIso f

@[simp, push ←]
lemma inv_hom {X Y : IsoInserter P Q} (f : X ⟶ Y) [IsIso f] :
    (inv f).hom = inv f.hom := by
  apply IsIso.eq_inv_of_hom_inv_id
  simp [← comp_hom]

instance reflectsIsomorphisms_proj : (proj P Q).ReflectsIsomorphisms where
  reflects f _ := by
    let _ : IsIso f.hom := inferInstanceAs (IsIso ((proj P Q).map f))
    have hf : f = (mkIso (asIso f.hom) (by simp)).hom := hom_ext rfl
    rw [hf]
    infer_instance

lemma isIso_iff {X Y : IsoInserter P Q} (f : X ⟶ Y) :
    IsIso f ↔ IsIso f.hom :=
  (isIso_iff_of_reflects_iso f (proj P Q)).symm

variable (P)

/-- The canonical section of the projection of a self-iso-inserter, using identity isomorphisms. -/
@[simps] def self : H ⥤ IsoInserter P P where
  obj h := ⟨h, Iso.refl _⟩
  map f := { hom := f }
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

/-- The canonical self-iso-inserter section is a section of the projection. -/
@[simp] lemma self_comp_proj : self P ⋙ proj P P = 𝟭 H := rfl

end IsoInserter

end CategoryTheory
