/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Inserter.Basic
public import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Iso-inserters

The iso-inserter of two parallel functors `P Q : H ⥤ G` is the category whose objects are pairs
of an object `h : H` and an isomorphism `P.obj h ≅ Q.obj h`. A morphism is a morphism of the
underlying objects which commutes with the forward structure isomorphisms.

The forgetful functor to the ordinary inserter is fully faithful. The identity iso-inserter has an
explicit object over every object of `H`; in particular, `discreteUnit` is concrete non-vacuity
evidence for the definition.
-/

@[expose] public section

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

variable {H : Type u₁} {G : Type u₂} [Category.{v₁} H] [Category.{v₂} G]

/-- The iso-inserter: objects are pairs `(h, P.obj h ≅ Q.obj h)`. -/
structure IsoInserter (P Q : H ⥤ G) where
  /-- The underlying object. -/
  obj : H
  /-- The structure isomorphism. -/
  iso : P.obj obj ≅ Q.obj obj

namespace IsoInserter

variable {P Q : H ⥤ G}

/-- A morphism of iso-inserter objects is a compatible morphism of their underlying objects. -/
@[ext] structure Hom (X Y : IsoInserter P Q) where
  /-- The underlying morphism. -/
  hom : X.obj ⟶ Y.obj
  /-- Compatibility with the forward structure isomorphisms. -/
  comm : P.map hom ≫ Y.iso.hom = X.iso.hom ≫ Q.map hom := by cat_disch

instance : Category (IsoInserter P Q) where
  Hom := Hom
  id _ := { hom := 𝟙 _ }
  comp f g :=
    { hom := f.hom ≫ g.hom
      comm := by
        simp only [Functor.map_comp, Category.assoc]
        rw [g.comm, ← Category.assoc, f.comm, Category.assoc] }
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

@[simp] lemma id_hom {X : IsoInserter P Q} : (𝟙 X : X ⟶ X).hom = 𝟙 X.obj := rfl

@[simp, reassoc] lemma comp_hom {X Y Z : IsoInserter P Q} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Two iso-inserter morphisms agree when their underlying morphisms agree. -/
lemma hom_ext {X Y : IsoInserter P Q} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- The forward compatibility square of an iso-inserter morphism. -/
@[reassoc] lemma comm {X Y : IsoInserter P Q} (f : X ⟶ Y) :
    P.map f.hom ≫ Y.iso.hom = X.iso.hom ≫ Q.map f.hom := f.comm

/-- The inverse compatibility square follows from the forward one. -/
@[reassoc] lemma comm_inv {X Y : IsoInserter P Q} (f : X ⟶ Y) :
    Q.map f.hom ≫ Y.iso.inv = X.iso.inv ≫ P.map f.hom := by
  simpa using (X.iso.inv ≫= f.comm =≫ Y.iso.inv).symm

variable (P Q)

/-- The projection from an iso-inserter to its underlying category. -/
@[implicit_reducible, simps] def proj : IsoInserter P Q ⥤ H where
  obj X := X.obj
  map f := f.hom

instance : (proj P Q).Faithful where map_injective := hom_ext

/-- The structure isomorphisms form a natural isomorphism between the two projected functors. -/
@[simps!] def τ : proj P Q ⋙ P ≅ proj P Q ⋙ Q :=
  NatIso.ofComponents (fun X => X.iso) (fun f => f.comm)

variable {P Q}

/-- Construct an iso-inserter isomorphism from a compatible isomorphism of underlying objects. -/
@[simps!] def mkIso {X Y : IsoInserter P Q} (e : X.obj ≅ Y.obj)
    (comm : P.map e.hom ≫ Y.iso.hom = X.iso.hom ≫ Q.map e.hom := by cat_disch) : X ≅ Y where
  hom := ⟨e.hom, comm⟩
  inv := ⟨e.inv, by simpa using P.map e.inv ≫= comm.symm =≫ Q.map e.inv⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

/-- Forget that the structure morphism of an iso-inserter object is invertible. -/
@[simps] def toInserter : IsoInserter P Q ⥤ Inserter P Q where
  obj X := { obj := X.obj, hom := X.iso.hom }
  map f := { hom := f.hom, comm := f.comm }

/-- The forgetful functor to the ordinary inserter is fully faithful. -/
def fullyFaithfulToInserter : (toInserter (P := P) (Q := Q)).FullyFaithful where
  preimage f := { hom := f.hom, comm := f.comm }
  map_preimage _ := rfl
  preimage_map _ := rfl

instance : (toInserter (P := P) (Q := Q)).Full := fullyFaithfulToInserter.full
instance : (toInserter (P := P) (Q := Q)).Faithful := fullyFaithfulToInserter.faithful

/-- An object equipped with the identity structure isomorphism in the identity iso-inserter. -/
def idObj (X : H) : IsoInserter (𝟭 H) (𝟭 H) where
  obj := X
  iso := Iso.refl X

@[simp] lemma idObj_obj (X : H) : (idObj X).obj = X := rfl

/-- The identity iso-inserter over the one-object discrete category is inhabited. -/
def discreteUnit : IsoInserter (𝟭 (Discrete PUnit)) (𝟭 (Discrete PUnit)) :=
  idObj (Discrete.mk PUnit.unit)

end IsoInserter

end CategoryTheory
