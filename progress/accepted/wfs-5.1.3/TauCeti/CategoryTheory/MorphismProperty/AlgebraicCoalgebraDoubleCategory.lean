/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicCoalgebraDoubleComposition
public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicCoalgebraDoubleReconstruction
public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicCoalgebraDoubleAssembly

/-!
# The strict double category of coalgebra arrows

For an arbitrary algebraic weak factorization system, full first-factor coalgebras form the
vertical edges of a strict double category over the base category. Vertical composition is the
reconstructed two-step lifting operation, and cells are fixed-boundary commutative squares
compatible with the coalgebra structures. All coherence and reconstruction inputs to the generic
assembly are proved here from the full coalgebra structure; none is an additional hypothesis.
-/

public section

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraArrow

open CategoryTheory
open FunctorialFactorizationData
open TauCeti StrictDoubleCategory DoubleCategoryStruct

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  (A : AlgebraicWFS L R)

namespace Cell

/-- Vertical pasting of compatible cells between full coalgebra arrows. -/

theorem vComp {a b c d e f : C} {p : a ⟶ b} {q : c ⟶ d} {r : e ⟶ f}
    {l : CoalgebraArrow A a c} {m : CoalgebraArrow A b d}
    {n : CoalgebraArrow A c e} {t : CoalgebraArrow A d f}
    (α : Cell A p q l m) (β : Cell A q r n t) :
    Cell A p r (comp A l n) (comp A m t) :=
  vCompOfRoundtrip A (fun o h ↦ ofCoalgebraArrow_ofLiftOperation A o h)
    (coherentSelf_compOperation A l n) (coherentSelf_compOperation A m t) α β

end Cell

/-- Left unitality of the reconstructed composite, without a coherence premise. -/
theorem idComp {X Y : C} (f : CoalgebraArrow A X Y) :
    compOfCoherent A (identityCoalgebra A X) f
      (coherentSelf_compOperation A (identityCoalgebra A X) f) = f :=
  id_comp_ofLiftOperation A f (coherentSelf_compOperation A (identityCoalgebra A X) f)

/-- Right unitality of the reconstructed composite, without a coherence premise. -/
theorem compId {X Y : C} (f : CoalgebraArrow A X Y) :
    compOfCoherent A f (identityCoalgebra A Y)
      (coherentSelf_compOperation A f (identityCoalgebra A Y)) = f :=
  comp_id_ofLiftOperation A f (coherentSelf_compOperation A f (identityCoalgebra A Y))

/-- Associativity of the reconstructed composite, without coherence premises. -/
theorem assocComp {X Y Z W : C} (f : CoalgebraArrow A X Y)
    (g : CoalgebraArrow A Y Z) (h : CoalgebraArrow A Z W) :
    compOfCoherent A (compOfCoherent A f g (coherentSelf_compOperation A f g)) h
        (coherentSelf_compOperation A (compOfCoherent A f g
          (coherentSelf_compOperation A f g)) h) =
      compOfCoherent A f (compOfCoherent A g h (coherentSelf_compOperation A g h))
        (coherentSelf_compOperation A f (compOfCoherent A g h
          (coherentSelf_compOperation A g h))) :=
  assoc_ofLiftOperation A f g h
    (coherentSelf_compOperation A f g)
    (coherentSelf_compOperation A (compOfCoherent A f g
      (coherentSelf_compOperation A f g)) h)
    (coherentSelf_compOperation A g h)
    (coherentSelf_compOperation A f (compOfCoherent A g h
      (coherentSelf_compOperation A g h)))

/-- The category whose objects are those of `C` and whose morphisms are full indexed
first-factor coalgebras. This explicit category is the vertical edge category of
`doubleCategory A`; it does not replace the given horizontal category on `C`. -/
@[expose, instance_reducible] def verticalCategory : Category.{v} C :=
  verticalCategoryOf A (fun f g ↦ coherentSelf_compOperation A f g)
    (idComp A) (compId A) (assocComp A)

/-- The strict double category of full indexed coalgebras and their compatible cells. -/
@[expose] def doubleCategory :
    StrictDoubleCategory C (inferInstance : Category.{v} C) (verticalCategory A) :=
  doubleCategoryOf A (fun f g ↦ coherentSelf_compOperation A f g)
    (idComp A) (compId A) (assocComp A) (fun o h ↦ ofCoalgebraArrow_ofLiftOperation A o h)

@[simp] theorem verticalCategory_id (X : C) :
    (verticalCategory A).id X = identityCoalgebra A X := rfl

@[simp] theorem verticalCategory_comp {X Y Z : C} (f : CoalgebraArrow A X Y)
    (g : CoalgebraArrow A Y Z) : (verticalCategory A).comp f g = comp A f g := rfl

@[simp] theorem doubleCategory_hId {a b : C} (f : CoalgebraArrow A a b) :
    (doubleCategory A).hId f = ⟨Cell.hId A f⟩ := rfl

@[simp] theorem doubleCategory_vId {a b : C} (p : a ⟶ b) :
    (doubleCategory A).vId p = ⟨Cell.vId A p⟩ := rfl

@[simp] theorem doubleCategory_hComp {a b c d e f : C} {p : a ⟶ b} {v : b ⟶ c}
    {u : d ⟶ e} {t : e ⟶ f} {l : CoalgebraArrow A a d}
    {m : CoalgebraArrow A b e} {n : CoalgebraArrow A c f}
    (α : Cell A p u l m) (β : Cell A v t m n) :
    (doubleCategory A).hComp ⟨α⟩ ⟨β⟩ = ⟨Cell.hComp A α β⟩ := rfl

@[simp] theorem doubleCategory_vComp {a b c d e f : C} {p : a ⟶ b} {q : c ⟶ d}
    {r : e ⟶ f} {l : CoalgebraArrow A a c} {m : CoalgebraArrow A b d}
    {n : CoalgebraArrow A c e} {t : CoalgebraArrow A d f}
    (α : Cell A p q l m) (β : Cell A q r n t) :
    (doubleCategory A).vComp ⟨α⟩ ⟨β⟩ = ⟨Cell.vComp A α β⟩ := rfl

end CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraArrow
