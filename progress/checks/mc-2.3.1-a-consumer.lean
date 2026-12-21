/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.HomotopyExtension

/-!
# Consumer of homotopy extension and lifting

These examples check the ordinary-map exact equations and homotopy-category class membership in
both directions through the public import of `HomotopyExtension`.
-/

public section

open CategoryTheory

namespace HomotopicalAlgebra

universe v u v' u'

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {H : Type u'} [Category.{v'} H] (L : C ⥤ H)
  [L.IsLocalization (weakEquivalences C)]

example {A B X : C} (i : A ⟶ B) [Cofibration i]
    [IsCofibrant A] [IsCofibrant B] [IsFibrant X] (f : A ⟶ X)
    (h : L.obj B ⟶ L.obj X) (hh : L.map i ≫ h = L.map f) :
    ∃ g : B ⟶ X, i ≫ g = f ∧ L.map g = h := by
  obtain ⟨g, hg, hig⟩ := exists_extension_of_map_comp_eq L i f h hh
  exact ⟨g, hig, hg⟩

example {A E X : C} (p : E ⟶ X) [Fibration p]
    [IsFibrant E] [IsFibrant X] [IsCofibrant A] (f : A ⟶ X)
    (h : L.obj A ⟶ L.obj E) (hh : h ≫ L.map p = L.map f) :
    ∃ g : A ⟶ E, g ≫ p = f ∧ L.map g = h := by
  obtain ⟨g, hg, hgp⟩ := exists_lift_of_comp_map_eq L p f h hh
  exact ⟨g, hgp, hg⟩

end HomotopicalAlgebra
