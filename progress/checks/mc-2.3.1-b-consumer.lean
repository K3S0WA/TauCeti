/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.HomotopyExtension

/-!
# Public consumer of homotopy extension and lifting

These examples use the canonical localization and check both strict ordinary equations and equality
in the explicit left/right homotopy-class quotients.
-/

public section

open CategoryTheory

namespace HomotopicalAlgebra.HomotopyExtensionConsumer

universe v u

variable {C : Type u} [Category.{v} C] [ModelCategory C]

example {A B X : C} (i : A ⟶ B) [Cofibration i]
    [IsCofibrant A] [IsCofibrant B] [IsFibrant X] (f : A ⟶ X) (k : B ⟶ X)
    (hh : (weakEquivalences C).Q.map i ≫
      rightHomotopyClassToHom (weakEquivalences C).Q (.mk k) =
        (weakEquivalences C).Q.map f) :
    ∃ g : B ⟶ X, i ≫ g = f ∧
      (weakEquivalences C).Q.map g = rightHomotopyClassToHom (weakEquivalences C).Q (.mk k) ∧
        RightHomotopyClass.mk g = RightHomotopyClass.mk k := by
  obtain ⟨g, hg, hg'⟩ := exists_extension_of_cofibration (weakEquivalences C).Q i f _ hh
  refine ⟨g, hg, hg', ?_⟩
  apply (bijective_rightHomotopyClassToHom (weakEquivalences C).Q B X).1
  simpa using hg'

example {A E X : C} (p : E ⟶ X) [Fibration p]
    [IsCofibrant A] [IsFibrant E] [IsFibrant X] (f : A ⟶ X) (k : A ⟶ E)
    (hh : leftHomotopyClassToHom (weakEquivalences C).Q (.mk k) ≫
      (weakEquivalences C).Q.map p = (weakEquivalences C).Q.map f) :
    ∃ g : A ⟶ E, g ≫ p = f ∧
      (weakEquivalences C).Q.map g = leftHomotopyClassToHom (weakEquivalences C).Q (.mk k) ∧
        LeftHomotopyClass.mk g = LeftHomotopyClass.mk k := by
  obtain ⟨g, hg, hg'⟩ := exists_lift_of_fibration (weakEquivalences C).Q p f _ hh
  refine ⟨g, hg, hg', ?_⟩
  apply (bijective_leftHomotopyClassToHom (weakEquivalences C).Q A E).1
  simpa using hg'

end HomotopicalAlgebra.HomotopyExtensionConsumer
