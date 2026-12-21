/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma

/-!
# Homotopy extension and lifting in the homotopy category

Let `C` be a model category and let `L` be a localization of `C` at its weak equivalences.
If `i : A ⟶ B` is a cofibration between cofibrant objects and `X` is fibrant, then a morphism
`L.obj B ⟶ L.obj X` whose restriction to `A` comes from an ordinary morphism has an ordinary
representative with exactly that restriction. Dually, a morphism into a fibration between fibrant
objects has an ordinary representative which is an exact lift of a given ordinary morphism.

The proofs use right homotopies for extension and left homotopies for lifting. The two elementary
lifting lemmas `PathObject.RightHomotopy.exists_extension_exact` and
`Cylinder.LeftHomotopy.exists_lift_exact` also record the ordinary exact conclusions separately
from the homotopy relation.

## References

* M. Hovey, *Model categories*, Mathematical Surveys and Monographs 63, American Mathematical
  Society, 1999, Section 2.3.1.
-/

public section

open CategoryTheory

namespace HomotopicalAlgebra

universe v u v' u'

variable {C : Type u} [Category.{v} C] [ModelCategory C]

namespace PathObject.RightHomotopy

variable {A B X : C} {P : PathObject B} {f₀ f₁ : A ⟶ B}

/-- Extend the endpoint of a right homotopy along a cofibration, with an exact restriction. -/
lemma exists_extension_exact [IsFibrant B] [P.IsGood]
    (h : P.RightHomotopy f₀ f₁) (i : A ⟶ X) [Cofibration i]
    (l₀ : X ⟶ B) (hl₀ : i ≫ l₀ = f₀ := by cat_disch) :
    ∃ l₁ : X ⟶ B, RightHomotopyRel l₀ l₁ ∧ i ≫ l₁ = f₁ := by
  obtain ⟨l₁, h', hh'⟩ := h.homotopy_extension i l₀ hl₀
  refine ⟨l₁, h'.rightHomotopyRel, ?_⟩
  rw [← h'.h₁, ← Category.assoc, hh', h.h₁]

end PathObject.RightHomotopy

namespace Cylinder.LeftHomotopy

variable {A E B : C} {P : Cylinder A} {f₀ f₁ : A ⟶ B}

/-- Lift the endpoint of a left homotopy along a fibration, with an exact composite. -/
lemma exists_lift_exact [IsCofibrant A] [P.IsGood]
    (h : P.LeftHomotopy f₀ f₁) (p : E ⟶ B) [Fibration p]
    (l₀ : A ⟶ E) (hl₀ : l₀ ≫ p = f₀ := by cat_disch) :
    ∃ l₁ : A ⟶ E, LeftHomotopyRel l₀ l₁ ∧ l₁ ≫ p = f₁ := by
  obtain ⟨l₁, h', hh'⟩ := h.covering_homotopy p l₀ hl₀
  refine ⟨l₁, h'.leftHomotopyRel, ?_⟩
  rw [← h'.h₁, Category.assoc, hh', h.h₁]

end Cylinder.LeftHomotopy

variable {H : Type u'} [Category.{v'} H] (L : C ⥤ H)
  [L.IsLocalization (weakEquivalences C)]

/-- Homotopy extension for morphisms in a localization at weak equivalences.

The representative `g` belongs to the prescribed homotopy-category morphism and restricts to `f`
by an equality of ordinary morphisms, not merely up to homotopy. -/
theorem exists_extension_of_map_comp_eq {A B X : C} (i : A ⟶ B) [Cofibration i]
    [IsCofibrant A] [IsCofibrant B] [IsFibrant X] (f : A ⟶ X)
    (h : L.obj B ⟶ L.obj X) (hh : L.map i ≫ h = L.map f) :
    ∃ g : B ⟶ X, L.map g = h ∧ i ≫ g = f := by
  obtain ⟨q, hq⟩ := (bijective_rightHomotopyClassToHom L B X).2 h
  obtain ⟨g₀, rfl⟩ := RightHomotopyClass.mk_surjective q
  have hg₀ : L.map g₀ = h := by simpa using hq
  have hrel : RightHomotopyRel (i ≫ g₀) f := by
    apply (RightHomotopyRel.iff_map_eq L A X).2
    simpa only [L.map_comp, hg₀] using hh
  obtain ⟨P, hP, ⟨H⟩⟩ := hrel.exists_good_pathObject
  let _ := hP
  obtain ⟨g, hg, hig⟩ := H.exists_extension_exact i g₀
  refine ⟨g, ?_, hig⟩
  rw [← hg₀]
  exact ((RightHomotopyRel.iff_map_eq L B X).1 hg).symm

/-- The dual homotopy lifting theorem for morphisms in a localization at weak equivalences.

The representative `g` belongs to the prescribed homotopy-category morphism and composes with `p`
to `f` by an equality of ordinary morphisms, not merely up to homotopy. -/
theorem exists_lift_of_comp_map_eq {A E X : C} (p : E ⟶ X) [Fibration p]
    [IsFibrant E] [IsFibrant X] [IsCofibrant A] (f : A ⟶ X)
    (h : L.obj A ⟶ L.obj E) (hh : h ≫ L.map p = L.map f) :
    ∃ g : A ⟶ E, L.map g = h ∧ g ≫ p = f := by
  obtain ⟨q, hq⟩ := (bijective_leftHomotopyClassToHom L A E).2 h
  obtain ⟨g₀, rfl⟩ := LeftHomotopyClass.mk_surjective q
  have hg₀ : L.map g₀ = h := by simpa using hq
  have hrel : LeftHomotopyRel (g₀ ≫ p) f := by
    apply (LeftHomotopyRel.iff_map_eq L A X).2
    simpa only [L.map_comp, hg₀] using hh
  obtain ⟨P, hP, ⟨H⟩⟩ := hrel.exists_good_cylinder
  let _ := hP
  obtain ⟨g, hg, hgp⟩ := H.exists_lift_exact p g₀
  refine ⟨g, ?_, hgp⟩
  rw [← hg₀]
  exact ((LeftHomotopyRel.iff_map_eq L A E).1 hg).symm

end HomotopicalAlgebra
