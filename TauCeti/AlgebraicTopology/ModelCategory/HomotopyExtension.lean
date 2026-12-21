/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.CategoryTheory.Localization.Opposite

/-!
# Homotopy extension and lifting in the homotopy category

Let `C` be a model category and let `L : C ⥤ H` be a localization with respect to weak
equivalences. A morphism in `H` between a cofibrant source and a fibrant target has an ordinary
representative. If the source is extended by a cofibration, or the target is lifted along a
fibration, then the representative can be chosen so that the corresponding restriction or
composite is strictly equal to a prescribed ordinary morphism.

## Main results

* `HomotopicalAlgebra.exists_extension_of_rightHomotopyRel`: strict extension of a representative
  of a right-homotopy class along a cofibration.
* `HomotopicalAlgebra.exists_lift_of_leftHomotopyRel`: strict lifting of a representative of a
  left-homotopy class along a fibration.
* `HomotopicalAlgebra.exists_extension_of_cofibration`: homotopy extension in a localization.
* `HomotopicalAlgebra.exists_lift_of_fibration`: the dual homotopy lifting theorem.

## References

* M. Hovey, *Model categories*, Mathematical Surveys and Monographs 63, American Mathematical
  Society, 1999, Section 2.3.1.
-/

public section

open CategoryTheory Limits Opposite

namespace HomotopicalAlgebra

universe v u

variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- A fibrant object of a model category is cofibrant in the opposite model category. -/
lemma isCofibrant_op (X : C) [IsFibrant X] : IsCofibrant (op X) := by
  rw [isCofibrant_iff_of_isInitial (terminal.from X).op
    (initialOpOfTerminal terminalIsTerminal)]
  infer_instance

/-- A cofibrant object of a model category is fibrant in the opposite model category. -/
lemma isFibrant_op (X : C) [IsCofibrant X] : IsFibrant (op X) := by
  rw [isFibrant_iff_of_isTerminal (initial.to X).op
    (terminalOpOfInitial initialIsInitial)]
  infer_instance

/-- A representative of a right-homotopy class can be extended strictly along a cofibration,
provided its restriction is right homotopic to the prescribed morphism. -/
lemma exists_extension_of_rightHomotopyRel {A B X : C} (i : A ⟶ B) [Cofibration i]
    [IsCofibrant A] [IsFibrant X] (g₀ : B ⟶ X) (f : A ⟶ X)
    (h : RightHomotopyRel (i ≫ g₀) f) :
    ∃ g : B ⟶ X, RightHomotopyRel g₀ g ∧ i ≫ g = f := by
  obtain ⟨P, hP, ⟨h⟩⟩ := h.exists_good_pathObject
  obtain ⟨g, h', fac⟩ := h.homotopy_extension i g₀
  refine ⟨g, h'.rightHomotopyRel, ?_⟩
  rw [← h'.h₁, ← Category.assoc, fac, h.h₁]

/-- A representative of a left-homotopy class can be lifted strictly along a fibration,
provided its composite is left homotopic to the prescribed morphism. -/
lemma exists_lift_of_leftHomotopyRel {A E X : C} (p : E ⟶ X) [Fibration p]
    [IsCofibrant A] (g₀ : A ⟶ E) (f : A ⟶ X)
    (h : LeftHomotopyRel (g₀ ≫ p) f) :
    ∃ g : A ⟶ E, LeftHomotopyRel g₀ g ∧ g ≫ p = f := by
  obtain ⟨P, hP, ⟨h⟩⟩ := h.exists_good_cylinder
  obtain ⟨g, h', fac⟩ := h.covering_homotopy p g₀
  refine ⟨g, h'.leftHomotopyRel, ?_⟩
  rw [← h'.h₁, Category.assoc, fac, h.h₁]

section Localization

variable {H : Type*} [Category* H] (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)]

/-- **Homotopy extension in the homotopy category.** Let `i : A ⟶ B` be a cofibration between
cofibrant objects, let `X` be fibrant, and let `h : L.obj B ⟶ L.obj X` restrict to `L.map f`.
There is an ordinary representative `g` of `h` such that `i ≫ g = f` strictly. -/
lemma exists_extension_of_cofibration {A B X : C} (i : A ⟶ B) [Cofibration i]
    [IsCofibrant A] [IsCofibrant B] [IsFibrant X] (f : A ⟶ X)
    (h : L.obj B ⟶ L.obj X) (hh : L.map i ≫ h = L.map f) :
    ∃ g : B ⟶ X, i ≫ g = f ∧ L.map g = h := by
  obtain ⟨g₀, hg₀⟩ := map_surjective_of_isLocalization L B X h
  have hrel : RightHomotopyRel (i ≫ g₀) f := (RightHomotopyRel.iff_map_eq L A X).2 (by
    simpa only [L.map_comp, hg₀] using hh)
  obtain ⟨g, hom, hg⟩ := exists_extension_of_rightHomotopyRel i g₀ f hrel
  exact ⟨g, hg, ((RightHomotopyRel.iff_map_eq L B X).1 hom).symm.trans hg₀⟩

/-- **Homotopy lifting in the homotopy category**, dual to
`exists_extension_of_cofibration`. Let `p : E ⟶ X` be a fibration between fibrant objects, let
`A` be cofibrant, and let `h : L.obj A ⟶ L.obj E` compose with `L.map p` to give `L.map f`.
There is an ordinary representative `g` of `h` such that `g ≫ p = f` strictly. -/
lemma exists_lift_of_fibration {A E X : C} (p : E ⟶ X) [Fibration p]
    [IsCofibrant A] [IsFibrant E] [IsFibrant X] (f : A ⟶ X)
    (h : L.obj A ⟶ L.obj E) (hh : h ≫ L.map p = L.map f) :
    ∃ g : A ⟶ E, g ≫ p = f ∧ L.map g = h := by
  let _ : IsCofibrant (op X) := isCofibrant_op X
  let _ : IsCofibrant (op E) := isCofibrant_op E
  let _ : IsFibrant (op A) := isFibrant_op A
  let _ : L.op.IsLocalization (weakEquivalences Cᵒᵖ) := by
    rw [weakEquivalences_op]
    infer_instance
  have hop : L.op.map p.op ≫ h.op = L.op.map f.op := by
    apply Quiver.Hom.unop_inj
    simpa only [Functor.op_map, Quiver.Hom.unop_op, unop_comp] using hh
  obtain ⟨g, hg, hg'⟩ := exists_extension_of_cofibration L.op p.op f.op h.op hop
  refine ⟨g.unop, ?_, ?_⟩
  · apply Quiver.Hom.op_inj
    simpa only [Quiver.Hom.op_unop, op_comp, Functor.op_map] using hg
  · apply Quiver.Hom.op_inj
    simpa only [Functor.op_map, Quiver.Hom.op_unop] using hg'

end Localization

end HomotopicalAlgebra
