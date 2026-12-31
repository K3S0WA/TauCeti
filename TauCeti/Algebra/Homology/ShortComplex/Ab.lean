/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ExactSequence
public import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# Exact sequences of abelian groups

Mathlib's `CategoryTheory.ShortComplex.ab_exact_iff_function_exact` compares exactness of a short
complex in the category of abelian groups with `Function.Exact`. Here is the form for two composable
arrows, in which the exact sequences of homology theories are stated.

## Main results

* `AddCommGrpCat.exact_mk₂_iff`: two composable homomorphisms are exact in the category exactly when
  they are exact as functions.
-/

public section

universe u

open CategoryTheory

/-- Two composable homomorphisms of abelian groups form an exact sequence in the category exactly
when the kernel of the second is the image of the first. -/
theorem AddCommGrpCat.exact_mk₂_iff {A B C : AddCommGrpCat.{u}} {f : A ⟶ B} {g : B ⟶ C} :
    (ComposableArrows.mk₂ f g).Exact ↔ Function.Exact f g := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (ShortComplex.ab_exact_iff_function_exact _).1 (h.exact 0)
  · exact ((ShortComplex.ab_exact_iff_function_exact (.mk f g
      (AddCommGrpCat.hom_ext h.addMonoidHom_comp_eq_zero))).2 h).exact_toComposableArrows
