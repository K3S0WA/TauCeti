/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.AlgebraicTopology.ModelCategory.Over

/-!
# Proper model categories

A model category is left proper if the pushout of a weak equivalence along a cofibration is a weak
equivalence, and right proper if the pullback of a weak equivalence along a fibration is a weak
equivalence. These notions are exchanged by taking opposite categories, and both are inherited by
over and under categories.

This formalizes ModelCategories §3.3.1.

## Main definitions and results

* `HomotopicalAlgebra.IsLeftProper` and `HomotopicalAlgebra.IsRightProper`: left and right
  properness of a model category.
* `HomotopicalAlgebra.isRightProper_iff_isLeftProper_op`: right properness of a model category is
  equivalent to left properness of its opposite.
* `HomotopicalAlgebra.IsLeftProper.over`, `HomotopicalAlgebra.IsRightProper.over`,
  `HomotopicalAlgebra.IsLeftProper.under`, and `HomotopicalAlgebra.IsRightProper.under`: properness
  is inherited by over and under categories.

## References

* J. Lurie, *Higher Topos Theory*, Definition A.2.4.1.
-/

public section

open CategoryTheory Limits

universe v u

namespace HomotopicalAlgebra

variable (C : Type u) [Category.{v} C] [ModelCategory C]

/-- A model category is left proper when the pushout of a weak equivalence along a cofibration is a
weak equivalence. -/
class IsLeftProper : Prop where
  weakEquivalence_of_isPushout ⦃A B X Y : C⦄ {f : A ⟶ X} {i : A ⟶ B}
    {j : X ⟶ Y} {g : B ⟶ Y} (sq : IsPushout f i j g) [Cofibration i] [WeakEquivalence f] :
    WeakEquivalence g

/-- A model category is right proper when the pullback of a weak equivalence along a fibration is a
weak equivalence. -/
class IsRightProper : Prop where
  weakEquivalence_of_isPullback ⦃A B X Y : C⦄ {f : A ⟶ X} {i : A ⟶ B}
    {j : X ⟶ Y} {g : B ⟶ Y} (sq : IsPullback f i j g) [Fibration j] [WeakEquivalence g] :
    WeakEquivalence f

/-- A model category is right proper exactly when its opposite is left proper. -/
theorem isRightProper_iff_isLeftProper_op : IsRightProper C ↔ IsLeftProper Cᵒᵖ := by
  constructor
  · intro h
    let _ := h
    constructor
    intro A B X Y f i j g sq _ _
    rw [← weakEquivalences_unop_iff g]
    exact IsRightProper.weakEquivalence_of_isPullback sq.unop
  · intro h
    let _ := h
    constructor
    intro A B X Y f i j g sq _ _
    rw [← weakEquivalences_op_iff f]
    exact IsLeftProper.weakEquivalence_of_isPushout (C := Cᵒᵖ) sq.op

variable {C}

instance IsLeftProper.over (S : C) [IsLeftProper C] : IsLeftProper (Over S) where
  weakEquivalence_of_isPushout := by
    intro A B X Y f i j g sq _ _
    rw [weakEquivalences_over_iff]
    exact IsLeftProper.weakEquivalence_of_isPushout (C := C)
      (f := f.left) (i := i.left) (j := j.left) (g := g.left)
      (by simpa only [Over.forget_map] using sq.map (Over.forget S))

instance IsRightProper.over (S : C) [IsRightProper C] : IsRightProper (Over S) where
  weakEquivalence_of_isPullback := by
    intro A B X Y f i j g sq _ _
    rw [weakEquivalences_over_iff]
    exact IsRightProper.weakEquivalence_of_isPullback (C := C)
      (f := f.left) (i := i.left) (j := j.left) (g := g.left)
      (by simpa only [Over.forget_map] using sq.map (Over.forget S))

instance IsLeftProper.under (S : C) [IsLeftProper C] : IsLeftProper (Under S) where
  weakEquivalence_of_isPushout := by
    intro A B X Y f i j g sq _ _
    rw [weakEquivalences_under_iff]
    exact IsLeftProper.weakEquivalence_of_isPushout (C := C)
      (f := f.right) (i := i.right) (j := j.right) (g := g.right)
      (by simpa only [Under.forget_map] using sq.map (Under.forget S))

instance IsRightProper.under (S : C) [IsRightProper C] : IsRightProper (Under S) where
  weakEquivalence_of_isPullback := by
    intro A B X Y f i j g sq _ _
    rw [weakEquivalences_under_iff]
    exact IsRightProper.weakEquivalence_of_isPullback (C := C)
      (f := f.right) (i := i.right) (j := j.right) (g := g.right)
      (by simpa only [Under.forget_map] using sq.map (Under.forget S))

end HomotopicalAlgebra
