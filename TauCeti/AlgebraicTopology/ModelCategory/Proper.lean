/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.Over
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Proper model categories

A model category is left proper when weak equivalences are stable under cobase change along
cofibrations, and right proper when they are stable under base change along fibrations. We prove
the duality between these notions and their stability under over and under categories.

## Main definitions and results

* `HomotopicalAlgebra.IsLeftProper` and `HomotopicalAlgebra.IsRightProper`: left and right
  properness of a model category.
* `HomotopicalAlgebra.isRightProper_iff_isLeftProper_op`: right properness of a model category is
  equivalent to left properness of its opposite.
* Instances establishing both forms of properness for `Over S` and `Under S` when they hold in the
  underlying model category.

## References

* J. Lurie, *Higher Topos Theory*, Definition A.2.4.1.
-/

public section

open CategoryTheory Limits

universe v v' u u'

namespace HomotopicalAlgebra

variable (C : Type u) [Category.{v} C] [ModelCategory C]

/-- A model category is left proper when the pushout of a weak equivalence along a cofibration is a
weak equivalence. -/
class IsLeftProper : Prop where
  weakEquivalence_of_isPushout ⦃A B X Y : C⦄ {f : A ⟶ X} {i : A ⟶ B} {j : X ⟶ Y} {g : B ⟶ Y}
    (sq : IsPushout f i j g) [Cofibration i] [WeakEquivalence f] : WeakEquivalence g

/-- A model category is right proper when the pullback of a weak equivalence along a fibration is a
weak equivalence. -/
class IsRightProper : Prop where
  weakEquivalence_of_isPullback ⦃A B X Y : C⦄ {f : A ⟶ X} {i : A ⟶ B} {j : X ⟶ Y} {g : B ⟶ Y}
    (sq : IsPullback f i j g) [Fibration j] [WeakEquivalence g] : WeakEquivalence f

/-- Left properness transports along a functor which maps pushout squares to pushout squares,
preserves cofibrations, and preserves and reflects weak equivalences. -/
theorem IsLeftProper.of_map {C : Type u} [Category.{v} C] [ModelCategory C]
    {D : Type u'} [Category.{v'} D] [ModelCategory D] [IsLeftProper D] (F : C ⥤ D)
    (hpush : ∀ {A B X Y : C} {f : A ⟶ X} {i : A ⟶ B} {j : X ⟶ Y} {g : B ⟶ Y},
      IsPushout f i j g → IsPushout (F.map f) (F.map i) (F.map j) (F.map g))
    (hcof : ∀ {X Y : C} (f : X ⟶ Y), Cofibration f → Cofibration (F.map f))
    (hwe : ∀ {X Y : C} (f : X ⟶ Y), WeakEquivalence (F.map f) ↔ WeakEquivalence f) :
    IsLeftProper C := by
  constructor
  intro A B X Y f i j g sq hi hf
  apply (hwe g).1
  let _ : Cofibration (F.map i) := hcof i hi
  let _ : WeakEquivalence (F.map f) := (hwe f).2 hf
  exact IsLeftProper.weakEquivalence_of_isPushout (hpush sq)

/-- Right properness transports along a functor which maps pullback squares to pullback squares,
preserves fibrations, and preserves and reflects weak equivalences. -/
theorem IsRightProper.of_map {C : Type u} [Category.{v} C] [ModelCategory C]
    {D : Type u'} [Category.{v'} D] [ModelCategory D] [IsRightProper D] (F : C ⥤ D)
    (hpull : ∀ {A B X Y : C} {f : A ⟶ X} {i : A ⟶ B} {j : X ⟶ Y} {g : B ⟶ Y},
      IsPullback f i j g → IsPullback (F.map f) (F.map i) (F.map j) (F.map g))
    (hfib : ∀ {X Y : C} (f : X ⟶ Y), Fibration f → Fibration (F.map f))
    (hwe : ∀ {X Y : C} (f : X ⟶ Y), WeakEquivalence (F.map f) ↔ WeakEquivalence f) :
    IsRightProper C := by
  constructor
  intro A B X Y f i j g sq hj hg
  apply (hwe f).1
  let _ : Fibration (F.map j) := hfib j hj
  let _ : WeakEquivalence (F.map g) := (hwe g).2 hg
  exact IsRightProper.weakEquivalence_of_isPullback (hpull sq)

/-- A model category is right proper exactly when its opposite is left proper. -/
theorem isRightProper_iff_isLeftProper_op : IsRightProper C ↔ IsLeftProper Cᵒᵖ := by
  constructor
  · intro h
    let _ := h
    constructor
    intro A B X Y f i j g sq hi hf
    let _ : Fibration i.unop := (fibration_unop_iff i).2 hi
    let _ : WeakEquivalence f.unop := (weakEquivalences_unop_iff f).2 hf
    apply (weakEquivalences_unop_iff g).1
    exact IsRightProper.weakEquivalence_of_isPullback sq.unop
  · intro h
    let _ := h
    constructor
    intro A B X Y f i j g sq hj hg
    let _ : Cofibration j.op := (cofibration_op_iff j).2 hj
    let _ : WeakEquivalence g.op := (weakEquivalences_op_iff g).2 hg
    apply (weakEquivalences_op_iff f).1
    exact IsLeftProper.weakEquivalence_of_isPushout sq.op

variable {C} (S : C)

/-- An over category of a left proper model category is left proper. -/
instance IsLeftProper.over [IsLeftProper C] : IsLeftProper (Over S) :=
  IsLeftProper.of_map (Over.forget S) (fun sq ↦ sq.map _)
    (fun {X Y : Over S} (f : X ⟶ Y) hf ↦ (cofibrations_over_iff S f).1 hf)
    (fun {X Y : Over S} (f : X ⟶ Y) ↦ (weakEquivalences_over_iff S f).symm)

/-- An over category of a right proper model category is right proper. -/
instance IsRightProper.over [IsRightProper C] : IsRightProper (Over S) :=
  IsRightProper.of_map (Over.forget S) (fun sq ↦ sq.map _)
    (fun {X Y : Over S} (f : X ⟶ Y) hf ↦ (fibrations_over_iff S f).1 hf)
    (fun {X Y : Over S} (f : X ⟶ Y) ↦ (weakEquivalences_over_iff S f).symm)

/-- An under category of a left proper model category is left proper. -/
instance IsLeftProper.under [IsLeftProper C] : IsLeftProper (Under S) :=
  IsLeftProper.of_map (Under.forget S) (fun sq ↦ sq.map _)
    (fun {X Y : Under S} (f : X ⟶ Y) hf ↦ (cofibrations_under_iff S f).1 hf)
    (fun {X Y : Under S} (f : X ⟶ Y) ↦ (weakEquivalences_under_iff S f).symm)

/-- An under category of a right proper model category is right proper. -/
instance IsRightProper.under [IsRightProper C] : IsRightProper (Under S) :=
  IsRightProper.of_map (Under.forget S) (fun sq ↦ sq.map _)
    (fun {X Y : Under S} (f : X ⟶ Y) hf ↦ (fibrations_under_iff S f).1 hf)
    (fun {X Y : Under S} (f : X ⟶ Y) ↦ (weakEquivalences_under_iff S f).symm)

end HomotopicalAlgebra
