/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Recognition
public import TauCeti.AlgebraicTopology.ModelCategory.SolutionSetCondition
public import TauCeti.CategoryTheory.Presentable.SmallObjectArgument
public import TauCeti.CategoryTheory.MorphismProperty.Generated
public import TauCeti.CategoryTheory.SmallObject.WeakFactorizationSystem

import all TauCeti.AlgebraicTopology.ModelCategory.SolutionSetCondition

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

universe w v u

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]

/-- Beke's per-square density condition for a class `J` between `I` and `W`. -/
def IsDense (W I J : MorphismProperty C) : Prop :=
  ∀ ⦃A B X Y : C⦄ (i : A ⟶ B), I i → ∀ (p : X ⟶ Y), W p →
    ∀ sq : Arrow.mk i ⟶ Arrow.mk p,
      ∃ j : J.toSet, ∃ a : Arrow.mk i ⟶ j.val, ∃ b : j.val ⟶ Arrow.mk p, a ≫ b = sq

namespace Smith

variable (W I : MorphismProperty C) [I.IsSmall.{w}] [IsLocallyPresentable.{w} C]
variable (hW : SolutionSetConditionAt.{w} W I)

/-- A chosen solution set for every member of `I`. -/
noncomputable def solutionSet (i : I.toSet) : MorphismProperty C :=
  (hW i.val.hom i.property).choose

lemma solutionSet_isSmall (i : I.toSet) : (solutionSet W I hW i).IsSmall.{w} :=
  (hW i.val.hom i.property).choose_spec.1

lemma solutionSet_le (i : I.toSet) : solutionSet W I hW i ≤ W :=
  (hW i.val.hom i.property).choose_spec.2.1

lemma solutionSet_fac (i : I.toSet) ⦃X Y : C⦄ (f : X ⟶ Y) (hf : W f)
    (sq : Arrow.mk i.val.hom ⟶ Arrow.mk f) :
    ∃ (X' Y' : C) (f' : X' ⟶ Y') (_ : solutionSet W I hW i f')
      (a : Arrow.mk i.val.hom ⟶ Arrow.mk f')
      (b : Arrow.mk f' ⟶ Arrow.mk f), a ≫ b = sq :=
  (hW i.val.hom i.property).choose_spec.2.2 f hf sq

/-- The small type indexing the maps constructed in Beke's Lemma 1.9. -/
abbrev Index := Σ i : I.toSet, Σ w : (solutionSet W I hW i).toSet, i.val ⟶ w.val

attribute [local instance] solutionSet_isSmall

example : Small.{w} (Index W I hW) := by infer_instance

end Smith

end CategoryTheory.MorphismProperty
