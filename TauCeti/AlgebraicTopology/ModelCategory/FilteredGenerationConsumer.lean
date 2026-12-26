/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.SolutionSetCondition

/-!
# Consumers of small filtered generation

These ordinary-import checks exercise the exact accessibility, retract and solution-set APIs.
In particular, the weak-equivalence class itself is never required to be small.
-/

public section

open CategoryTheory

universe w v u

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C]

/-- Small filtered generation gives both accessibility conclusions through ordinary imports. -/
theorem accessibility_consumer (P : ObjectProperty C)
    [IsAccessibleCategory.{w} C] [Limits.HasColimitsOfSize.{w, w} C]
    [P.IsClosedUnderCardinalFilteredColimits (Cardinal.aleph0 : Cardinal.{w})]
    (h : P.HasSmallFilteredGenerator.{w}) :
    IsAccessibleCategory.{w} P.FullSubcategory ∧ P.ι.IsAccessible.{w} :=
  ⟨isAccessibleCategory_of_hasSmallFilteredGenerator P h,
    isAccessible_ι_of_isClosedUnderCardinalFilteredColimits_aleph0 P⟩

end CategoryTheory.ObjectProperty

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]

/-- Filtered-colimit closure gives retract stability through ordinary imports. -/
theorem retracts_consumer (W : MorphismProperty C)
    [W.objectPropertyArrow.IsClosedUnderCardinalFilteredColimits
      (Cardinal.aleph0 : Cardinal.{w})] : W.IsStableUnderRetracts :=
  isStableUnderRetracts_of_isClosedUnderFilteredColimits W

/-- Small filtered generation gives the solution-set condition without smallness of `W`. -/
theorem solutionSetConditionAt_consumer [IsLocallyPresentable.{w} C]
    (W I : MorphismProperty C)
    [W.objectPropertyArrow.IsClosedUnderCardinalFilteredColimits
      (Cardinal.aleph0 : Cardinal.{w})]
    (h : W.objectPropertyArrow.HasSmallFilteredGenerator.{w}) :
    SolutionSetConditionAt.{w} W I :=
  solutionSetConditionAt_of_hasSmallFilteredGenerator W I h

/-- An ordinary small generating set can be used directly through ordinary imports. -/
theorem solutionSetConditionAt_small_consumer [IsLocallyPresentable.{w} C]
    (W I W₀ : MorphismProperty C)
    [W.objectPropertyArrow.IsClosedUnderCardinalFilteredColimits
      (Cardinal.aleph0 : Cardinal.{w})]
    [W₀.IsSmall.{w}] (h₀ : W₀ ≤ W)
    (hgen : W.objectPropertyArrow ≤ ObjectProperty.ind.{w} W₀.objectPropertyArrow) :
    SolutionSetConditionAt.{w} W I :=
  solutionSetConditionAt_of_isSmall_filteredGeneration W I W₀ h₀ hgen

/-- The standard morphism-level premise gives retract stability through ordinary imports. -/
theorem stable_retracts_consumer [Limits.HasFilteredColimitsOfSize.{w, w} C]
    (W : MorphismProperty C) [W.IsStableUnderFilteredColimits.{w, w}] :
    W.IsStableUnderRetracts :=
  isStableUnderRetracts_of_isStableUnderFilteredColimits W

/-- The standard morphism-level premise and small generation give the solution-set condition. -/
theorem solutionSetConditionAt_stable_consumer [IsLocallyPresentable.{w} C]
    (W I : MorphismProperty C) [W.IsStableUnderFilteredColimits.{w, w}]
    (h : W.objectPropertyArrow.HasSmallFilteredGenerator.{w}) :
    SolutionSetConditionAt.{w} W I :=
  solutionSetConditionAt_of_isStableUnderFilteredColimits W I h

end CategoryTheory.MorphismProperty

namespace CategoryTheory.MorphismProperty
#print axioms isClosedUnderCardinalFilteredColimits_objectPropertyArrow_aleph0_iff
#print axioms isStableUnderRetracts_of_isStableUnderFilteredColimits
#print axioms solutionSetConditionAt_of_isStableUnderFilteredColimits
end CategoryTheory.MorphismProperty
#print axioms CategoryTheory.ObjectProperty.exists_cardinalInd_eq_of_hasSmallFilteredGenerator
#print axioms CategoryTheory.ObjectProperty.isAccessibleCategory_of_hasSmallFilteredGenerator
#print axioms
  CategoryTheory.ObjectProperty.isAccessible_ι_of_isClosedUnderCardinalFilteredColimits_aleph0
#print axioms CategoryTheory.MorphismProperty.isStableUnderRetracts_of_isClosedUnderFilteredColimits
#print axioms CategoryTheory.MorphismProperty.solutionSetConditionAt_of_hasSmallFilteredGenerator
#print axioms CategoryTheory.MorphismProperty.solutionSetConditionAt_of_isSmall_filteredGeneration
