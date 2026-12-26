/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.LeftProperSmith

/-!
# Consumers of the left proper Smith theorem

This ordinary-import consumer exercises the exact small-filtered-generation interface. The
printed axiom reports for the principal declarations are part of the local verification.
-/

public section

open CategoryTheory Limits

universe w v u

namespace HomotopicalAlgebra

open CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]

/-- Small filtered generation and the vertical two-pushout condition give a left proper model
structure through the ordinary public import surface. -/
theorem leftProperSmith_consumer [IsLocallyPresentable.{w} C]
    (W I : MorphismProperty C) [I.IsSmall.{w}]
    [W.HasTwoOutOfThreeProperty] [W.IsStableUnderFilteredColimits.{w, w}]
    (hgen : W.objectPropertyArrow.HasSmallFilteredGenerator.{w})
    (hW : isomorphisms C ≤ W) (hI : I.rlp ≤ W)
    (hP : I ≤ verticalPushoutStabilizer W) :
    ∃ MC : ModelCategory C,
      @weakEquivalences _ _ MC.categoryWithWeakEquivalences = W ∧
      @IsLeftProper C _ MC.categoryWithWeakEquivalences MC.categoryWithCofibrations := by
  obtain ⟨MC, hMW, _, _, _, hproper⟩ :=
    exists_leftProperModelCategory_of_hasSmallFilteredGenerator W I hgen hW hI hP
  exact ⟨MC, hMW, hproper⟩

#print axioms
  CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.mem_cobaseChangeStabilizer
#print axioms CategoryTheory.MorphismProperty.verticalPushoutStabilizer_isStableUnderRetracts
#print axioms CategoryTheory.MorphismProperty.llp_rlp_le_verticalPushoutStabilizer
#print axioms CategoryTheory.MorphismProperty.isStableUnderCobaseChange_inf_llp_rlp
#print axioms exists_leftProperModelCategory_of_solutionSetCondition
#print axioms exists_leftProperModelCategory_of_hasSmallFilteredGenerator

end HomotopicalAlgebra
