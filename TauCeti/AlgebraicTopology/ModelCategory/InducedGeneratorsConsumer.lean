/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.InducedGenerators

/-!
# Ordinary-import checks for right-induced generators
-/

public section

namespace HomotopicalAlgebra.InducedGeneratorsConsumer

open CategoryTheory Limits MorphismProperty

universe w w' vM vC uM uC

variable {M : Type uM} [Category.{vM} M] [ModelCategory M]
variable {C : Type uC} [Category.{vC} C]
variable {I J : MorphismProperty M} [I.IsSmall.{w}] [J.IsSmall.{w}]

/-- The public criterion supplies a cofibrantly generated right-induced structure. -/
example (hgen : IsCofibrantlyGenerated.{w} M I J) {F : M ⥤ C} {U : C ⥤ M} (adj : F ⊣ U)
    [HasFiniteLimits C] [HasFiniteColimits C]
    [HasSmallObjectArgument.{w'} (I.map F)] [HasSmallObjectArgument.{w'} (J.map F)]
    (h : (J.map F).rlp.llp ≤ (weakEquivalences M).inverseImage U) :
    ∃ MC : ModelCategory C,
      @IsCofibrantlyGenerated.{w'} C _ MC (I.map F) (J.map F)
        (isSmall_of_hasSmallObjectArgument _) (isSmall_of_hasSmallObjectArgument _) ∧
      @weakEquivalences _ _ MC.categoryWithWeakEquivalences =
        (weakEquivalences M).inverseImage U := by
  obtain ⟨MC, hMC, hW, _⟩ := (exists_cofibrantlyGenerated_rightInduced_iff hgen adj).2 h
  exact ⟨MC, hMC, hW⟩

/-- The public construction supplies a combinatorial right-induced structure. -/
example (hcomb : IsCombinatorialModel.{w} M I J) {F : M ⥤ C} {U : C ⥤ M} (adj : F ⊣ U)
    [IsLocallyPresentable.{max w uC} C]
    (h : (J.map F).rlp.llp ≤ (weakEquivalences M).inverseImage U) :
    ∃ MC : ModelCategory C,
      @IsCombinatorialModel.{max w uC} C _ MC (I.map F) (J.map F)
        (isSmall_of_isLocallyPresentable_max _)
        (isSmall_of_isLocallyPresentable_max _) ∧
      @weakEquivalences _ _ MC.categoryWithWeakEquivalences =
        (weakEquivalences M).inverseImage U := by
  obtain ⟨MC, hMC, hW, _⟩ := exists_combinatorialModel_rightInduced hcomb adj h
  exact ⟨MC, hMC, hW⟩

#print axioms HomotopicalAlgebra.rlp_map_eq_inverseImage_trivialFibrations
#print axioms HomotopicalAlgebra.rlp_map_eq_inverseImage_fibrations
#print axioms HomotopicalAlgebra.exists_rightInduced_of_isCofibrantlyGenerated_iff
#print axioms HomotopicalAlgebra.exists_cofibrantlyGenerated_rightInduced_iff
#print axioms HomotopicalAlgebra.exists_combinatorialModel_rightInduced

end HomotopicalAlgebra.InducedGeneratorsConsumer
