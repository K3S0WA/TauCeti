import TauCeti.AlgebraicTopology.ModelCategory.AccessibleInduced

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra.AccessibleInducedConsumer

universe w v v' u u'

variable {M : Type u} [Category.{v} M] [ModelCategory M]

/-- The general right-induced acyclicity criterion is available through an ordinary import. -/
theorem right_general [IsAccessibleModel.{w} M]
    {C : Type u'} [Category.{v'} C] [IsLocallyPresentable.{w} C]
    (U : C ⥤ M) [U.IsRightAdjoint] :
    (∃ MC : ModelCategory C, @IsAccessibleModel.{w} C _ MC ∧
      @weakEquivalences _ _ MC.categoryWithWeakEquivalences =
        (weakEquivalences M).inverseImage U ∧
      @fibrations _ _ MC.categoryWithFibrations = (fibrations M).inverseImage U) ↔
      ((fibrations M).inverseImage U).llp ≤ (weakEquivalences M).inverseImage U :=
  exists_accessible_rightInduced_iff U

/-- The general left-induced acyclicity criterion is available through an ordinary import. -/
theorem left_general [IsAccessibleModel.{w} M]
    {K : Type u'} [Category.{v'} K] [IsLocallyPresentable.{w} K]
    (V : K ⥤ M) [V.IsLeftAdjoint] :
    (∃ MK : ModelCategory K, @IsAccessibleModel.{w} K _ MK ∧
      @weakEquivalences _ _ MK.categoryWithWeakEquivalences =
        (weakEquivalences M).inverseImage V ∧
      @cofibrations _ _ MK.categoryWithCofibrations = (cofibrations M).inverseImage V) ↔
      ((cofibrations M).inverseImage V).rlp ≤ (weakEquivalences M).inverseImage V :=
  exists_accessible_leftInduced_iff V

#print axioms right_general
#print axioms left_general

end HomotopicalAlgebra.AccessibleInducedConsumer
