import TauCeti.AlgebraicTopology.ModelCategory.AccessibleInduced
import TauCeti.AlgebraicTopology.ModelCategory.AccessibleConsumer

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra.AccessibleInducedConsumer

open AccessibleModelConsumer

/-- The empty-generator accessible model structure on `Type 0` has a right-induced witness. -/
theorem right_type_zero :
    ∃ MC : ModelCategory (Type 0), @IsAccessibleModel.{0} (Type 0) _ MC ∧
      @weakEquivalences _ _ MC.categoryWithWeakEquivalences =
        (@weakEquivalences _ _ typeModelCategory.{0}.categoryWithWeakEquivalences).inverseImage
          (𝟭 _) ∧
      @fibrations _ _ MC.categoryWithFibrations =
        (@fibrations _ _ typeModelCategory.{0}.categoryWithFibrations).inverseImage (𝟭 _) :=
  exists_accessible_rightInduced_type_zero typeModelCategory type_isAccessibleModel

/-- The empty-generator accessible model structure on `Type 0` has a left-induced witness. -/
theorem left_type_zero :
    ∃ MK : ModelCategory (Type 0), @IsAccessibleModel.{0} (Type 0) _ MK ∧
      @weakEquivalences _ _ MK.categoryWithWeakEquivalences =
        (@weakEquivalences _ _ typeModelCategory.{0}.categoryWithWeakEquivalences).inverseImage
          (𝟭 _) ∧
      @cofibrations _ _ MK.categoryWithCofibrations =
        (@cofibrations _ _ typeModelCategory.{0}.categoryWithCofibrations).inverseImage (𝟭 _) :=
  exists_accessible_leftInduced_type_zero typeModelCategory type_isAccessibleModel

#print axioms right_type_zero
#print axioms left_type_zero

end HomotopicalAlgebra.AccessibleInducedConsumer
