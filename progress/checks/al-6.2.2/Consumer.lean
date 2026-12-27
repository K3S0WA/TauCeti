import TauCeti.CategoryTheory.Presentable.AccessibleIntersection

namespace AccessibleIntersectionConsumer

open CategoryTheory
open CategoryTheory.ObjectProperty

/-- The concrete witness has the singleton type as its underlying object. -/
theorem typeTopIntersectionObject_obj : typeTopIntersectionObject.obj = PUnit := rfl

/-- The concrete witness satisfies the exact infimum predicate. -/
theorem punit_mem_typeTopIntersection : (⨅ i, typeTopFamily i) PUnit :=
  typeTopIntersectionObject.property

/-- The diagonal preimage has the same exact componentwise predicate as the infimum. -/
theorem diagonal_predicate (X : Type) :
    (pi typeTopFamily).inverseImage (Functor.pi' fun _ : Fin 2 => 𝟭 Type) X ↔
      ∀ _ : Fin 2, True := by
  rw [← iInf_eq_inverseImage_pi]
  exact typeTopFamily_iInf_iff X

/-- The concrete intersection is accessible and accessibly embedded. -/
theorem accessible_and_closed :
    IsAccessibleCategory.{0} (⨅ i, typeTopFamily i).FullSubcategory ∧
      ∃ (κ : Cardinal.{0}) (_ : Fact κ.IsRegular),
        (⨅ i, typeTopFamily i).IsClosedUnderCardinalFilteredColimits κ :=
  typeTopIntersection_accessible_and_closed

#print axioms CategoryTheory.ObjectProperty.pi
#print axioms CategoryTheory.ObjectProperty.prop_pi_iff
#print axioms CategoryTheory.ObjectProperty.toPiFullSubcategory
#print axioms CategoryTheory.ObjectProperty.ofPiFullSubcategory
#print axioms CategoryTheory.ObjectProperty.piFullSubcategoryEquivalence
#print axioms CategoryTheory.ObjectProperty.iInf_eq_inverseImage_pi
#print axioms
  CategoryTheory.ObjectProperty.isAccessibleCategory_iInf_and_isClosedUnderCardinalFilteredColimits
#print axioms CategoryTheory.ObjectProperty.typeTopFamily
#print axioms CategoryTheory.ObjectProperty.typeTopFamily_iInf_iff
#print axioms CategoryTheory.ObjectProperty.typeTopIntersectionObject
#print axioms CategoryTheory.ObjectProperty.typeTopIntersection_accessible_and_closed
#print axioms AccessibleIntersectionConsumer.punit_mem_typeTopIntersection
#print axioms AccessibleIntersectionConsumer.diagonal_predicate
#print axioms AccessibleIntersectionConsumer.accessible_and_closed

end AccessibleIntersectionConsumer
