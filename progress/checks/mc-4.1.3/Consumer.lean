module

public import TauCeti.AlgebraicTopology.ModelCategory.AccessibleClasses
public import TauCeti.AlgebraicTopology.ModelCategory.AccessibleConsumer

public section

open CategoryTheory Limits MorphismProperty

namespace AccessibleClassesConsumer

open HomotopicalAlgebra HomotopicalAlgebra.AccessibleModelConsumer
open HomotopicalAlgebra.IsCombinatorialModel

universe w

local instance typeModel : ModelCategory (Type w) := typeModelCategoryInstance

local instance emptySmall : (⊥ : MorphismProperty (Type w)).IsSmall.{w} :=
  emptyMorphismProperty_isSmall

section ClassPredicates

local instance typeWeak : CategoryWithWeakEquivalences (Type w) := typeWeakEquivalences

local instance typeFib : CategoryWithFibrations (Type w) := typeFibrations

/-- Every map is a weak equivalence in the empty-generator model on types. -/
theorem weakEquivalences_type_eq_top : weakEquivalences (Type w) = ⊤ := rfl

/-- Every map is a fibration in the empty-generator model on types. -/
theorem fibrations_type_eq_top : fibrations (Type w) = ⊤ := rfl

/-- Every map is a trivial fibration in the empty-generator model on types. -/
theorem trivialFibrations_type_eq_top : trivialFibrations (Type w) = ⊤ :=
  trivialFibrations_type

end ClassPredicates

/-- The weak-equivalence accessibility theorem specializes to the empty-generator model. -/
theorem type_weakEquivalences_accessible_and_closed :
    IsAccessibleCategory.{w} (weakEquivalences (Type w)).objectPropertyArrow.FullSubcategory ∧
      ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
        (weakEquivalences (Type w)).objectPropertyArrow.IsClosedUnderCardinalFilteredColimits
          κ := by
  let h := type_isCombinatorialModel.{w}
  exact h.isAccessibleCategory_weakEquivalences_and_isClosedUnderCardinalFilteredColimits

/-- The fibration accessibility theorem specializes to the empty-generator model. -/
theorem type_fibrations_accessible_and_closed :
    IsAccessibleCategory.{w} (fibrations (Type w)).objectPropertyArrow.FullSubcategory ∧
      ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
        (fibrations (Type w)).objectPropertyArrow.IsClosedUnderCardinalFilteredColimits κ := by
  let h := type_isCombinatorialModel.{w}
  exact h.isAccessibleCategory_fibrations_and_isClosedUnderCardinalFilteredColimits

/-- The trivial-fibration accessibility theorem specializes to the empty-generator model. -/
theorem type_trivialFibrations_accessible_and_closed :
    IsAccessibleCategory.{w} (trivialFibrations (Type w)).objectPropertyArrow.FullSubcategory ∧
      ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
        (trivialFibrations (Type w)).objectPropertyArrow.IsClosedUnderCardinalFilteredColimits
          κ := by
  let h := type_isCombinatorialModel.{w}
  exact h.isAccessibleCategory_trivialFibrations_and_isClosedUnderCardinalFilteredColimits

/-- Weak equivalences in the empty-generator model form a replete full subcategory. -/
theorem type_weakEquivalences_replete :
    (weakEquivalences (Type w)).objectPropertyArrow.IsClosedUnderIsomorphisms :=
  inferInstance

/-- Fibrations in the empty-generator model form a replete full subcategory. -/
theorem type_fibrations_replete :
    (fibrations (Type w)).objectPropertyArrow.IsClosedUnderIsomorphisms :=
  inferInstance

/-- Trivial fibrations in the empty-generator model form a replete full subcategory. -/
theorem type_trivialFibrations_replete :
    (trivialFibrations (Type w)).objectPropertyArrow.IsClosedUnderIsomorphisms :=
  inferInstance

#print axioms
  isAccessibleCategory_weakEquivalences_and_isClosedUnderCardinalFilteredColimits
#print axioms
  isAccessibleCategory_fibrations_and_isClosedUnderCardinalFilteredColimits
#print axioms
  isAccessibleCategory_trivialFibrations_and_isClosedUnderCardinalFilteredColimits
#print axioms type_weakEquivalences_accessible_and_closed
#print axioms type_fibrations_accessible_and_closed
#print axioms type_trivialFibrations_accessible_and_closed
#print axioms type_weakEquivalences_replete
#print axioms type_fibrations_replete
#print axioms type_trivialFibrations_replete

end AccessibleClassesConsumer
