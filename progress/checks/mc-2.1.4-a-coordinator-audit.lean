import TauCeti.AlgebraicTopology.ModelCategory.QuillenFibrantConsumer

open CategoryTheory MorphismProperty
open HomotopicalAlgebra

universe v v' u u'

namespace StatementAudit

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {D : Type u'} [Category.{v'} D] [ModelCategory D]
  {F : C ⥤ D} {G : D ⥤ C}

/-- Independently restated exact target, elaborated by direct application. -/
theorem exact_target (adj : F ⊣ G) : adj.IsQuillen ↔
    cofibrations C ≤ (cofibrations D).inverseImage F ∧
      ∀ ⦃X Y : D⦄ (p : X ⟶ Y), IsFibrant X → IsFibrant Y →
        fibrations D p → fibrations C (G.map p) :=
  adj.isQuillen_iff_cofibrations_le_and_fibrations_le_of_isFibrant

end StatementAudit

#check @HomotopicalAlgebra.weakEquivalence_of_hasLiftingProperty_of_isFibrant
#check @CategoryTheory.Adjunction.isRightQuillen_of_cofibrations_le_and_fibrations_le_of_isFibrant
#check @CategoryTheory.Adjunction.isQuillen_iff_cofibrations_le_and_fibrations_le_of_isFibrant
#check @HomotopicalAlgebra.QuillenFibrantConsumer.identity_quillen_of_restricted
#check @HomotopicalAlgebra.QuillenFibrantConsumer.identity_restricted_of_quillen

#print axioms HomotopicalAlgebra.weakEquivalence_of_hasLiftingProperty_of_isFibrant
#print axioms CategoryTheory.Adjunction.isRightQuillen_of_cofibrations_le_and_fibrations_le_of_isFibrant
#print axioms CategoryTheory.Adjunction.isQuillen_iff_cofibrations_le_and_fibrations_le_of_isFibrant
#print axioms HomotopicalAlgebra.QuillenFibrantConsumer.identity_cofibrations_le
#print axioms HomotopicalAlgebra.QuillenFibrantConsumer.identity_fibrations_of_isFibrant
#print axioms HomotopicalAlgebra.QuillenFibrantConsumer.identity_quillen_of_restricted
#print axioms HomotopicalAlgebra.QuillenFibrantConsumer.identity_restricted_of_quillen
#print axioms StatementAudit.exact_target
