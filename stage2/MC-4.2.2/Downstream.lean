import TauCeti.AlgebraicTopology.ModelCategory.Smith

open CategoryTheory Limits HomotopicalAlgebra

universe w v u

#check @CategoryTheory.MorphismProperty.IsDenseBetween
#check @CategoryTheory.MorphismProperty.IsDenseBetween.of
#check @CategoryTheory.MorphismProperty.IsDenseBetween.exists_factorization
#check @CategoryTheory.MorphismProperty.exists_isSmall_isDenseBetween
#check @CategoryTheory.MorphismProperty.llp_rlp_le_of_le_of_isStable
#check @CategoryTheory.MorphismProperty.llp_rlp_eq_inf_of_isDenseBetween
#check @HomotopicalAlgebra.smithModelCategory
#check @HomotopicalAlgebra.weakEquivalences_smithModelCategory
#check @HomotopicalAlgebra.cofibrations_smithModelCategory
#check @HomotopicalAlgebra.fibrations_smithModelCategory
#check @HomotopicalAlgebra.trivialCofibrations_smithModelCategory
#check @HomotopicalAlgebra.trivialFibrations_smithModelCategory
#check @HomotopicalAlgebra.exists_modelCategory_of_smith

namespace CategoryTheory.MorphismProperty

/-- The public density introduction rule works through an ordinary downstream import. -/
example : IsDenseBetween
    (ofHoms (fun f : Arrow (Discrete (Fin 2)) ↦ f.hom))
    (⊤ : MorphismProperty (Discrete (Fin 2))) (⊤ : MorphismProperty (Discrete (Fin 2))) :=
  .of (by
    intro A B i _ X Y f _ sq
    exact ⟨A, B, i, .mk (Arrow.mk i), 𝟙 _, sq, Category.id_comp _⟩)

end CategoryTheory.MorphismProperty

#print axioms CategoryTheory.MorphismProperty.IsDenseBetween.of
#print axioms CategoryTheory.MorphismProperty.IsDenseBetween.exists_factorization
#print axioms CategoryTheory.MorphismProperty.inf_rlp_le_rlp_of_isDenseBetween
#print axioms CategoryTheory.MorphismProperty.exists_isSmall_isDenseBetween
#print axioms CategoryTheory.MorphismProperty.llp_rlp_le_of_le_of_isStable
#print axioms CategoryTheory.MorphismProperty.llp_rlp_eq_inf_of_isDenseBetween
#print axioms HomotopicalAlgebra.smithModelCategory
#print axioms HomotopicalAlgebra.weakEquivalences_smithModelCategory
#print axioms HomotopicalAlgebra.cofibrations_smithModelCategory
#print axioms HomotopicalAlgebra.fibrations_smithModelCategory
#print axioms HomotopicalAlgebra.trivialCofibrations_smithModelCategory
#print axioms HomotopicalAlgebra.trivialFibrations_smithModelCategory
#print axioms HomotopicalAlgebra.exists_modelCategory_of_smith
