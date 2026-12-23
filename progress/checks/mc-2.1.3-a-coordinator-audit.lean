import TauCeti.AlgebraicTopology.ModelCategory.DerivedAdjunctionConsumer

open CategoryTheory MorphismProperty
open HomotopicalAlgebra

#check @HomotopicalAlgebra.Quillen.totalLeftDerived
#check @HomotopicalAlgebra.Quillen.totalLeftDerivedCounit
#check @HomotopicalAlgebra.Quillen.isLeftDerivedFunctor_totalLeftDerived
#check @HomotopicalAlgebra.Quillen.totalRightDerived
#check @HomotopicalAlgebra.Quillen.totalRightDerivedUnit
#check @HomotopicalAlgebra.Quillen.isRightDerivedFunctor_totalRightDerived
#check @HomotopicalAlgebra.Quillen.derived
#check @HomotopicalAlgebra.Quillen.derived_unit_comp
#check @HomotopicalAlgebra.Quillen.derived_map_counit
#check @HomotopicalAlgebra.exists_derived_adjunction
#check @HomotopicalAlgebra.DerivedAdjunctionConsumer.ConsumerC
#check @HomotopicalAlgebra.DerivedAdjunctionConsumer.canonicalModelCategory
#check @HomotopicalAlgebra.DerivedAdjunctionConsumer.leftDerived
#check @HomotopicalAlgebra.DerivedAdjunctionConsumer.counit
#check @HomotopicalAlgebra.DerivedAdjunctionConsumer.rightDerived
#check @HomotopicalAlgebra.DerivedAdjunctionConsumer.unit
#check @HomotopicalAlgebra.DerivedAdjunctionConsumer.derivedAdjunction
#check @HomotopicalAlgebra.DerivedAdjunctionConsumer.leftDerived_isLeftDerivedFunctor
#check @HomotopicalAlgebra.DerivedAdjunctionConsumer.rightDerived_isRightDerivedFunctor
#check @HomotopicalAlgebra.DerivedAdjunctionConsumer.unit_compatibility
#check @HomotopicalAlgebra.DerivedAdjunctionConsumer.counit_compatibility
#check @HomotopicalAlgebra.DerivedAdjunctionConsumer.compatibility_initial

#print axioms HomotopicalAlgebra.Quillen.totalLeftDerived
#print axioms HomotopicalAlgebra.Quillen.totalLeftDerivedCounit
#print axioms HomotopicalAlgebra.Quillen.isLeftDerivedFunctor_totalLeftDerived
#print axioms HomotopicalAlgebra.Quillen.totalRightDerived
#print axioms HomotopicalAlgebra.Quillen.totalRightDerivedUnit
#print axioms HomotopicalAlgebra.Quillen.isRightDerivedFunctor_totalRightDerived
#print axioms HomotopicalAlgebra.Quillen.derived
#print axioms HomotopicalAlgebra.Quillen.derived_unit_comp
#print axioms HomotopicalAlgebra.Quillen.derived_map_counit
#print axioms HomotopicalAlgebra.exists_derived_adjunction
#print axioms HomotopicalAlgebra.DerivedAdjunctionConsumer.canonicalModelCategory
#print axioms HomotopicalAlgebra.DerivedAdjunctionConsumer.leftDerived
#print axioms HomotopicalAlgebra.DerivedAdjunctionConsumer.counit
#print axioms HomotopicalAlgebra.DerivedAdjunctionConsumer.rightDerived
#print axioms HomotopicalAlgebra.DerivedAdjunctionConsumer.unit
#print axioms HomotopicalAlgebra.DerivedAdjunctionConsumer.derivedAdjunction
#print axioms HomotopicalAlgebra.DerivedAdjunctionConsumer.leftDerived_isLeftDerivedFunctor
#print axioms HomotopicalAlgebra.DerivedAdjunctionConsumer.rightDerived_isRightDerivedFunctor
#print axioms HomotopicalAlgebra.DerivedAdjunctionConsumer.unit_compatibility
#print axioms HomotopicalAlgebra.DerivedAdjunctionConsumer.counit_compatibility
#print axioms HomotopicalAlgebra.DerivedAdjunctionConsumer.compatibility_initial

namespace HomotopicalAlgebra

universe v v' v'' v''' u u' u'' u'''

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {D : Type u'} [Category.{v'} D] [ModelCategory D]

/-- Independent elaboration of the exact required quantifier order and equations. -/
example {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [IsLeftQuillen F]
    {HC : Type u''} [Category.{v''} HC] {HD : Type u'''} [Category.{v'''} HD]
    (LC : C ⥤ HC) [LC.IsLocalization (weakEquivalences C)] (LD : D ⥤ HD)
    [LD.IsLocalization (weakEquivalences D)] :
    ∃ (LF : HC ⥤ HD) (RG : HD ⥤ HC) (α : LC ⋙ LF ⟶ F ⋙ LD)
      (β : G ⋙ LC ⟶ LD ⋙ RG),
      LF.IsLeftDerivedFunctor α (weakEquivalences C) ∧
        RG.IsRightDerivedFunctor β (weakEquivalences D) ∧
        ∃ adj' : LF ⊣ RG,
          (∀ X : C, adj'.unit.app (LC.obj X) ≫ RG.map (α.app X) =
            LC.map (adj.unit.app X) ≫ β.app (F.obj X)) ∧
          ∀ Y : D, LF.map (β.app Y) ≫ adj'.counit.app (LD.obj Y) =
            α.app (G.obj Y) ≫ LD.map (adj.counit.app Y) :=
  exists_derived_adjunction adj LC LD

end HomotopicalAlgebra
