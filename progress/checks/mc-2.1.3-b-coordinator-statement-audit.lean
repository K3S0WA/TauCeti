import TauCeti.AlgebraicTopology.ModelCategory.DerivedAdjunctionConsumer

open CategoryTheory MorphismProperty
open HomotopicalAlgebra

universe v v' v'' v''' u u' u'' u'''

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {D : Type u'} [Category.{v'} D] [ModelCategory D]

theorem roadmap_exists_derived_adjunction {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    [IsLeftQuillen F] {HC : Type u''} [Category.{v''} HC]
    {HD : Type u'''} [Category.{v'''} HD] (LC : C ⥤ HC)
    [LC.IsLocalization (weakEquivalences C)] (LD : D ⥤ HD)
    [LD.IsLocalization (weakEquivalences D)] :
    ∃ (LF : HC ⥤ HD) (RG : HD ⥤ HC) (α : LC ⋙ LF ⟶ F ⋙ LD) (β : G ⋙ LC ⟶ LD ⋙ RG),
      LF.IsLeftDerivedFunctor α (weakEquivalences C) ∧
        RG.IsRightDerivedFunctor β (weakEquivalences D) ∧
        ∃ adj' : LF ⊣ RG,
          (∀ X : C, adj'.unit.app (LC.obj X) ≫ RG.map (α.app X) =
            LC.map (adj.unit.app X) ≫ β.app (F.obj X)) ∧
          ∀ Y : D, LF.map (β.app Y) ≫ adj'.counit.app (LD.obj Y) =
            α.app (G.obj Y) ≫ LD.map (adj.counit.app Y) :=
  exists_derived_adjunction adj LC LD

#check @CategoryTheory.Adjunction.CompatibleDerivedAdjunction
#check @CategoryTheory.Adjunction.compatibleDerivedAdjunction
#check @CategoryTheory.Adjunction.CompatibleDerivedAdjunction.toAdjunction
#check @CategoryTheory.Adjunction.CompatibleDerivedAdjunction.unit_fac_app
#check @CategoryTheory.Adjunction.CompatibleDerivedAdjunction.counit_fac_app
#check @isLeftDerivedFunctor_totalLeftDerived_comp
#check @isRightDerivedFunctor_totalRightDerived_comp
#check @derivedAdjunction
#check @derivedAdjunction_unit_fac_app
#check @derivedAdjunction_counit_fac_app
#check @exists_derived_adjunction
#check @HomotopicalAlgebra.DerivedAdjunctionConsumer.setsLF
#check @HomotopicalAlgebra.DerivedAdjunctionConsumer.setsRG
#check @HomotopicalAlgebra.DerivedAdjunctionConsumer.setsDerivedAdjunction
#check @HomotopicalAlgebra.DerivedAdjunctionConsumer.setsUnitCompatibility
#check @HomotopicalAlgebra.DerivedAdjunctionConsumer.setsCounitCompatibility
