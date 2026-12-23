import TauCeti.AlgebraicTopology.ModelCategory.QuillenBifunctorConsumer

open CategoryTheory Limits MorphismProperty
open HomotopicalAlgebra

#check @IsLeftQuillenBifunctor
#check @IsLeftQuillenBifunctor.preservesInitial_left
#check @IsLeftQuillenBifunctor.preservesInitial_right
#check @IsLeftQuillenBifunctor.preservesColimitsOfShape_left
#check @IsLeftQuillenBifunctor.preservesColimitsOfShape_right
#check @IsLeftQuillenBifunctor.isLeftQuillen_obj
#check @IsLeftQuillenBifunctor.isLeftQuillen_flip_obj
#check @IsLeftQuillenBifunctor.brown_hypotheses
#check @IsLeftQuillenBifunctor.totalLeftDerived₂
#check @IsLeftQuillenBifunctor.totalLeftDerivedCounit₂
#check @IsLeftQuillenBifunctor.isLeftDerivedFunctor₂_totalLeftDerived₂
#check @IsLeftQuillenBifunctor.hasLeftDerivedFunctor₂
#check @HomotopicalAlgebra.QuillenBifunctorConsumer.constantInitial
#check @HomotopicalAlgebra.QuillenBifunctorConsumer.isInitialConstantInitialPushoutObjObjPt
#check @HomotopicalAlgebra.QuillenBifunctorConsumer.isIso_constantInitial_pushoutObjObjι
#check @HomotopicalAlgebra.QuillenBifunctorConsumer.isLeftQuillenBifunctor_constantInitial
#check @HomotopicalAlgebra.QuillenBifunctorConsumer.isLeftDerivedFunctor₂_totalLeftDerived₂_constantInitial

section InstanceChecks

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C₁ : Type u₁} [Category.{v₁} C₁] [ModelCategory C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [ModelCategory C₂]
  {C₃ : Type u₃} [Category.{v₃} C₃] [ModelCategory C₃]
  (F : C₁ ⥤ C₂ ⥤ C₃) [IsLeftQuillenBifunctor F]
  (X : C₁) [IsCofibrant X] (Y : C₂) [IsCofibrant Y]

#synth IsLeftQuillen (F.obj X)
#synth IsLeftQuillen (F.flip.obj Y)

end InstanceChecks

#print axioms HomotopicalAlgebra.IsLeftQuillenBifunctor
#print axioms HomotopicalAlgebra.IsLeftQuillenBifunctor.preservesInitial_left
#print axioms HomotopicalAlgebra.IsLeftQuillenBifunctor.preservesInitial_right
#print axioms HomotopicalAlgebra.IsLeftQuillenBifunctor.isLeftQuillen_obj
#print axioms HomotopicalAlgebra.IsLeftQuillenBifunctor.isLeftQuillen_flip_obj
#print axioms HomotopicalAlgebra.IsLeftQuillenBifunctor.brown_hypotheses
#print axioms HomotopicalAlgebra.IsLeftQuillenBifunctor.totalLeftDerived₂
#print axioms HomotopicalAlgebra.IsLeftQuillenBifunctor.totalLeftDerivedCounit₂
#print axioms HomotopicalAlgebra.IsLeftQuillenBifunctor.isLeftDerivedFunctor₂_totalLeftDerived₂
#print axioms HomotopicalAlgebra.IsLeftQuillenBifunctor.hasLeftDerivedFunctor₂
#print axioms HomotopicalAlgebra.QuillenBifunctorConsumer.constantInitial
#print axioms HomotopicalAlgebra.QuillenBifunctorConsumer.isInitialConstantInitialPushoutObjObjPt
#print axioms HomotopicalAlgebra.QuillenBifunctorConsumer.isIso_constantInitial_pushoutObjObjι
#print axioms HomotopicalAlgebra.QuillenBifunctorConsumer.isLeftQuillenBifunctor_constantInitial
#print axioms HomotopicalAlgebra.QuillenBifunctorConsumer.isLeftDerivedFunctor₂_totalLeftDerived₂_constantInitial
