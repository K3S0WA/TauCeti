import TauCeti.CategoryTheory.Localization.HomotopyColimitsOpposite
import TauCeti.AlgebraicTopology.ModelCategory.HomotopySquareConsumer

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization
open HomotopicalAlgebra
open HomotopicalAlgebra.Projective
open HomotopicalAlgebra.Projective.CommutativeSquare

#print CategoryTheory.Localization.diagramLocalizationLeftOp
#print HomotopicalAlgebra.Projective.CommutativeSquare.op
#print HomotopicalAlgebra.Projective.CommutativeSquare.unop
#print HomotopicalAlgebra.Projective.CommutativeSquare.span
#print HomotopicalAlgebra.Projective.CommutativeSquare.cocone
#print HomotopicalAlgebra.Projective.CommutativeSquare.spanCone
#print HomotopicalAlgebra.Projective.CommutativeSquare.IsHomotopyCocartesian
#print HomotopicalAlgebra.Projective.CommutativeSquare.IsHomotopyCartesian
#print HomotopicalAlgebra.Projective.CommutativeSquare.id

#check CategoryTheory.Localization.diagramRightOp
#print axioms CategoryTheory.Localization.diagramRightOp

#check CategoryTheory.Localization.diagramLeftOpOp
#print axioms CategoryTheory.Localization.diagramLeftOpOp

#check CategoryTheory.Localization.functorLeftOpEquivalence
#print axioms CategoryTheory.Localization.functorLeftOpEquivalence

#check CategoryTheory.Localization.diagramLocalizationLeftOp
#print axioms CategoryTheory.Localization.diagramLocalizationLeftOp

#check CategoryTheory.Localization.diagramLocalizationLeftOp_isLocalization
#print axioms CategoryTheory.Localization.diagramLocalizationLeftOp_isLocalization

#check CategoryTheory.Localization.natIsoRightOp
#print axioms CategoryTheory.Localization.natIsoRightOp

#check CategoryTheory.Localization.homotopyConstLeftOpFac
#print axioms CategoryTheory.Localization.homotopyConstLeftOpFac

#check CategoryTheory.Localization.homotopyConstLeftOpIso
#print axioms CategoryTheory.Localization.homotopyConstLeftOpIso

#check CategoryTheory.Localization.homotopyConstLeftOpIso_hom_app
#print axioms CategoryTheory.Localization.homotopyConstLeftOpIso_hom_app

#check CategoryTheory.Localization.homotopyLimitConeπ_leftOp
#print axioms CategoryTheory.Localization.homotopyLimitConeπ_leftOp

#check CategoryTheory.Localization.homotopyLimitMap_leftOp
#print axioms CategoryTheory.Localization.homotopyLimitMap_leftOp

#check CategoryTheory.Localization.homotopyColimitObjLeftOpEquiv
#print axioms CategoryTheory.Localization.homotopyColimitObjLeftOpEquiv

#check CategoryTheory.Localization.diagramLocalizationLeftOpObjIso
#print axioms CategoryTheory.Localization.diagramLocalizationLeftOpObjIso

#check CategoryTheory.Localization.diagramOpEquiv
#print axioms CategoryTheory.Localization.diagramOpEquiv

#check CategoryTheory.Localization.homotopyColimitDiagramLeftOpEquiv
#print axioms CategoryTheory.Localization.homotopyColimitDiagramLeftOpEquiv

#check CategoryTheory.Localization.bijective_homotopyLimitMap_leftOp_iff
#print axioms CategoryTheory.Localization.bijective_homotopyLimitMap_leftOp_iff

#check CategoryTheory.Localization.isHomotopyColimitCocone_leftOp_iff
#print axioms CategoryTheory.Localization.isHomotopyColimitCocone_leftOp_iff

#check CategoryTheory.Localization.Functor.IsLocalization.rightOp
#print axioms CategoryTheory.Localization.Functor.IsLocalization.rightOp

#check HomotopicalAlgebra.Projective.CommutativeSquare.op
#print axioms HomotopicalAlgebra.Projective.CommutativeSquare.op

#check HomotopicalAlgebra.Projective.CommutativeSquare.unop
#print axioms HomotopicalAlgebra.Projective.CommutativeSquare.unop

#check HomotopicalAlgebra.Projective.CommutativeSquare.unop_op
#print axioms HomotopicalAlgebra.Projective.CommutativeSquare.unop_op

#check HomotopicalAlgebra.Projective.CommutativeSquare.op_unop
#print axioms HomotopicalAlgebra.Projective.CommutativeSquare.op_unop

#check HomotopicalAlgebra.Projective.CommutativeSquare.span
#print axioms HomotopicalAlgebra.Projective.CommutativeSquare.span

#check HomotopicalAlgebra.Projective.CommutativeSquare.cocone
#print axioms HomotopicalAlgebra.Projective.CommutativeSquare.cocone

#check HomotopicalAlgebra.Projective.CommutativeSquare.span_obj_zero
#print axioms HomotopicalAlgebra.Projective.CommutativeSquare.span_obj_zero

#check HomotopicalAlgebra.Projective.CommutativeSquare.span_obj_left
#print axioms HomotopicalAlgebra.Projective.CommutativeSquare.span_obj_left

#check HomotopicalAlgebra.Projective.CommutativeSquare.span_obj_right
#print axioms HomotopicalAlgebra.Projective.CommutativeSquare.span_obj_right

#check HomotopicalAlgebra.Projective.CommutativeSquare.cocone_pt
#print axioms HomotopicalAlgebra.Projective.CommutativeSquare.cocone_pt

#check HomotopicalAlgebra.Projective.CommutativeSquare.spanCone
#print axioms HomotopicalAlgebra.Projective.CommutativeSquare.spanCone

#check HomotopicalAlgebra.Projective.CommutativeSquare.spanCone_π_app
#print axioms HomotopicalAlgebra.Projective.CommutativeSquare.spanCone_π_app

#check HomotopicalAlgebra.Projective.CommutativeSquare.IsHomotopyCocartesian
#print axioms HomotopicalAlgebra.Projective.CommutativeSquare.IsHomotopyCocartesian

#check HomotopicalAlgebra.Projective.CommutativeSquare.IsHomotopyCartesian
#print axioms HomotopicalAlgebra.Projective.CommutativeSquare.IsHomotopyCartesian

#check HomotopicalAlgebra.Projective.CommutativeSquare.isHomotopyCocartesian_unop_iff
#print axioms HomotopicalAlgebra.Projective.CommutativeSquare.isHomotopyCocartesian_unop_iff

#check HomotopicalAlgebra.Projective.CommutativeSquare.isHomotopyCartesian_op_iff
#print axioms HomotopicalAlgebra.Projective.CommutativeSquare.isHomotopyCartesian_op_iff

#check HomotopicalAlgebra.Projective.CommutativeSquare.id
#print axioms HomotopicalAlgebra.Projective.CommutativeSquare.id

#check HomotopicalAlgebra.Projective.CommutativeSquare.op_id
#print axioms HomotopicalAlgebra.Projective.CommutativeSquare.op_id

#check HomotopicalAlgebra.Projective.CommutativeSquare.IsHomotopyCocartesian.of_bijective
#print axioms HomotopicalAlgebra.Projective.CommutativeSquare.IsHomotopyCocartesian.of_bijective

#check HomotopicalAlgebra.Projective.CommutativeSquare.IsHomotopyCocartesian.bijective
#print axioms HomotopicalAlgebra.Projective.CommutativeSquare.IsHomotopyCocartesian.bijective

#check HomotopicalAlgebra.Projective.CommutativeSquare.IsHomotopyCocartesian.desc
#print axioms HomotopicalAlgebra.Projective.CommutativeSquare.IsHomotopyCocartesian.desc

#check HomotopicalAlgebra.Projective.CommutativeSquare.IsHomotopyCocartesian.desc_spec
#print axioms HomotopicalAlgebra.Projective.CommutativeSquare.IsHomotopyCocartesian.desc_spec

#check HomotopicalAlgebra.Projective.CommutativeSquare.IsHomotopyCartesian.of_bijective
#print axioms HomotopicalAlgebra.Projective.CommutativeSquare.IsHomotopyCartesian.of_bijective

#check HomotopicalAlgebra.Projective.CommutativeSquare.IsHomotopyCartesian.bijective
#print axioms HomotopicalAlgebra.Projective.CommutativeSquare.IsHomotopyCartesian.bijective

#check HomotopicalAlgebra.Projective.CommutativeSquare.IsHomotopyCartesian.lift
#print axioms HomotopicalAlgebra.Projective.CommutativeSquare.IsHomotopyCartesian.lift

#check HomotopicalAlgebra.Projective.CommutativeSquare.IsHomotopyCartesian.lift_spec
#print axioms HomotopicalAlgebra.Projective.CommutativeSquare.IsHomotopyCartesian.lift_spec

#check HomotopicalAlgebra.Projective.CommutativeSquare.idIsColimit
#print axioms HomotopicalAlgebra.Projective.CommutativeSquare.idIsColimit

#check HomotopicalAlgebra.Projective.CommutativeSquare.id_isHomotopyCocartesian
#print axioms HomotopicalAlgebra.Projective.CommutativeSquare.id_isHomotopyCocartesian

#check HomotopicalAlgebra.Projective.CommutativeSquare.id_isHomotopyCartesian
#print axioms HomotopicalAlgebra.Projective.CommutativeSquare.id_isHomotopyCartesian

#check HomotopicalAlgebra.Projective.CommutativeSquare.initial_isHomotopyCocartesian
#print axioms HomotopicalAlgebra.Projective.CommutativeSquare.initial_isHomotopyCocartesian

#check HomotopicalAlgebra.Projective.CommutativeSquare.terminal_isHomotopyCartesian
#print axioms HomotopicalAlgebra.Projective.CommutativeSquare.terminal_isHomotopyCartesian


universe v u

variable {C : Type u} [Category.{v} C] [ModelCategory C]

example : IsHomotopyCocartesian (weakEquivalences C) (weakEquivalences C).Q
    (((weakEquivalences C).functorCategory WalkingSpan).Q) (id (⊥_ C)) :=
  initial_isHomotopyCocartesian _ _

example : IsHomotopyCartesian (weakEquivalences Cᵒᵖ).unop (weakEquivalences Cᵒᵖ).Q.rightOp
    (diagramLocalizationLeftOp (weakEquivalences Cᵒᵖ)
      (((weakEquivalences Cᵒᵖ).functorCategory WalkingSpan).Q)) (id (⊤_ C)) :=
  terminal_isHomotopyCartesian _ _
