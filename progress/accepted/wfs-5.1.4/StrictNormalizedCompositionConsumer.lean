import TauCeti.CategoryTheory.MorphismProperty.AlgebraicStrictRecognitionNormalizedComposition

universe s v u w

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.StrictRecognition.Presentation

open CategoryTheory
open TauCeti StrictDoubleCategory DoubleCategoryStruct
open CategoryTheory.Monad

variable {C : Type u} (H : Category.{v} C) (V : Category.{w} C)
  {D : StrictDoubleCategory.{s} C H V}
  (U : StrictDoubleFunctor D (@commutativeSquares C H))

local instance : Category.{max v s} (VerticalArrow D) := verticalArrowCategory (D := D)

variable {F : CArrow H ⥤ VerticalArrow D}
  (P : Presentation (D := D) H V U F)

example (X : C) : (P.topComposition H V U).toCompositionOps.identity X =
    P.normalizedIdentity H V U P.identityConnectedData.topRightMonad
      (P.originalMonadIsoTopRightMonad H V U) X :=
  P.topComposition_identity H V U X

example {X Y Z : C} {f : Edge H X Y} {g : Edge H Y Z}
    (a : @Prop4.AlgebraOn C H (⊤ : @MorphismProperty C H.toCategoryStruct) ⊤
      P.identityConnectedData.topFactorizationData P.identityConnectedData.topRightMonad
      (@Arrow.mk C H _ _ f))
    (b : @Prop4.AlgebraOn C H (⊤ : @MorphismProperty C H.toCategoryStruct) ⊤
      P.identityConnectedData.topFactorizationData P.identityConnectedData.topRightMonad
      (@Arrow.mk C H _ _ g)) :
    (P.topComposition H V U).toCompositionOps.comp a b =
      P.normalizedComposite H V U P.identityConnectedData.topRightMonad
        (P.originalMonadIsoTopRightMonad H V U) a b :=
  P.topComposition_comp H V U a b

example {X Y : C} (f : Prop4.VerticalAlgebra P.identityConnectedData.topRightMonad X Y) :
    (P.topComposition H V U).vcomp ((P.topComposition H V U).id X) f = f :=
  (P.topComposition H V U).id_comp f

example {X Y : C} (f : Prop4.VerticalAlgebra P.identityConnectedData.topRightMonad X Y) :
    (P.topComposition H V U).vcomp f ((P.topComposition H V U).id Y) = f :=
  (P.topComposition H V U).comp_id f

example {X Y Z W : C}
    (f : Prop4.VerticalAlgebra P.identityConnectedData.topRightMonad X Y)
    (g : Prop4.VerticalAlgebra P.identityConnectedData.topRightMonad Y Z)
    (h : Prop4.VerticalAlgebra P.identityConnectedData.topRightMonad Z W) :
    (P.topComposition H V U).vcomp ((P.topComposition H V U).vcomp f g) h =
      (P.topComposition H V U).vcomp f ((P.topComposition H V U).vcomp g h) :=
  (P.topComposition H V U).assoc f g h

example : (P.topAWFS H V U).fact = P.identityConnectedData.topFactorizationData :=
  P.topAWFS_fact H V U

example : (P.topAWFS H V U).toMonad = P.identityConnectedData.topRightMonad.toMonad :=
  P.topAWFS_toMonad H V U

#print axioms originalLeftUnitSquare
#print axioms originalRightUnitSquare
#print axioms originalAssocSquare
#print axioms normalizedCompositeCell
#print axioms normalizedIdentityCell
#print axioms normalizedLeftUnitCell
#print axioms normalizedRightUnitCell
#print axioms normalizedAssocCell
#print axioms normalizedComposition
#print axioms topComposition
#print axioms topAWFS
#print axioms topAWFS_fact
#print axioms topAWFS_toMonad
#print axioms topAWFSMonadIsoNormalizedMonad
#print axioms topAWFSMonadIsoOriginalMonad

end CategoryTheory.MorphismProperty.AlgebraicWFS.StrictRecognition.Presentation
