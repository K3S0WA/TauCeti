import TauCeti.CategoryTheory.MorphismProperty.AlgebraicStrictRecognitionCells
import TauCeti.CategoryTheory.MorphismProperty.AlgebraicStrictRecognitionFactorization
import TauCeti.CategoryTheory.MorphismProperty.AlgebraicStrictRecognitionComposition

namespace StrictRecognitionConsumer

open CategoryTheory
open CategoryTheory.Monad
open CategoryTheory.MorphismProperty
open CategoryTheory.MorphismProperty.AlgebraicWFS.StrictRecognition

universe v u

variable {C : Type u} [Category.{v} C]

/-- The identity monad is a direct non-AWFS witness for the recognition data. -/
def identityData : IdentityConnectedData (Monad.id (Arrow C)) where
  identityAlgebra X := {
    str := 𝟙 _
    unit := Category.id_comp _
    assoc := by
      apply Arrow.hom_ext <;> rfl }
  identityMap {X Y} f := {
    f := Arrow.homMk f f (by simp)
    h := (Category.comp_id _).trans (Category.id_comp _).symm }
  identityMap_f _ := rfl
  connected a := {
    f := Arrow.homMk a.A.hom (𝟙 a.A.right) (by simp)
    h := by
      have ha : a.a = 𝟙 a.A := (Category.id_comp a.a).symm.trans a.unit
      let s : a.A ⟶ Arrow.mk (𝟙 a.A.right) :=
        Arrow.homMk a.A.hom (𝟙 a.A.right) (by simp)
      change s ≫ 𝟙 _ = a.a ≫ s
      rw [ha]
      exact (Category.comp_id _).trans (Category.id_comp _).symm }
  connected_f _ := rfl

/-- The raw normalized Prop4 input for the identity monad. -/
def rawRightMonad : AlgebraicWFS.Prop4.RightMonad (identityData (C := C)).topFactorizationData :=
  (identityData (C := C)).topRightMonad

example (f : Arrow C) :
    (((identityData (C := C)).normalizedMonad : Arrow C ⥤ Arrow C).obj f).right = f.right := rfl

example (f : Arrow C) :
    ((identityData (C := C)).topRightMonad.toMonad.η.app f).right = 𝟙 f.right := rfl

example (f : Arrow C) :
    (identityData (C := C)).factorizationZ.obj f =
      ((identityData (C := C)).normalizedMonad.obj f).left := rfl

section Presentation

open TauCeti StrictDoubleCategory DoubleCategoryStruct

variable (V : Category.{v} C)
  {D : StrictDoubleCategory C (inferInstance : Category.{v} C) V}
  (U : StrictDoubleFunctor D (@commutativeSquares C (inferInstance : Category.{v} C)))
local instance : Category.{max v s} (VerticalArrow D) := verticalArrowCategory (D := D)

variable {F : Arrow C ⥤ VerticalArrow D}

example (P : Presentation (inferInstance : Category.{v} C) V U F) :
    RawCodomainCells P.adj :=
  @Presentation.rawCodomainCells C (inferInstance : Category.{v} C) V D U F P

example (P : Presentation (inferInstance : Category.{v} C) V U F) (a b : P.adj.toMonad.Algebra)
    (hab : a.A.right = b.A.left) :
    ((totalArrowFunctor (D := D) (inferInstance : Category.{v} C) V U).obj
      (@Presentation.precomposite C (inferInstance : Category.{v} C) V D U F P a b hab)).left =
      (@Presentation.compositeArrow C (inferInstance : Category.{v} C) V D U F P a b hab).left :=
  @Presentation.precomposite_left C (inferInstance : Category.{v} C) V D U F P a b hab

example (P : Presentation (inferInstance : Category.{v} C) V U F) (X : C) :
    (@Presentation.identityAlgebra C (inferInstance : Category.{v} C) V D U F P X).val.A =
      Arrow.mk (𝟙 X) := rfl

example (P : Presentation (inferInstance : Category.{v} C) V U F)
    (a b : P.adj.toMonad.Algebra) (hab : a.A.right = b.A.left) :
    CIso (inferInstance : Category.{v} C)
      ((totalArrowFunctor (D := D) (inferInstance : Category.{v} C) V U).obj
        (@Presentation.precomposite C (inferInstance : Category.{v} C) V D U F P a b hab))
      (@Presentation.compositeArrow C (inferInstance : Category.{v} C) V D U F P a b hab) :=
  @Presentation.precompositeIso C (inferInstance : Category.{v} C) V D U F P a b hab

example (P : Presentation (inferInstance : Category.{v} C) V U F)
    (a b : P.adj.toMonad.Algebra) (hab : a.A.right = b.A.left) :
    ExactAlgebra (inferInstance : Category.{v} C) P.adj.toMonad
      (@Presentation.compositeArrow C (inferInstance : Category.{v} C) V D U F P a b hab) :=
  @Presentation.compositeAlgebra C (inferInstance : Category.{v} C) V D U F P a b hab

end Presentation

#print axioms identityData
#print axioms rawRightMonad

open CategoryTheory.Monad.IdentityConnectedData
#print axioms rightMonadIsoNormalizedMonad

open CategoryTheory.MorphismProperty.AlgebraicWFS.StrictRecognition.Presentation
#print axioms rawCodomainCells
#print axioms identityConnectedData
#print axioms identityAlgebra
#print axioms precompose
#print axioms precomposite_left
#print axioms precomposite_right
#print axioms precompositeIso
#print axioms compositeAlgebra

end StrictRecognitionConsumer
