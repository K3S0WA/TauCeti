import TauCeti.CategoryTheory.Inserter.Algebra
import Mathlib.CategoryTheory.Types.Basic

open CategoryTheory

namespace TauCeti.AccessibleLimitsChecks

/-- The identity algebra on `Bool` for the identity endofunctor. -/
def boolAlgebra : Endofunctor.Algebra (𝟭 (Type)) where
  a := Bool
  str := 𝟙 _

/-- The identity coalgebra on `Bool` for the identity endofunctor. -/
def boolCoalgebra : Endofunctor.Coalgebra (𝟭 (Type)) where
  V := Bool
  str := 𝟙 _

/-- A nonidentity morphism in the base category of types. -/
def boolNot : Bool ⟶ Bool :=
  TypeCat.ofHom fun b ↦ !b

/-- Boolean negation as an endomorphism of the identity algebra. -/
def boolNotAlgebraHom : boolAlgebra ⟶ boolAlgebra where
  f := boolNot
  h := by simp [boolAlgebra]

/-- Boolean negation as an endomorphism of the identity coalgebra. -/
def boolNotCoalgebraHom : boolCoalgebra ⟶ boolCoalgebra where
  f := boolNot
  h := by simp [boolCoalgebra]

example : boolNot true = false :=
  rfl

example :
    ((Endofunctor.Algebra.toInserter (𝟭 (Type))).map boolNotAlgebraHom).hom = boolNot :=
  rfl

example :
    ((Endofunctor.Coalgebra.toInserter (𝟭 (Type))).map boolNotCoalgebraHom).hom = boolNot :=
  rfl

example :
    ((Endofunctor.Algebra.ofInserter (𝟭 (Type))).map
      ((Endofunctor.Algebra.toInserter (𝟭 (Type))).map boolNotAlgebraHom)).f = boolNot :=
  rfl

example :
    ((Endofunctor.Coalgebra.ofInserter (𝟭 (Type))).map
      ((Endofunctor.Coalgebra.toInserter (𝟭 (Type))).map boolNotCoalgebraHom)).f = boolNot :=
  rfl

example :
    ((Endofunctor.Algebra.inserterUnitIso (𝟭 (Type))).hom.app boolAlgebra).f = 𝟙 Bool :=
  Endofunctor.Algebra.inserterUnitIso_hom_app_f (𝟭 (Type)) boolAlgebra

example :
    ((Endofunctor.Coalgebra.inserterUnitIso (𝟭 (Type))).hom.app boolCoalgebra).f = 𝟙 Bool :=
  Endofunctor.Coalgebra.inserterUnitIso_hom_app_f (𝟭 (Type)) boolCoalgebra

example :
    ((Endofunctor.Algebra.inserterCounitIso (𝟭 (Type))).hom.app
      ((Endofunctor.Algebra.toInserter (𝟭 (Type))).obj boolAlgebra)).hom = 𝟙 Bool := by
  simp [boolAlgebra]

example :
    ((Endofunctor.Coalgebra.inserterCounitIso (𝟭 (Type))).hom.app
      ((Endofunctor.Coalgebra.toInserter (𝟭 (Type))).obj boolCoalgebra)).hom = 𝟙 Bool := by
  simp [boolCoalgebra]

example :
    (((Endofunctor.Algebra.inserterEquivalence (𝟭 (Type))).functor).map
      boolNotAlgebraHom).hom = boolNot :=
  rfl

example :
    (((Endofunctor.Coalgebra.inserterEquivalence (𝟭 (Type))).functor).map
      boolNotCoalgebraHom).hom = boolNot :=
  rfl

example :
    (((Endofunctor.Algebra.inserterEquivalence (𝟭 (Type))).inverse).map
      (((Endofunctor.Algebra.inserterEquivalence (𝟭 (Type))).functor).map
        boolNotAlgebraHom)).f = boolNot :=
  rfl

example :
    (((Endofunctor.Coalgebra.inserterEquivalence (𝟭 (Type))).inverse).map
      (((Endofunctor.Coalgebra.inserterEquivalence (𝟭 (Type))).functor).map
        boolNotCoalgebraHom)).f = boolNot :=
  rfl

end TauCeti.AccessibleLimitsChecks
