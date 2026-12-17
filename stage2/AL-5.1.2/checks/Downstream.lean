import TauCeti.CategoryTheory.Presentable.AlgebraEquifiers

open CategoryTheory

namespace AlgebraEquifiersDownstreamCheck

/-- A concrete pointed algebra, using only declarations available through the ordinary import. -/
def pointedInt : PointedEndofunctor.Algebra (𝟭 (Type)) (𝟙 (𝟭 (Type))) :=
  PointedEndofunctor.Algebra.identity ℤ

/-- A non-identity base-category morphism lifted to `pointedInt`. -/
def pointedNeg : pointedInt ⟶ pointedInt where
  f := TypeCat.ofHom (fun n : ℤ ↦ -n)
  comm := by simp [pointedInt, PointedEndofunctor.Algebra.identity]

/-- A concrete copointed coalgebra. -/
def copointedInt : CopointedEndofunctor.Coalgebra (𝟭 (Type)) (𝟙 (𝟭 (Type))) :=
  CopointedEndofunctor.Coalgebra.identity ℤ

/-- The same non-identity base morphism as a copointed-coalgebra morphism. -/
def copointedNeg : copointedInt ⟶ copointedInt where
  f := TypeCat.ofHom (fun n : ℤ ↦ -n)
  comm := by simp [copointedInt, CopointedEndofunctor.Coalgebra.identity]

/-- A concrete algebra for the identity monad. -/
def monadInt : (Monad.id (Type)).Algebra where
  A := ℤ
  a := 𝟙 ℤ
  unit := by simp [Monad.id]
  assoc := by simp [Monad.id]

/-- A non-identity morphism of identity-monad algebras. -/
def monadNeg : monadInt ⟶ monadInt where
  f := TypeCat.ofHom (fun n : ℤ ↦ -n)
  h := by simp [monadInt, Monad.id]

/-- A concrete coalgebra for the identity comonad. -/
def comonadInt : (Comonad.id (Type)).Coalgebra where
  A := ℤ
  a := 𝟙 ℤ
  counit := by simp [Comonad.id]
  coassoc := by simp [Comonad.id]

/-- A non-identity morphism of identity-comonad coalgebras. -/
def comonadNeg : comonadInt ⟶ comonadInt where
  f := TypeCat.ofHom (fun n : ℤ ↦ -n)
  h := by simp [comonadInt, Comonad.id]

example : ((PointedEndofunctor.Algebra.unitEquifierEquivalence (𝟭 (Type))
    (𝟙 (𝟭 (Type)))).unit.app pointedInt).f = 𝟙 ℤ := by
  simp [pointedInt]

example : ((CopointedEndofunctor.Coalgebra.counitEquifierEquivalence (𝟭 (Type))
    (𝟙 (𝟭 (Type)))).unit.app copointedInt).f = 𝟙 ℤ := by
  simp [copointedInt]

example : ((Monad.algebraEquifierEquivalence (Monad.id (Type))).unit.app monadInt).f =
    𝟙 ℤ := by
  simp [monadInt]

example : ((Comonad.coalgebraEquifierEquivalence (Comonad.id (Type))).unit.app
    comonadInt).f = 𝟙 ℤ := by
  simp [comonadInt]

example : ((PointedEndofunctor.Algebra.toUnitEquifier (𝟭 (Type)) (𝟙 (𝟭 (Type)))).map
    pointedNeg).hom.hom = TypeCat.ofHom (fun n : ℤ ↦ -n) :=
  rfl

example : ((Monad.toAlgebraEquifier (Monad.id (Type))).map monadNeg).hom.hom =
    TypeCat.ofHom (fun n : ℤ ↦ -n) :=
  rfl

example : ((CopointedEndofunctor.Coalgebra.toCounitEquifier (𝟭 (Type))
    (𝟙 (𝟭 (Type)))).map copointedNeg).hom.hom = TypeCat.ofHom (fun n : ℤ ↦ -n) :=
  rfl

example : ((Comonad.toCoalgebraEquifier (Comonad.id (Type))).map comonadNeg).hom.hom =
    TypeCat.ofHom (fun n : ℤ ↦ -n) :=
  rfl

example : PointedEndofunctor.Algebra.toUnitEquifier (𝟭 (Type)) (𝟙 (𝟭 (Type))) ⋙
    (PointedEndofunctor.Algebra.unitEquifier (𝟭 (Type)) (𝟙 (𝟭 (Type)))).ι ⋙
      Inserter.proj (𝟭 (Type)) (𝟭 (Type)) =
    PointedEndofunctor.Algebra.forget (𝟭 (Type)) (𝟙 (𝟭 (Type))) :=
  PointedEndofunctor.Algebra.toUnitEquifier_comp_forget _ _

example : Monad.toAlgebraEquifier (Monad.id (Type)) ⋙
    (Monad.algebraEquifier (Monad.id (Type))).ι ⋙
      Inserter.proj (Monad.id (Type) : Type ⥤ Type) (𝟭 (Type)) = (Monad.id (Type)).forget :=
  Monad.toAlgebraEquifier_comp_forget _

end AlgebraEquifiersDownstreamCheck
