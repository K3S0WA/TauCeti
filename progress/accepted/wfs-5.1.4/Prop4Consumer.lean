import TauCeti.CategoryTheory.MorphismProperty.AlgebraicProp4Nonvacuity

open CategoryTheory CategoryTheory.MorphismProperty
open CategoryTheory.MorphismProperty.FunctorialFactorizationData

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.Prop4

universe v u
variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  {F : FunctorialFactorizationData L R} {M : RightMonad F} (D : Composition M)

/-- Ordinary downstream use of the named reconstruction and its second-factor projection. -/
noncomputable example : AlgebraicWFS L R := D.toAlgebraicWFS

example : D.toAlgebraicWFS.toMonad = M.toMonad := D.toAlgebraicWFS_toMonad
example : D.toAlgebraicWFS.fact = F := D.toAlgebraicWFS_fact
example : D.toAlgebraicWFS.δ = D.comultiplication := D.toAlgebraicWFS_δ
example : D.toAlgebraicWFS.Δ = D.distributivity := D.toAlgebraicWFS_Δ

example (f : Arrow C) : (D.comultiplicationComponent f).left = 𝟙 f.left :=
  D.comultiplicationComponent_left f
example (f : Arrow C) :
    (D.comultiplicationComponent f).right = (D.freeToComposite f).f.left :=
  D.comultiplicationComponent_right f

example (f : Arrow C) : D.comultiplication.app f ≫ F.copoint.app (F.lFun.obj f) = 𝟙 _ :=
  D.left_counit f
example (f : Arrow C) : D.comultiplication.app f ≫ F.lFun.map (F.copoint.app f) = 𝟙 _ :=
  D.right_counit f
example (f : Arrow C) :
    D.comultiplication.app f ≫ F.lFun.map (D.comultiplication.app f) =
      D.comultiplication.app f ≫ D.comultiplication.app (F.lFun.obj f) :=
  D.coassoc f

example (f : Arrow C) :
    F.lFun.map (M.μ.app f) ≫ D.distributivity.app f =
      D.distributivity.app (F.rFun.obj f) ≫ F.rFun.map (D.distributivity.app f) ≫
        M.μ.app (F.lFun.obj f) :=
  D.Δ_μ f
example (f : Arrow C) :
    D.distributivity.app f ≫ F.rFun.map (D.comultiplication.app f) =
      D.comultiplication.app (F.rFun.obj f) ≫ F.lFun.map (D.distributivity.app f) ≫
        D.distributivity.app (F.lFun.obj f) :=
  D.Δ_δ f

/-- Public constructors/elimination for the exact algebra, indexed algebra and cell interfaces. -/
example {f : Arrow C} (a : AlgebraOn M f) : a.toMonadAlgebra.A = f := rfl
example {f : Arrow C} (a : AlgebraOn M f) :
    a.toClovR.obj = f := rfl
example {X Y : C} (f : VerticalAlgebra M X Y) : f.toArrow.hom = f.hom := rfl
example {X Y : C} (f : VerticalAlgebra M X Y) :
    (M.targetCell f).square.right = 𝟙 Y := rfl
example (X : C) : D.id X = M.canonicalIdentityVerticalAlgebra X :=
  M.composition_identity_eq D X
example {f g : Arrow C} (a : AlgebraOn M g) (s : f ⟶ g) :
    F.point.app f ≫ (AlgebraOn.freeHom a s).f = s :=
  AlgebraOn.point_comp_freeHom a s
example {X Y Z : C} (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    (D.vcomp f g).hom = f.hom ≫ g.hom := rfl

namespace Nonvacuity

/-- The concrete input constructs an AWFS from raw factorization/monad/composition data only. -/
noncomputable example : AlgebraicWFS (isomorphisms C) ⊤ := reconstructed

example (f : Arrow C) (a : AlgebraOn (rightMonad (C := C)) f) : a.str = 𝟙 f := str_eq_id a
example {X Y : C} (f : VerticalAlgebra (rightMonad (C := C)) X Y) :
    CompositionOps.vcomp ops (CompositionOps.id ops X) f = f :=
  CompositionOps.id_comp f
example {X Y : C} (p : X ⟶ Y) :
    (identityCell p).square.left = p := rfl

end Nonvacuity

#print axioms CategoryTheory.MorphismProperty.AlgebraicWFS.Prop4.Composition.toAlgebraicWFS
#print axioms CategoryTheory.MorphismProperty.AlgebraicWFS.Prop4.Nonvacuity.composition
#print axioms CategoryTheory.MorphismProperty.AlgebraicWFS.Prop4.Nonvacuity.reconstructed

end CategoryTheory.MorphismProperty.AlgebraicWFS.Prop4
