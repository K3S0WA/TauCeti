import FinalStrictRecognition

universe s v u w

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.StrictRecognition.Presentation

open CategoryTheory
open CategoryTheory.Monad
open TauCeti StrictDoubleCategory DoubleCategoryStruct

variable {C : Type u} (H : Category.{v} C) (V : Category.{w} C)
  {D : StrictDoubleCategory.{s} C H V}
  (U : StrictDoubleFunctor D (@commutativeSquares C H))

local instance : Category.{max v s} (VerticalArrow D) := verticalArrowCategory (D := D)

variable {F : CArrow H ⥤ VerticalArrow D}
  (P : Presentation (D := D) H V U F)

section HelperInterfaces

example {L R : @MorphismProperty C H.toCategoryStruct}
    {G : @FunctorialFactorizationData C H L R}
    (M : @Prop4.RightMonad C H L R G) {X : C}
    (a : Prop4.VerticalAlgebra M X X) (h : a.hom = Hid H X) :
    a = M.canonicalIdentityVerticalAlgebra X :=
  verticalAlgebra_identity_eq H M a h

example {B : Type u} [Category.{v} B] {T S R : Monad B}
    (e : T ≅ S) (d : S ≅ R) (a : R.Algebra) :
    untransportAlgebra (e.trans d) a = untransportAlgebra e (untransportAlgebra d a) :=
  untransportAlgebra_trans e d a

example {B : Type u} [Category.{v} B] {T : Monad B}
    {a b : T.Algebra} (i : a ≅ b) (hA : a.A = b.A)
    (hi : i.hom.f = eqToHom hA) : a = b :=
  algebra_eq_of_iso_eqToHom i hA hi

example {T : Monad (CArrow H)} {a b : T.Algebra}
    (i : a ≅ b) (hL : a.A.left = b.A.left) (hR : a.A.right = b.A.right)
    (hiL : i.hom.f.left = Hcast H hL) (hiR : i.hom.f.right = Hcast H hR) : a = b :=
  algebra_eq_of_arrow_iso_boundary_casts H i hL hR hiL hiR

example {B : Type u} [Category.{v} B] {T S : Monad B}
    (e : T ≅ S) (b : S.Algebra) :
    transportAlgebra e.symm b = untransportAlgebra e b :=
  transportAlgebra_symm e b

example {B : Type u} [Category.{v} B] {T S R : Monad B}
    (e : T ≅ S) (d : S ≅ R) (a : T.Algebra) :
    transportAlgebra (e.trans d) a = transportAlgebra d (transportAlgebra e a) :=
  transportAlgebra_trans e d a

example {x y x' y' : VerticalArrow D}
    (hx : x = x') (hy : y = y') (h : x.tgt = y.src) (h' : x'.tgt = y'.src) :
    verticalPaste H V x y h = verticalPaste H V x' y' h' :=
  verticalPaste_congr H V hx hy h h'

example {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z) (h : Y = Y) :
    verticalPaste (D := D) H V (edgeArrow (D := D) H V f)
      (edgeArrow (D := D) H V g) h = edgeArrow (D := D) H V (edgeComp V f g) :=
  verticalPaste_edges H V f g h

example {a a' b b' : P.adj.toMonad.Algebra}
    (ha : a = a') (hb : b = b') (hab : a.A.right = b.A.left)
    (hab' : a'.A.right = b'.A.left) :
    P.precomposite H V U a b hab = P.precomposite H V U a' b' hab' :=
  precomposite_congr H V U P ha hb hab hab'

example (x : VerticalArrow D) :
    P.originalAlgebra H V U P.identityConnectedData.topRightMonad
      (P.originalMonadIsoTopRightMonad H V U)
      (P.comparisonVertical H V U x).algebra = P.comparisonAlgebra H V U x :=
  originalAlgebra_comparisonVertical H V U P x

example {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z) :
    P.precomposite H V U (P.comparisonAlgebra H V U (edgeArrow H V f))
      (P.comparisonAlgebra H V U (edgeArrow H V g)) rfl =
        edgeArrow H V (edgeComp V f g) :=
  precomposite_comparison H V U P f g

end HelperInterfaces

example (X : C) : P.comparisonVertical H V U (VerticalArrow.id X) =
    (P.topComposition H V U).id (U.obj X) :=
  P.comparisonVertical_top_id_raw H V U X

example {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z) :
    P.comparisonVertical H V U (edgeArrow H V (edgeComp V f g)) =
      (P.topComposition H V U).vcomp
        (P.comparisonVertical H V U (edgeArrow H V f))
        (P.comparisonVertical H V U (edgeArrow H V g)) :=
  P.comparisonVertical_top_comp_raw H V U f g

example {X Y Z : C} {f : Edge H X Y} {g : Edge H Y Z}
    (a : @Prop4.AlgebraOn C H (⊤ : @MorphismProperty C H.toCategoryStruct) ⊤
      P.identityConnectedData.topFactorizationData P.identityConnectedData.topRightMonad
      (@Arrow.mk C H _ _ f))
    (b : @Prop4.AlgebraOn C H (⊤ : @MorphismProperty C H.toCategoryStruct) ⊤
      P.identityConnectedData.topFactorizationData P.identityConnectedData.topRightMonad
      (@Arrow.mk C H _ _ g)) :
    P.originalComposite H V U P.identityConnectedData.topRightMonad
      (P.originalMonadIsoTopRightMonad H V U) a b =
        (Monad.comparison P.adj).obj
          (P.precomposite H V U
            (P.originalAlgebra H V U P.identityConnectedData.topRightMonad
              (P.originalMonadIsoTopRightMonad H V U) a)
            (P.originalAlgebra H V U P.identityConnectedData.topRightMonad
              (P.originalMonadIsoTopRightMonad H V U) b) rfl) :=
  originalComposite_eq_comparison_precomposite H V U P a b

example {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z) :
    P.originalComposite H V U P.identityConnectedData.topRightMonad
      (P.originalMonadIsoTopRightMonad H V U)
      (P.comparisonVertical H V U (edgeArrow H V f)).algebra
      (P.comparisonVertical H V U (edgeArrow H V g)).algebra =
        P.comparisonAlgebra H V U (edgeArrow H V (edgeComp V f g)) :=
  originalComposite_comparison H V U P f g

example {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z) :
    (P.normalizedComposite H V U P.identityConnectedData.topRightMonad
      (P.originalMonadIsoTopRightMonad H V U)
      (P.comparisonVertical H V U (edgeArrow H V f)).algebra
      (P.comparisonVertical H V U (edgeArrow H V g)).algebra).toMonadAlgebra =
        (P.comparisonVertical H V U (edgeArrow H V (edgeComp V f g))).algebra.toMonadAlgebra :=
  normalizedComposite_comparison_toMonadAlgebra H V U P f g

example (X : C) :
    P.forwardVertical H V U (P.topComposition H V U) (VerticalArrow.id X) =
      CoalgebraLiftOperation.identityVerticalAlgebra
        (A := (P.topComposition H V U).toAlgebraicWFS) (U.obj X) :=
  P.topForwardVertical_id H V U X

example {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z) :
    P.forwardVertical H V U (P.topComposition H V U)
      (edgeArrow H V (edgeComp V f g)) =
        (P.forwardVertical H V U (P.topComposition H V U) (edgeArrow H V f)).comp
          (P.forwardVertical H V U (P.topComposition H V U) (edgeArrow H V g)) :=
  P.topForwardVertical_comp H V U f g

noncomputable example : StrictDoubleIso D
    (AlgebraicWFS.doubleCategory (P.topComposition H V U).toAlgebraicWFS) :=
  P.topStrictDoubleIso H V U

example : (P.topStrictDoubleIso H V U).hom.comp (P.topStrictDoubleIso H V U).inv =
    StrictDoubleFunctor.id D :=
  (P.topStrictDoubleIso H V U).hom_inv_id

example : (P.topStrictDoubleIso H V U).inv.comp (P.topStrictDoubleIso H V U).hom =
    StrictDoubleFunctor.id
      (AlgebraicWFS.doubleCategory (P.topComposition H V U).toAlgebraicWFS) :=
  (P.topStrictDoubleIso H V U).inv_hom_id

example : (P.topStrictDoubleIso H V U).hom.comp
    (AlgebraicWFS.forgetful (P.topComposition H V U).toAlgebraicWFS) = U :=
  P.topStrictDoubleIso_hom_comp_forgetful H V U

example (a : C) : (P.topStrictDoubleIso H V U).hom.obj a = a :=
  P.topStrictDoubleIso_hom_obj H V U a

example (a : C) : (P.topStrictDoubleIso H V U).inv.obj a = a :=
  P.topStrictDoubleIso_inv_obj H V U a

#print axioms comparisonVertical_top_id_raw
#print axioms comparisonVertical_top_comp_raw
#print axioms topForwardVertical_id
#print axioms topForwardVertical_comp
#print axioms topStrictDoubleIso
#print axioms topStrictDoubleIso_hom_comp_forgetful
#print axioms topStrictDoubleIso_hom_obj
#print axioms topStrictDoubleIso_inv_obj

end CategoryTheory.MorphismProperty.AlgebraicWFS.StrictRecognition.Presentation
