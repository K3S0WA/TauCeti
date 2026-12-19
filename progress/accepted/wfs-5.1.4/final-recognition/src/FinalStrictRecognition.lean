/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import
  TauCeti.CategoryTheory.MorphismProperty.AlgebraicStrictRecognitionNormalizedComposition
public import StrictIsoComparisonJoined

/-!
# Final original algebra recognition

The accepted normalized `topComposition` is strictly the composition induced by the original
vertical arrows. Both raw comparison equations are proved without auxiliary identity or
composition premises. The accepted comparison bridge therefore gives an unconditional strict
double isomorphism from the original presentation, over its concrete forgetful functor and with
its recorded identity-on-objects equation.
-/

@[expose] public section

universe s v u w

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.StrictRecognition.Presentation

open CategoryTheory
open CategoryTheory.Monad
open TauCeti StrictDoubleCategory DoubleCategoryStruct

variable {C : Type u} (H : Category.{v} C) (V : Category.{w} C)
  {D : StrictDoubleCategory.{s} C H V}
  (U : StrictDoubleFunctor D (@commutativeSquares C H))

local instance finalVerticalArrowCategory : Category.{max v s} (VerticalArrow D) :=
  verticalArrowCategory (D := D)

variable {F : CArrow H ⥤ VerticalArrow D}
  (P : Presentation (D := D) H V U F)

/-- A full algebra on an identity ordinary arrow is the canonical identity algebra. -/
theorem verticalAlgebra_identity_eq {L R : @MorphismProperty C H.toCategoryStruct}
    {G : @FunctorialFactorizationData C H L R}
    (M : @Prop4.RightMonad C H L R G) {X : C}
    (a : Prop4.VerticalAlgebra M X X) (h : a.hom = Hid H X) :
    a = M.canonicalIdentityVerticalAlgebra X := by
  cases a with
  | mk hom algebra =>
    dsimp at h
    cases h
    cases M.canonicalIdentityAlgebra_unique algebra
    rfl

/-- The concrete normalized identity is the strict comparison of original vertical identity. -/
theorem comparisonVertical_top_id_raw (X : C) :
    P.comparisonVertical H V U (VerticalArrow.id X) =
      (P.topComposition H V U).id (U.obj X) := by
  exact (verticalAlgebra_identity_eq H _ _ (U.vMap_id X)).trans
    (P.identityConnectedData.topRightMonad.composition_identity_eq
      (P.topComposition H V U) (U.obj X)).symm

/-- Untransport along a composite monad iso is the composite of the untransports. -/
theorem untransportAlgebra_trans {B : Type u} [Category.{v} B] {T S R : Monad B}
    (e : T ≅ S) (d : S ≅ R) (a : R.Algebra) :
    untransportAlgebra (e.trans d) a = untransportAlgebra e (untransportAlgebra d a) := by
  refine algebraExt (a := untransportAlgebra (e.trans d) a)
    (b := untransportAlgebra e (untransportAlgebra d a)) rfl ?_
  exact Category.assoc _ _ _

/-- The normalized exact-arrow comparison untransports to the original EM comparison. -/
theorem originalAlgebra_comparisonVertical (x : VerticalArrow D) :
    P.originalAlgebra H V U P.identityConnectedData.topRightMonad
      (P.originalMonadIsoTopRightMonad H V U)
      (P.comparisonVertical H V U x).algebra = P.comparisonAlgebra H V U x := by
  -- Expose the composite monad iso and the two transports in the raw comparison.
  change untransportAlgebra
    (P.identityConnectedData.isoNormalizedMonad.trans
      P.identityConnectedData.topRightMonadIsoNormalizedMonad.symm)
    (untransportAlgebra P.identityConnectedData.topRightMonadIsoNormalizedMonad
      (transportAlgebra P.identityConnectedData.isoNormalizedMonad
        (P.comparisonAlgebra H V U x))) = P.comparisonAlgebra H V U x
  rw [untransportAlgebra_trans]
  -- Rewrite untransport along the symmetric iso as transport, exposing both inverse pairs.
  change untransportAlgebra P.identityConnectedData.isoNormalizedMonad
    (transportAlgebra P.identityConnectedData.topRightMonadIsoNormalizedMonad
      (untransportAlgebra P.identityConnectedData.topRightMonadIsoNormalizedMonad
        (transportAlgebra P.identityConnectedData.isoNormalizedMonad
          (P.comparisonAlgebra H V U x)))) = P.comparisonAlgebra H V U x
  rw [transport_untransport, untransport_transport]

/-- An algebra isomorphism along an equality of carriers forces strict algebra equality. -/
theorem algebra_eq_of_iso_eqToHom {B : Type u} [Category.{v} B] {T : Monad B}
    {a b : T.Algebra} (i : a ≅ b) (hA : a.A = b.A)
    (hi : i.hom.f = eqToHom hA) : a = b := by
  refine algebraExt hA ?_
  cases a
  cases b
  cases hA
  dsimp at hi ⊢
  have h := i.hom.h
  rw [hi, Functor.map_id, Category.id_comp, Category.comp_id] at h
  exact h.symm

/-- An arrow-algebra isomorphism with equality-cast components is strict. -/
theorem algebra_eq_of_arrow_iso_boundary_casts {T : Monad (CArrow H)} {a b : T.Algebra}
    (i : a ≅ b) (hL : a.A.left = b.A.left) (hR : a.A.right = b.A.right)
    (hiL : i.hom.f.left = Hcast H hL) (hiR : i.hom.f.right = Hcast H hR) : a = b := by
  let _ : Category.{v} C := H
  have hA : a.A = b.A := by
    apply Arrow.ext hL hR
    apply (cancel_mono (@eqToHom C H.toCategoryStruct _ _ hR)).1
    have hw := i.hom.f.w
    rw [hiL, hiR] at hw
    simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using hw.symm
  apply algebra_eq_of_iso_eqToHom i hA
  apply Arrow.hom_ext
  · rw [hiL, Arrow.eqToHom_left]
  · rw [hiR, Arrow.eqToHom_right]

/-- Transport along an inverse monad iso is untransport along the original iso. -/
theorem transportAlgebra_symm {B : Type u} [Category.{v} B] {T S : Monad B}
    (e : T ≅ S) (b : S.Algebra) :
    transportAlgebra e.symm b = untransportAlgebra e b := by
  refine algebraExt (a := transportAlgebra e.symm b) (b := untransportAlgebra e b) rfl ?_
  rfl

/-- Transport an algebra along a composite monad iso. -/
theorem transportAlgebra_trans {B : Type u} [Category.{v} B] {T S R : Monad B}
    (e : T ≅ S) (d : S ≅ R) (a : T.Algebra) :
    transportAlgebra (e.trans d) a = transportAlgebra d (transportAlgebra e a) := by
  refine algebraExt (a := transportAlgebra (e.trans d) a)
    (b := transportAlgebra d (transportAlgebra e a)) rfl ?_
  exact Category.assoc _ _ _

/-- Vertical pasting respects equality of both structured-arrow inputs. -/
theorem verticalPaste_congr {x y x' y' : VerticalArrow D}
    (hx : x = x') (hy : y = y') (h : x.tgt = y.src) (h' : x'.tgt = y'.src) :
    verticalPaste H V x y h = verticalPaste H V x' y' h' := by
  cases hx
  cases hy
  rfl

/-- On bundled composable edges, midpoint-transported pasting is ordinary vertical composition. -/
theorem verticalPaste_edges {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z) (h : Y = Y) :
    verticalPaste (D := D) H V (edgeArrow (D := D) H V f)
      (edgeArrow (D := D) H V g) h = edgeArrow (D := D) H V (edgeComp V f g) := by
  have hh : h = rfl := Subsingleton.elim _ _
  cases hh
  simp [verticalPaste, Vcast, edgeComp]

/-- Precomposition respects strict equality of both complete algebra inputs. -/
theorem precomposite_congr {a a' b b' : P.adj.toMonad.Algebra}
    (ha : a = a') (hb : b = b') (hab : a.A.right = b.A.left)
    (hab' : a'.A.right = b'.A.left) :
    P.precomposite H V U a b hab = P.precomposite H V U a' b' hab' := by
  cases ha
  cases hb
  rfl

/-- The precomposite of two original comparison algebras is their actual vertical composite. -/
theorem precomposite_comparison {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z) :
    P.precomposite H V U (P.comparisonAlgebra H V U (edgeArrow H V f))
      (P.comparisonAlgebra H V U (edgeArrow H V g)) rfl =
        edgeArrow H V (edgeComp V f g) := by
  let hmid := P.precompose H V U (P.comparisonAlgebra H V U (edgeArrow H V f))
    (P.comparisonAlgebra H V U (edgeArrow H V g)) rfl
  exact (precomposite_eq_verticalPaste H V U P
    (P.comparisonAlgebra H V U (edgeArrow H V f))
    (P.comparisonAlgebra H V U (edgeArrow H V g)) rfl).trans
    ((verticalPaste_congr H V
      (P.comparison_inverse_obj H V U (edgeArrow H V f))
      (P.comparison_inverse_obj H V U (edgeArrow H V g)) hmid rfl).trans
        (verticalPaste_edges H V f g rfl))

/-- The exact-carrier original composite is strictly the comparison of its original precomposite. -/
theorem originalComposite_eq_comparison_precomposite {X Y Z : C}
    {f : Edge H X Y} {g : Edge H Y Z}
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
              (P.originalMonadIsoTopRightMonad H V U) b) rfl) := by
  let hL := congrArg Arrow.left (P.inverseCarrier H V U
    (P.originalAlgebra H V U P.identityConnectedData.topRightMonad
      (P.originalMonadIsoTopRightMonad H V U) a))
  let hR := congrArg Arrow.right (P.inverseCarrier H V U
    (P.originalAlgebra H V U P.identityConnectedData.topRightMonad
      (P.originalMonadIsoTopRightMonad H V U) b))
  exact (algebra_eq_of_arrow_iso_boundary_casts H
    (P.originalCompositeIso H V U P.identityConnectedData.topRightMonad
      (P.originalMonadIsoTopRightMonad H V U) a b) hL hR
    (P.originalCompositeIso_hom_left H V U P.identityConnectedData.topRightMonad
      (P.originalMonadIsoTopRightMonad H V U) a b)
    (P.originalCompositeIso_hom_right H V U P.identityConnectedData.topRightMonad
      (P.originalMonadIsoTopRightMonad H V U) a b)).symm

/-- The chosen original composite of two original comparison algebras is the comparison of their
actual vertical composite. -/
theorem originalComposite_comparison {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z) :
    P.originalComposite H V U P.identityConnectedData.topRightMonad
      (P.originalMonadIsoTopRightMonad H V U)
      (P.comparisonVertical H V U (edgeArrow H V f)).algebra
      (P.comparisonVertical H V U (edgeArrow H V g)).algebra =
        P.comparisonAlgebra H V U (edgeArrow H V (edgeComp V f g)) := by
  have hpre := (precomposite_congr H V U P
    (originalAlgebra_comparisonVertical H V U P (edgeArrow H V f))
    (originalAlgebra_comparisonVertical H V U P (edgeArrow H V g)) rfl rfl).trans
      (precomposite_comparison H V U P f g)
  exact (originalComposite_eq_comparison_precomposite H V U P
    (P.comparisonVertical H V U (edgeArrow H V f)).algebra
    (P.comparisonVertical H V U (edgeArrow H V g)).algebra).trans
      (congrArg (fun x : VerticalArrow D => (Monad.comparison P.adj).obj x) hpre)

/-- The normalized composite on original comparison inputs is the raw comparison algebra, with
its exact ordinary-composite carrier retained in the complete monad algebra. -/
theorem normalizedComposite_comparison_toMonadAlgebra {X Y Z : C} (f : Edge V X Y)
    (g : Edge V Y Z) :
    (P.normalizedComposite H V U P.identityConnectedData.topRightMonad
      (P.originalMonadIsoTopRightMonad H V U)
      (P.comparisonVertical H V U (edgeArrow H V f)).algebra
      (P.comparisonVertical H V U (edgeArrow H V g)).algebra).toMonadAlgebra =
        (P.comparisonVertical H V U (edgeArrow H V (edgeComp V f g))).algebra.toMonadAlgebra := by
  -- Expose only the exact-arrow adapter and the raw comparison transports.
  change transportAlgebra (P.originalMonadIsoTopRightMonad H V U)
    (P.originalComposite H V U P.identityConnectedData.topRightMonad
      (P.originalMonadIsoTopRightMonad H V U)
      (P.comparisonVertical H V U (edgeArrow H V f)).algebra
      (P.comparisonVertical H V U (edgeArrow H V g)).algebra) =
    untransportAlgebra P.identityConnectedData.topRightMonadIsoNormalizedMonad
      (transportAlgebra P.identityConnectedData.isoNormalizedMonad
        (P.comparisonAlgebra H V U (edgeArrow H V (edgeComp V f g))))
  rw [originalComposite_comparison]
  -- Expand the original-to-top monad iso before distributing transport over it.
  change transportAlgebra
    (P.identityConnectedData.isoNormalizedMonad.trans
      P.identityConnectedData.topRightMonadIsoNormalizedMonad.symm)
      (P.comparisonAlgebra H V U (edgeArrow H V (edgeComp V f g))) = _
  rw [transportAlgebra_trans]
  exact transportAlgebra_symm _ _

/-- The concrete normalized composition is strictly compatible with original vertical
composition. -/
theorem comparisonVertical_top_comp_raw {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z) :
    P.comparisonVertical H V U (edgeArrow H V (edgeComp V f g)) =
      (P.topComposition H V U).vcomp
        (P.comparisonVertical H V U (edgeArrow H V f))
        (P.comparisonVertical H V U (edgeArrow H V g)) := by
  have hnorm := normalizedComposite_comparison_toMonadAlgebra H V U P f g
  have hAlg : (P.comparisonVertical H V U
      (edgeArrow H V (edgeComp V f g))).algebra.toMonadAlgebra =
        ((P.topComposition H V U).vcomp
          (P.comparisonVertical H V U (edgeArrow H V f))
          (P.comparisonVertical H V U (edgeArrow H V g))).algebra.toMonadAlgebra := by
    -- Expose the operation field of `topComposition`, retaining its complete monad algebra.
    change (P.comparisonVertical H V U
      (edgeArrow H V (edgeComp V f g))).algebra.toMonadAlgebra =
        (P.normalizedComposite H V U P.identityConnectedData.topRightMonad
          (P.originalMonadIsoTopRightMonad H V U)
          (P.comparisonVertical H V U (edgeArrow H V f)).algebra
          (P.comparisonVertical H V U (edgeArrow H V g)).algebra).toMonadAlgebra
    exact hnorm.symm
  let hA := congrArg (fun a : P.identityConnectedData.topRightMonad.toMonad.Algebra => a.A) hAlg
  apply Prop4.VerticalAlgebra.ext (U.vMap_comp f g)
  exact prop4AlgebraOn_heq H V U P hA (monadAlgebra_a_heq_of_eq H hAlg)

/-- The raw identity comparison upgraded to the reconstructed AWFS identity. -/
theorem topForwardVertical_id (X : C) :
    P.forwardVertical H V U (P.topComposition H V U) (VerticalArrow.id X) =
      CoalgebraLiftOperation.identityVerticalAlgebra
        (A := (P.topComposition H V U).toAlgebraicWFS) (U.obj X) :=
  P.forwardVertical_id_of_comparison H V U (P.topComposition H V U) X
    (P.comparisonVertical_top_id_raw H V U X)

/-- The raw binary comparison upgraded to reconstructed AWFS vertical composition. -/
theorem topForwardVertical_comp {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z) :
    P.forwardVertical H V U (P.topComposition H V U)
      (edgeArrow H V (edgeComp V f g)) =
        (P.forwardVertical H V U (P.topComposition H V U) (edgeArrow H V f)).comp
          (P.forwardVertical H V U (P.topComposition H V U) (edgeArrow H V g)) :=
  P.forwardVertical_comp_of_comparison H V U (P.topComposition H V U) f g
    (P.comparisonVertical_top_comp_raw H V U f g)

/-- Unconditional strict-double recognition for the original strict-monadic presentation. -/
noncomputable def topStrictDoubleIso :
    StrictDoubleIso D (AlgebraicWFS.doubleCategory (P.topComposition H V U).toAlgebraicWFS) :=
  P.strictDoubleIsoOfVerticalLaws H V U (P.topComposition H V U)
    (P.topForwardVertical_id H V U) (fun f g => P.topForwardVertical_comp H V U f g)

/-- The recognized comparison lies over the original concrete commutative-square functor. -/
theorem topStrictDoubleIso_hom_comp_forgetful :
    (P.topStrictDoubleIso H V U).hom.comp
      (AlgebraicWFS.forgetful (P.topComposition H V U).toAlgebraicWFS) = U :=
  P.strictDoubleIsoOfVerticalLaws_hom_comp_forgetful H V U (P.topComposition H V U)
    (P.topForwardVertical_id H V U) (fun f g => P.topForwardVertical_comp H V U f g)

/-- The recognized comparison is identity on objects up to the presentation's recorded equality. -/
theorem topStrictDoubleIso_hom_obj (a : C) : (P.topStrictDoubleIso H V U).hom.obj a = a :=
  P.strictDoubleIsoOfVerticalLaws_hom_obj H V U (P.topComposition H V U)
    (P.topForwardVertical_id H V U) (fun f g => P.topForwardVertical_comp H V U f g) a

/-- The recognized inverse is definitionally the identity on objects. -/
theorem topStrictDoubleIso_inv_obj (a : C) : (P.topStrictDoubleIso H V U).inv.obj a = a := rfl

end CategoryTheory.MorphismProperty.AlgebraicWFS.StrictRecognition.Presentation
