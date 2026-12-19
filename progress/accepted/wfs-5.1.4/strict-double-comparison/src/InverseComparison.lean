/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import ForwardComparison
public import VerticalReindex

/-!
# The inverse concrete algebra comparison

The actual strict inverse recovers structured arrows through full algebra round trips.
-/

@[expose] public section

universe s v u w

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.StrictRecognition

open CategoryTheory
open CategoryTheory.Monad
open TauCeti StrictDoubleCategory DoubleCategoryStruct

variable {C : Type u} (H : Category.{v} C) (V : Category.{w} C)
  {D : StrictDoubleCategory.{s} C H V}
  (U : StrictDoubleFunctor D (@commutativeSquares C H))

local instance : Category.{max v s} (VerticalArrow D) := verticalArrowCategory (D := D)

namespace Presentation

variable {F : CArrow H ⥤ VerticalArrow D}
  (P : Presentation (D := D) H V U F)

/-- Equality of ordinary-arrow objects induces heterogeneous equality of their morphisms. -/
theorem arrow_hom_heq_of_eq {f g : CArrow H} (h : f = g) : f.hom ≍ g.hom := by
  cases h
  rfl

/-- Equality of total vertical arrows induces heterogeneous equality of structured edges. -/
theorem verticalArrow_hom_heq_of_eq {f g : VerticalArrow D} (h : f = g) : f.hom ≍ g.hom := by
  cases h
  rfl

/-- Equality of bundled algebras induces heterogeneous equality of structure squares. -/
theorem monadAlgebra_a_heq_of_eq {T : Monad (CArrow H)} {a b : T.Algebra}
    (h : a = b) : a.a ≍ b.a := by
  cases h
  rfl

/-- Heterogeneous extensionality for indexed Prop4 algebras over equal exact arrows. -/
theorem prop4AlgebraOn_heq {M : Prop4.RightMonad P.identityConnectedData.topFactorizationData}
    {f g : CArrow H} {a : Prop4.AlgebraOn M f} {b : Prop4.AlgebraOn M g}
    (hfg : f = g) (hab : a.str ≍ b.str) : a ≍ b := by
  cases hfg
  apply heq_of_eq
  exact Prop4.AlgebraOn.ext (eq_of_heq hab)

/-- Heterogeneous extensionality for indexed vertical algebras over equal endpoints. -/
theorem prop4VerticalAlgebra_heq
    {M : Prop4.RightMonad P.identityConnectedData.topFactorizationData}
    {X Y X' Y' : C} {f : Prop4.VerticalAlgebra M X Y}
    {g : Prop4.VerticalAlgebra M X' Y'} (hX : X = X') (hY : Y = Y')
    (hhom : f.hom ≍ g.hom) (halg : f.algebra ≍ g.algebra) : f ≍ g := by
  cases hX
  cases hY
  apply heq_of_eq
  exact Prop4.VerticalAlgebra.ext (eq_of_heq hhom) halg

/-- Heterogeneous extensionality for exact-arrow algebras of the reconstructed AWFS. -/
theorem awfsAlgebraOn_heq {Q : Prop4.Composition P.identityConnectedData.topRightMonad}
    {f g : CArrow H} {a : AlgebraicWFS.AlgebraOn Q.toAlgebraicWFS f}
    {b : AlgebraicWFS.AlgebraOn Q.toAlgebraicWFS g}
    (hfg : f = g) (hab : a.str ≍ b.str) : a ≍ b := by
  cases hfg
  apply heq_of_eq
  exact AlgebraicWFS.AlgebraOn.ext (eq_of_heq hab)

/-- Heterogeneous extensionality for reconstructed indexed vertical algebras. -/
theorem awfsVerticalAlgebra_heq {Q : Prop4.Composition P.identityConnectedData.topRightMonad}
    {X Y X' Y' : C} {f : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS X Y}
    {g : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS X' Y'}
    (hX : X = X') (hY : Y = Y') (hhom : f.hom ≍ g.hom)
    (halg : f.algebra ≍ g.algebra) : f ≍ g := by
  cases hX
  cases hY
  cases f with | mk fh fa =>
    cases g with | mk gh ga =>
      apply heq_of_eq
      let hh : fh = gh := eq_of_heq hhom
      cases hh
      cases eq_of_heq halg
      rfl

/-- The complete raw-monad algebra underlying a reconstructed vertical algebra. -/
noncomputable def reconstructedMonadAlgebra
    {Q : Prop4.Composition P.identityConnectedData.topRightMonad} {X Y : C}
    (f : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS X Y) :
    P.identityConnectedData.topRightMonad.toMonad.Algebra :=
  (Prop4.RoundTrip.ofReconstructedVertical Q f).algebra.toMonadAlgebra

/-- Return a reconstructed algebra to the original monad, retaining its full structure. -/
noncomputable def originalMonadAlgebra
    {Q : Prop4.Composition P.identityConnectedData.topRightMonad} {X Y : C}
    (f : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS X Y) : P.adj.toMonad.Algebra :=
  untransportAlgebra P.identityConnectedData.isoNormalizedMonad
    (transportAlgebra P.identityConnectedData.topRightMonadIsoNormalizedMonad
      (reconstructedMonadAlgebra H V U P f))

@[simp] lemma originalMonadAlgebra_A
    {Q : Prop4.Composition P.identityConnectedData.topRightMonad} {X Y : C}
    (f : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS X Y) :
    (P.originalMonadAlgebra H V U f).A = Arrow.mk f.hom := rfl

/-- The strict-inverse vertical arrow before transporting its endpoints. -/
noncomputable def inverseRaw
    {Q : Prop4.Composition P.identityConnectedData.topRightMonad} {X Y : C}
    (f : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS X Y) : VerticalArrow D :=
  P.inverse.inverse.obj (P.originalMonadAlgebra H V U f)

/-- The raw strict inverse has precisely the input concrete carrier. -/
lemma inverseRaw_carrier {Q : Prop4.Composition P.identityConnectedData.topRightMonad}
    {X Y : C} (f : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS X Y) :
    (totalArrowFunctor (D := D) H V U).obj (P.inverseRaw H V U f) = Arrow.mk f.hom := by
  exact congrArg (fun a : P.adj.toMonad.Algebra => a.A)
    (P.inverse.comparison_inverse_obj P.adj (P.originalMonadAlgebra H V U f))

/-- Source endpoint equality for the raw strict inverse. -/
theorem inverseRaw_src {Q : Prop4.Composition P.identityConnectedData.topRightMonad}
    {X Y : C} (f : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS X Y) :
    (P.inverseRaw H V U f).src = X :=
  (P.obj_eq (P.inverseRaw H V U f).src).symm.trans
    (congrArg Arrow.left (P.inverseRaw_carrier H V U f))

/-- Target endpoint equality for the raw strict inverse. -/
theorem inverseRaw_tgt {Q : Prop4.Composition P.identityConnectedData.topRightMonad}
    {X Y : C} (f : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS X Y) :
    (P.inverseRaw H V U f).tgt = Y :=
  (P.obj_eq (P.inverseRaw H V U f).tgt).symm.trans
    (congrArg Arrow.right (P.inverseRaw_carrier H V U f))

/-- The inverse vertical edge, with the exact endpoints of the reconstructed algebra. -/
noncomputable def inverseVertical
    {Q : Prop4.Composition P.identityConnectedData.topRightMonad} {X Y : C}
    (f : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS X Y) : Edge V X Y :=
  (VerticalArrow.reendpoint H V (P.inverseRaw H V U f)
    (P.inverseRaw_src H V U f) (P.inverseRaw_tgt H V U f)).hom

/-- The total-arrow form of the inverse, before projecting its underlying edge. -/
noncomputable abbrev inverseVerticalArrow
    {Q : Prop4.Composition P.identityConnectedData.topRightMonad} {X Y : C}
    (f : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS X Y) : VerticalArrow D :=
  VerticalArrow.reendpoint H V (P.inverseRaw H V U f)
    (P.inverseRaw_src H V U f) (P.inverseRaw_tgt H V U f)

/-- The strict forward/backward monad transports recover the original comparison algebra. -/
theorem originalMonadAlgebra_forward
    (Q : Prop4.Composition P.identityConnectedData.topRightMonad) (f : VerticalArrow D) :
    P.originalMonadAlgebra H V U (P.forwardVertical H V U Q f) =
      P.comparisonAlgebra H V U f := by
  have hf : Prop4.RoundTrip.ofReconstructedVertical Q (P.forwardVertical H V U Q f) =
      P.comparisonVertical H V U f :=
    Prop4.RoundTrip.ofReconstructedVertical_to Q (P.comparisonVertical H V U f)
  -- Expand only the original-monad transport, retaining the packaged comparison.
  change untransportAlgebra P.identityConnectedData.isoNormalizedMonad
    (transportAlgebra P.identityConnectedData.topRightMonadIsoNormalizedMonad
      (Prop4.RoundTrip.ofReconstructedVertical Q
        (P.forwardVertical H V U Q f)).algebra.toMonadAlgebra) = _
  rw [hf]
  -- Expand the two monad transports to apply their inverse laws.
  change untransportAlgebra P.identityConnectedData.isoNormalizedMonad
    (transportAlgebra P.identityConnectedData.topRightMonadIsoNormalizedMonad
      (untransportAlgebra P.identityConnectedData.topRightMonadIsoNormalizedMonad
        (transportAlgebra P.identityConnectedData.isoNormalizedMonad
          (P.comparisonAlgebra H V U f)))) = _
  rw [transport_untransport, untransport_transport]

/-- The original comparison of the inverse vertical arrow is the reconstructed input algebra. -/
theorem comparisonAlgebra_inverseVertical
    {Q : Prop4.Composition P.identityConnectedData.topRightMonad} {X Y : C}
    (f : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS X Y) :
    P.comparisonAlgebra H V U (P.inverseVerticalArrow H V U f) =
      P.originalMonadAlgebra H V U f := by
  -- Reduce vertical comparison to the comparison functor on objects.
  change (Monad.comparison P.adj).obj (P.inverseVerticalArrow H V U f) = _
  dsimp only [inverseVerticalArrow]
  rw [VerticalArrow.reendpoint_eq]
  exact P.inverse.comparison_inverse_obj P.adj (P.originalMonadAlgebra H V U f)

/-- The concrete carrier of the reindexed inverse is exactly the input arrow. -/
lemma inverseVerticalArrow_carrier
    {Q : Prop4.Composition P.identityConnectedData.topRightMonad} {X Y : C}
    (f : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS X Y) :
    (totalArrowFunctor (D := D) H V U).obj (P.inverseVerticalArrow H V U f) =
      Arrow.mk f.hom := by
  dsimp only [inverseVerticalArrow]
  rw [VerticalArrow.reendpoint_eq]
  exact P.inverseRaw_carrier H V U f

/-- The concrete morphism of the inverse vertical edge is the input morphism. -/
lemma inverseVertical_hom
    {Q : Prop4.Composition P.identityConnectedData.topRightMonad} {X Y : C}
    (f : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS X Y) :
    U.vMap (P.inverseVertical H V U f) ≍ f.hom := by
  exact arrow_hom_heq_of_eq H (P.inverseVerticalArrow_carrier H V U f)

/-- The raw-monad comparison of the inverse recovers the complete input algebra. -/
theorem rightMonadComparisonAlgebra_inverseVertical
    {Q : Prop4.Composition P.identityConnectedData.topRightMonad} {X Y : C}
    (f : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS X Y) :
    P.rightMonadComparisonAlgebra H V U (P.inverseVerticalArrow H V U f) =
      reconstructedMonadAlgebra H V U P f := by
  -- Expand the raw-monad transport before using the original comparison.
  change untransportAlgebra P.identityConnectedData.topRightMonadIsoNormalizedMonad
    (transportAlgebra P.identityConnectedData.isoNormalizedMonad
      (P.comparisonAlgebra H V U (P.inverseVerticalArrow H V U f))) = _
  rw [comparisonAlgebra_inverseVertical]
  -- Expose both inverse monad-transport pairs.
  change untransportAlgebra P.identityConnectedData.topRightMonadIsoNormalizedMonad
    (transportAlgebra P.identityConnectedData.isoNormalizedMonad
      (untransportAlgebra P.identityConnectedData.isoNormalizedMonad
        (transportAlgebra P.identityConnectedData.topRightMonadIsoNormalizedMonad
          (reconstructedMonadAlgebra H V U P f)))) = _
  rw [transport_untransport, untransport_transport]

/-- The raw-Prop4 comparison recovers the exact indexed input vertical algebra. -/
theorem comparisonVertical_inverseVertical
    {Q : Prop4.Composition P.identityConnectedData.topRightMonad} {X Y : C}
    (f : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS X Y) :
    P.comparisonVertical H V U (P.inverseVerticalArrow H V U f) ≍
      Prop4.RoundTrip.ofReconstructedVertical Q f := by
  let h := P.rightMonadComparisonAlgebra_inverseVertical H V U f
  let hA := congrArg (fun a : P.identityConnectedData.topRightMonad.toMonad.Algebra => a.A) h
  let hX := congrArg (fun a : P.identityConnectedData.topRightMonad.toMonad.Algebra =>
    a.A.left) h
  let hY := congrArg (fun a : P.identityConnectedData.topRightMonad.toMonad.Algebra =>
    a.A.right) h
  apply prop4VerticalAlgebra_heq H V U P hX hY (arrow_hom_heq_of_eq H hA)
  exact prop4AlgebraOn_heq H V U P hA (monadAlgebra_a_heq_of_eq H h)

/-- The reconstructed forward comparison is strictly inverse on vertical objects. -/
theorem forwardVertical_inverseVertical
    {Q : Prop4.Composition P.identityConnectedData.topRightMonad} {X Y : C}
    (f : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS X Y) :
    P.forwardVertical H V U Q (P.inverseVerticalArrow H V U f) ≍ f := by
  let h := P.rightMonadComparisonAlgebra_inverseVertical H V U f
  let hA := congrArg (fun a : P.identityConnectedData.topRightMonad.toMonad.Algebra => a.A) h
  let hX := congrArg (fun a : P.identityConnectedData.topRightMonad.toMonad.Algebra =>
    a.A.left) h
  let hY := congrArg (fun a : P.identityConnectedData.topRightMonad.toMonad.Algebra =>
    a.A.right) h
  have ht : P.forwardVertical H V U Q (P.inverseVerticalArrow H V U f) ≍
      Prop4.RoundTrip.toReconstructedVertical Q
        (Prop4.RoundTrip.ofReconstructedVertical Q f) := by
    apply awfsVerticalAlgebra_heq H V U P hX hY (arrow_hom_heq_of_eq H hA)
    exact awfsAlgebraOn_heq H V U P hA (monadAlgebra_a_heq_of_eq H h)
  exact ht.trans (heq_of_eq (Prop4.RoundTrip.toReconstructedVertical_of Q f))

/-- The original strict-inverse comparison is strictly inverse on total vertical arrows. -/
@[simp] theorem inverseVerticalArrow_forward
    (Q : Prop4.Composition P.identityConnectedData.topRightMonad)
    {X Y : C} (f : Edge V X Y) :
    P.inverseVerticalArrow H V U (P.forwardVertical H V U Q (edgeArrow H V f)) =
      edgeArrow H V f := by
  -- Expose endpoint reindexing before using its total-arrow equality.
  change VerticalArrow.reendpoint H V _ _ _ = _
  rw [VerticalArrow.reendpoint_eq]
  -- Reduce the raw arrow to the strict inverse of the original algebra.
  change P.inverse.inverse.obj (P.originalMonadAlgebra H V U
    (P.forwardVertical H V U Q (edgeArrow H V f))) = _
  rw [originalMonadAlgebra_forward]
  exact congrArg (fun K : VerticalArrow D ⥤ VerticalArrow D => K.obj (edgeArrow H V f))
    P.comparison_inverse

/-- The strict-inverse comparison recovers any total vertical arrow. -/
@[simp] theorem inverseVerticalArrow_forward_total
    (Q : Prop4.Composition P.identityConnectedData.topRightMonad) (x : VerticalArrow D) :
    P.inverseVerticalArrow H V U (P.forwardVertical H V U Q x) = x := by
  rcases x with ⟨X, Y, f⟩
  exact P.inverseVerticalArrow_forward H V U Q f

/-- The forward vertical comparison is injective on structured edges with fixed endpoints. -/
theorem forwardVertical_injective
    (Q : Prop4.Composition P.identityConnectedData.topRightMonad) {X Y : C}
    {f g : Edge V X Y}
    (h : P.forwardVertical H V U Q (edgeArrow H V f) =
      P.forwardVertical H V U Q (edgeArrow H V g)) : f = g := by
  let inv := fun z : AlgebraicWFS.VerticalAlgebra Q.toAlgebraicWFS
      (U.obj X) (U.obj Y) => P.inverseVerticalArrow H V U z
  have hi := congrArg inv h
  dsimp only [inv] at hi
  rw [inverseVerticalArrow_forward, inverseVerticalArrow_forward] at hi
  exact eq_of_heq (verticalArrow_hom_heq_of_eq H V hi)

/-- The projected inverse vertical edge recovers the original structured edge. -/
theorem inverseVertical_forward
    (Q : Prop4.Composition P.identityConnectedData.topRightMonad)
    {X Y : C} (f : Edge V X Y) :
    P.inverseVertical H V U (P.forwardVertical H V U Q (edgeArrow H V f)) ≍ f := by
  exact verticalArrow_hom_heq_of_eq H V (P.inverseVerticalArrow_forward H V U Q f)

end Presentation
end CategoryTheory.MorphismProperty.AlgebraicWFS.StrictRecognition
