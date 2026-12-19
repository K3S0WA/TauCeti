/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import CoalgebraForwardComparison
public import CoalgebraVerticalReindex

/-!
# The inverse concrete coalgebra comparison

The actual strict co-EM inverse recovers original structured arrows through complete coalgebra
round trips. All statements retain full counit and coassociativity structures and exact carriers.
-/

@[expose] public section

universe s v u w

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition

open CategoryTheory
open CategoryTheory.Comonad
open CategoryTheory.MorphismProperty.FunctorialFactorizationData
open TauCeti StrictDoubleCategory DoubleCategoryStruct

variable {C : Type u} (H : Category.{v} C) (V : Category.{w} C)
  {D : StrictDoubleCategory.{s} C H V}
  (U : StrictDoubleFunctor D (@commutativeSquares C H))

local instance coalgebraInverseVerticalArrowCategory :
    Category.{max v s} (VerticalArrow D) := verticalArrowCategory (D := D)

namespace ComonadicPresentation

variable {F : CArrow H ⥤ VerticalArrow D}
  (P : ComonadicPresentation (D := D) H V U F)

/-- Equality of ordinary-arrow objects induces heterogeneous equality of their morphisms. -/
theorem arrow_hom_heq_of_eq {f g : CArrow H} (h : f = g) : f.hom ≍ g.hom := by
  cases h
  rfl

/-- Equality of total vertical arrows induces heterogeneous equality of structured edges. -/
theorem verticalArrow_hom_heq_of_eq {f g : VerticalArrow D} (h : f = g) : f.hom ≍ g.hom := by
  cases h
  rfl

/-- Equality of bundled coalgebras induces heterogeneous equality of structure squares. -/
theorem comonadCoalgebra_a_heq_of_eq {G : Comonad (CArrow H)} {a b : G.Coalgebra}
    (h : a = b) : a.a ≍ b.a := by
  cases h
  rfl

/-- Heterogeneous extensionality for exact-arrow coalgebras over equal exact arrows. -/
theorem coalgebraOn_heq {X Y X' Y' : C} {f : Edge H X Y} {g : Edge H X' Y'}
    {a : FactorizationComonad.CoalgebraOn (P.topSourceComonad H V U) f}
    {b : FactorizationComonad.CoalgebraOn (P.topSourceComonad H V U) g}
    (hfg : @Arrow.mk C H X Y f = @Arrow.mk C H X' Y' g)
    (hab : a.str ≍ b.str) : a ≍ b := by
  cases hfg
  apply heq_of_eq
  exact FactorizationComonad.VerticalComposition.RoundTrip.coalgebraOn_ext_str
    (eq_of_heq hab)

/-- Heterogeneous extensionality for bundled exact-arrow coalgebras over equal endpoints. -/
theorem factorizationVerticalArrow_heq
    {X Y X' Y' : C}
    {f : FactorizationComonad.VerticalArrow (P.topSourceComonad H V U) X Y}
    {g : FactorizationComonad.VerticalArrow (P.topSourceComonad H V U) X' Y'}
    (hX : X = X') (hY : Y = Y') (hhom : f.hom ≍ g.hom)
    (halg : f.coalgebra ≍ g.coalgebra) : f ≍ g := by
  cases hX
  cases hY
  cases f with | mk fh fa =>
    cases g with | mk gh ga =>
      apply heq_of_eq
      let hh : fh = gh := eq_of_heq hhom
      cases hh
      cases eq_of_heq halg
      rfl

/-- Heterogeneous extensionality for reconstructed indexed coalgebra arrows. -/
theorem coalgebraArrow_heq
    {Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U)}
    {X Y X' Y' : C} {f : CoalgebraArrow Q.toAlgebraicWFS X Y}
    {g : CoalgebraArrow Q.toAlgebraicWFS X' Y'} (hX : X = X') (hY : Y = Y')
    (hhom : f.hom ≍ g.hom) (hstr : f.str ≍ g.str) : f ≍ g := by
  cases hX
  cases hY
  cases f with | mk fh fs _ _ =>
    cases g with | mk gh gs _ _ =>
      apply heq_of_eq
      let hh : fh = gh := eq_of_heq hhom
      cases hh
      cases eq_of_heq hstr
      rfl

/-- The complete raw-comonad coalgebra underlying a reconstructed indexed coalgebra. -/
noncomputable def reconstructedCoalgebra
    {Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U)}
    {X Y : C} (f : CoalgebraArrow Q.toAlgebraicWFS X Y) :
    (P.topSourceComonad H V U).toComonad.Coalgebra :=
  (FactorizationComonad.VerticalComposition.RoundTrip.ofReconstructedVertical Q f).toCoalgebra

/-- Return a reconstructed coalgebra to the original comonad, retaining its full structure. -/
noncomputable def originalReconstructedCoalgebra
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    {Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U)}
    {X Y : C} (f : CoalgebraArrow Q.toAlgebraicWFS X Y) : P.adj.toComonad.Coalgebra :=
  untransportCoalgebra e (reconstructedCoalgebra H V U P f)

@[simp] lemma originalReconstructedCoalgebra_A
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    {Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U)}
    {X Y : C} (f : CoalgebraArrow Q.toAlgebraicWFS X Y) :
    (P.originalReconstructedCoalgebra H V U e f).A = Arrow.mk f.hom := rfl

/-- The strict-inverse vertical arrow before transporting its endpoints. -/
noncomputable def inverseRaw
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    {Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U)}
    {X Y : C} (f : CoalgebraArrow Q.toAlgebraicWFS X Y) : VerticalArrow D :=
  P.inverse.inverse.obj (P.originalReconstructedCoalgebra H V U e f)

/-- The raw strict inverse has precisely the input concrete carrier. -/
lemma inverseRaw_carrier
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    {Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U)}
    {X Y : C} (f : CoalgebraArrow Q.toAlgebraicWFS X Y) :
    (totalArrowFunctor (D := D) H V U).obj (P.inverseRaw H V U e f) = Arrow.mk f.hom := by
  exact congrArg (fun a : P.adj.toComonad.Coalgebra => a.A)
    (P.inverse.comparison_inverse_obj P.adj (P.originalReconstructedCoalgebra H V U e f))

/-- Source endpoint equality for the raw strict inverse. -/
theorem inverseRaw_src
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    {Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U)}
    {X Y : C} (f : CoalgebraArrow Q.toAlgebraicWFS X Y) :
    (P.inverseRaw H V U e f).src = X :=
  (P.obj_eq (P.inverseRaw H V U e f).src).symm.trans
    (congrArg Arrow.left (P.inverseRaw_carrier H V U e f))

/-- Target endpoint equality for the raw strict inverse. -/
theorem inverseRaw_tgt
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    {Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U)}
    {X Y : C} (f : CoalgebraArrow Q.toAlgebraicWFS X Y) :
    (P.inverseRaw H V U e f).tgt = Y :=
  (P.obj_eq (P.inverseRaw H V U e f).tgt).symm.trans
    (congrArg Arrow.right (P.inverseRaw_carrier H V U e f))

/-- The inverse vertical edge, with the exact endpoints of the reconstructed coalgebra. -/
noncomputable def inverseVertical
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    {Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U)}
    {X Y : C} (f : CoalgebraArrow Q.toAlgebraicWFS X Y) : Edge V X Y :=
  (VerticalArrow.reendpoint H V (P.inverseRaw H V U e f)
    (P.inverseRaw_src H V U e f) (P.inverseRaw_tgt H V U e f)).hom

/-- The total-arrow form of the inverse, before projecting its underlying edge. -/
noncomputable abbrev inverseVerticalArrow
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    {Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U)}
    {X Y : C} (f : CoalgebraArrow Q.toAlgebraicWFS X Y) : VerticalArrow D :=
  VerticalArrow.reendpoint H V (P.inverseRaw H V U e f)
    (P.inverseRaw_src H V U e f) (P.inverseRaw_tgt H V U e f)

/-- Forward and backward coalgebra transport recover the original strict comparison. -/
theorem originalReconstructedCoalgebra_forward
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    (Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U))
    (f : VerticalArrow D) :
    P.originalReconstructedCoalgebra H V U e (P.forwardVertical H V U e Q f) =
      P.comparisonCoalgebra H V U f := by
  have hf : FactorizationComonad.VerticalComposition.RoundTrip.ofReconstructedVertical Q
      (P.forwardVertical H V U e Q f) = P.comparisonVertical H V U e f :=
    FactorizationComonad.VerticalComposition.RoundTrip.ofReconstructedVertical_to Q _
  change untransportCoalgebra e
    (FactorizationComonad.VerticalComposition.RoundTrip.ofReconstructedVertical Q
      (P.forwardVertical H V U e Q f)).toCoalgebra = _
  rw [hf]
  exact untransport_transport e (P.comparisonCoalgebra H V U f)

/-- The original comparison of the inverse vertical arrow is the reconstructed input. -/
theorem comparisonCoalgebra_inverseVertical
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    {Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U)}
    {X Y : C} (f : CoalgebraArrow Q.toAlgebraicWFS X Y) :
    P.comparisonCoalgebra H V U (P.inverseVerticalArrow H V U e f) =
      P.originalReconstructedCoalgebra H V U e f := by
  change (Comonad.comparison P.adj).obj (P.inverseVerticalArrow H V U e f) = _
  dsimp only [inverseVerticalArrow]
  rw [VerticalArrow.reendpoint_eq]
  exact P.inverse.comparison_inverse_obj P.adj (P.originalReconstructedCoalgebra H V U e f)

/-- The concrete carrier of the reindexed inverse is exactly the input arrow. -/
lemma inverseVerticalArrow_carrier
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    {Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U)}
    {X Y : C} (f : CoalgebraArrow Q.toAlgebraicWFS X Y) :
    (totalArrowFunctor (D := D) H V U).obj (P.inverseVerticalArrow H V U e f) =
      Arrow.mk f.hom := by
  dsimp only [inverseVerticalArrow]
  rw [VerticalArrow.reendpoint_eq]
  exact P.inverseRaw_carrier H V U e f

/-- The concrete morphism of the inverse vertical edge is the input morphism. -/
lemma inverseVertical_hom
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    {Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U)}
    {X Y : C} (f : CoalgebraArrow Q.toAlgebraicWFS X Y) :
    U.vMap (P.inverseVertical H V U e f) ≍ f.hom := by
  exact arrow_hom_heq_of_eq H (P.inverseVerticalArrow_carrier H V U e f)

/-- The raw top-source comparison of the inverse recovers the complete input coalgebra. -/
theorem topComparisonCoalgebra_inverseVertical
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    {Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U)}
    {X Y : C} (f : CoalgebraArrow Q.toAlgebraicWFS X Y) :
    P.topComparisonCoalgebra H V U e (P.inverseVerticalArrow H V U e f) =
      reconstructedCoalgebra H V U P f := by
  change transportCoalgebra e
    (P.comparisonCoalgebra H V U (P.inverseVerticalArrow H V U e f)) = _
  rw [comparisonCoalgebra_inverseVertical]
  exact transport_untransport e (reconstructedCoalgebra H V U P f)

/-- The raw comparison recovers the exact indexed input vertical coalgebra. -/
theorem comparisonVertical_inverseVertical
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    {Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U)}
    {X Y : C} (f : CoalgebraArrow Q.toAlgebraicWFS X Y) :
    P.comparisonVertical H V U e (P.inverseVerticalArrow H V U e f) ≍
      FactorizationComonad.VerticalComposition.RoundTrip.ofReconstructedVertical Q f := by
  let h := P.topComparisonCoalgebra_inverseVertical H V U e f
  let hA := congrArg
    (fun a : (P.topSourceComonad H V U).toComonad.Coalgebra => a.A) h
  let hX := congrArg
    (fun a : (P.topSourceComonad H V U).toComonad.Coalgebra => a.A.left) h
  let hY := congrArg
    (fun a : (P.topSourceComonad H V U).toComonad.Coalgebra => a.A.right) h
  apply factorizationVerticalArrow_heq H V U P hX hY (arrow_hom_heq_of_eq H hA)
  exact coalgebraOn_heq H V U P hA (comonadCoalgebra_a_heq_of_eq H h)

/-- The reconstructed forward comparison is strictly inverse on vertical objects. -/
theorem forwardVertical_inverseVertical
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    {Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U)}
    {X Y : C} (f : CoalgebraArrow Q.toAlgebraicWFS X Y) :
    P.forwardVertical H V U e Q (P.inverseVerticalArrow H V U e f) ≍ f := by
  let h := P.topComparisonCoalgebra_inverseVertical H V U e f
  let hA := congrArg
    (fun a : (P.topSourceComonad H V U).toComonad.Coalgebra => a.A) h
  let hX := congrArg
    (fun a : (P.topSourceComonad H V U).toComonad.Coalgebra => a.A.left) h
  let hY := congrArg
    (fun a : (P.topSourceComonad H V U).toComonad.Coalgebra => a.A.right) h
  have ht : P.forwardVertical H V U e Q (P.inverseVerticalArrow H V U e f) ≍
      FactorizationComonad.VerticalComposition.RoundTrip.toReconstructedVertical Q
        (FactorizationComonad.VerticalComposition.RoundTrip.ofReconstructedVertical Q f) := by
    apply coalgebraArrow_heq H V U P hX hY (arrow_hom_heq_of_eq H hA)
    exact comonadCoalgebra_a_heq_of_eq H h
  exact ht.trans (heq_of_eq
    (FactorizationComonad.VerticalComposition.RoundTrip.toReconstructedVertical_of Q f))

/-- The original strict-inverse comparison is strictly inverse on total vertical arrows. -/
@[simp] theorem inverseVerticalArrow_forward
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    (Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U))
    {X Y : C} (f : Edge V X Y) :
    P.inverseVerticalArrow H V U e (P.forwardVertical H V U e Q (edgeArrow H V f)) =
      edgeArrow H V f := by
  change VerticalArrow.reendpoint H V _ _ _ = _
  rw [VerticalArrow.reendpoint_eq]
  change P.inverse.inverse.obj (P.originalReconstructedCoalgebra H V U e
    (P.forwardVertical H V U e Q (edgeArrow H V f))) = _
  rw [originalReconstructedCoalgebra_forward]
  exact congrArg (fun K : VerticalArrow D ⥤ VerticalArrow D => K.obj (edgeArrow H V f))
    P.comparison_inverse

/-- The strict-inverse comparison recovers any total vertical arrow. -/
@[simp] theorem inverseVerticalArrow_forward_total
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    (Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U))
    (x : VerticalArrow D) :
    P.inverseVerticalArrow H V U e (P.forwardVertical H V U e Q x) = x := by
  rcases x with ⟨X, Y, f⟩
  exact P.inverseVerticalArrow_forward H V U e Q f

/-- The forward vertical comparison is injective on structured edges with fixed endpoints. -/
theorem forwardVertical_injective
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    (Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U))
    {X Y : C} {f g : Edge V X Y}
    (h : P.forwardVertical H V U e Q (edgeArrow H V f) =
      P.forwardVertical H V U e Q (edgeArrow H V g)) : f = g := by
  let inv := fun z : CoalgebraArrow Q.toAlgebraicWFS (U.obj X) (U.obj Y) =>
    P.inverseVerticalArrow H V U e z
  have hi := congrArg inv h
  dsimp only [inv] at hi
  rw [inverseVerticalArrow_forward, inverseVerticalArrow_forward] at hi
  exact eq_of_heq (verticalArrow_hom_heq_of_eq H V hi)

/-- The projected inverse vertical edge recovers the original structured edge. -/
theorem inverseVertical_forward
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    (Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U))
    {X Y : C} (f : Edge V X Y) :
    P.inverseVertical H V U e (P.forwardVertical H V U e Q (edgeArrow H V f)) ≍ f := by
  exact verticalArrow_hom_heq_of_eq H V (P.inverseVerticalArrow_forward H V U e Q f)

end ComonadicPresentation
end CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition
