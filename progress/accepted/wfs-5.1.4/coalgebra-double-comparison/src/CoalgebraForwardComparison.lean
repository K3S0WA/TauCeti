/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import ComonadicComparison
public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicCoalgebraProp4RoundTrip
public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicCoalgebraDoubleForgetful
public import ComonadTransport

/-!
# The forward concrete coalgebra comparison

The strict co-Eilenberg--Moore comparison and a genuine original-to-top comonad isomorphism give
a concrete forward strict double functor, once the two vertical comparison equations are proved.
All original cells and all four pasting/identity fields are retained. No comparison is assumed
beyond the displayed vertical identity and composition equations.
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

local instance coalgebraForwardVerticalArrowCategory :
    Category.{max v s} (VerticalArrow D) := verticalArrowCategory (D := D)

namespace ComonadicPresentation

variable {F : CArrow H ⥤ VerticalArrow D}
  (P : ComonadicPresentation (D := D) H V U F)

/-- Bundle a vertical edge as an object of the total vertical-arrow category. -/
abbrev edgeArrow {X Y : C} (f : Edge V X Y) : VerticalArrow D where
  src := X
  tgt := Y
  hom := f

/-- The strict co-EM comparison coalgebra on the actual concrete carrier. -/
abbrev comparisonCoalgebra (f : VerticalArrow D) : P.adj.toComonad.Coalgebra :=
  (Comonad.comparison P.adj).obj f

/-- Transport the complete comparison coalgebra to the raw top-source comonad. -/
noncomputable def topComparisonCoalgebra
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    (f : VerticalArrow D) : (P.topSourceComonad H V U).toComonad.Coalgebra :=
  transportCoalgebra e (P.comparisonCoalgebra H V U f)

@[simp] lemma topComparisonCoalgebra_A
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    (f : VerticalArrow D) :
    (P.topComparisonCoalgebra H V U e f).A = (P.comparisonCoalgebra H V U f).A := rfl

/-- The comparison as a bundled exact-arrow coalgebra for the raw top-source comonad. -/
noncomputable def comparisonVertical
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    (f : VerticalArrow D) :
    FactorizationComonad.VerticalArrow (P.topSourceComonad H V U)
      (U.obj f.src) (U.obj f.tgt) where
  hom := U.vMap f.hom
  coalgebra := {
    str := (P.topComparisonCoalgebra H V U e f).a
    counit := (P.topComparisonCoalgebra H V U e f).counit
    coassoc := (P.topComparisonCoalgebra H V U e f).coassoc }

@[simp] lemma comparisonVertical_hom
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    (f : VerticalArrow D) :
    (P.comparisonVertical H V U e f).hom = U.vMap f.hom := rfl

/-- Convert the comparison coalgebra to the AWFS reconstructed from a composition law. -/
noncomputable def forwardVertical
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    (Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U))
    (f : VerticalArrow D) :
    CoalgebraArrow Q.toAlgebraicWFS (U.obj f.src) (U.obj f.tgt) :=
  FactorizationComonad.VerticalComposition.RoundTrip.toReconstructedVertical Q
    (P.comparisonVertical H V U e f)

@[simp] lemma forwardVertical_hom
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    (Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U))
    (f : VerticalArrow D) :
    (P.forwardVertical H V U e Q f).hom = U.vMap f.hom := rfl

/-- Map an original structured cell to a compatible first-factor coalgebra square. -/
theorem forwardCell
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    (Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U))
    {a b c d : C} {p : Edge H a b} {q : Edge H c d}
    {l : Edge V a c} {r : Edge V b d} (α : D.Cell p q l r) :
    CoalgebraArrow.Cell Q.toAlgebraicWFS (U.hMap p) (U.hMap q)
      (P.forwardVertical H V U e Q (edgeArrow H V l))
      (P.forwardVertical H V U e Q (edgeArrow H V r)) where
  w := ((totalArrowFunctor (D := D) H V U).map
    ({ top := p, bottom := q, cell := α } : Square D
      (edgeArrow H V l) (edgeArrow H V r))).w.symm
  h := (transportHom e ((Comonad.comparison P.adj).map
    ({ top := p, bottom := q, cell := α } : Square D
      (edgeArrow H V l) (edgeArrow H V r)))).h

/-- Transporting the input identity gives the reconstructed identity coalgebra. -/
theorem toReconstructedVertical_identity
    (Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U)) (X : C) :
    FactorizationComonad.VerticalComposition.RoundTrip.toReconstructedVertical Q
      (Q.idArrow X) = CoalgebraArrow.identityCoalgebra Q.toAlgebraicWFS X :=
  FactorizationComonad.VerticalComposition.RoundTrip.toReconstructedCoalgebra_identity Q X

/-- Upgrade a raw identity comparison to the reconstructed identity comparison. -/
theorem forwardVertical_id_of_comparison
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    (Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U)) (X : C)
    (h : P.comparisonVertical H V U e (VerticalArrow.id X) = Q.idArrow (U.obj X)) :
    P.forwardVertical H V U e Q (VerticalArrow.id X) =
      CoalgebraArrow.identityCoalgebra Q.toAlgebraicWFS (U.obj X) := by
  change FactorizationComonad.VerticalComposition.RoundTrip.toReconstructedVertical Q
    (P.comparisonVertical H V U e (VerticalArrow.id X)) = _
  rw [h]
  exact P.toReconstructedVertical_identity H V U Q (U.obj X)

/-- Upgrade a raw binary comparison to reconstructed vertical composition. -/
theorem forwardVertical_comp_of_comparison
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    (Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U))
    {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z)
    (h : P.comparisonVertical H V U e (edgeArrow H V (edgeComp V f g)) =
      Q.compArrow (P.comparisonVertical H V U e (edgeArrow H V f))
        (P.comparisonVertical H V U e (edgeArrow H V g))) :
    P.forwardVertical H V U e Q (edgeArrow H V (edgeComp V f g)) =
      CoalgebraArrow.comp Q.toAlgebraicWFS
        (P.forwardVertical H V U e Q (edgeArrow H V f))
        (P.forwardVertical H V U e Q (edgeArrow H V g)) := by
  change FactorizationComonad.VerticalComposition.RoundTrip.toReconstructedVertical Q
    (P.comparisonVertical H V U e (edgeArrow H V (edgeComp V f g))) = _
  rw [h]
  exact FactorizationComonad.VerticalComposition.RoundTrip.toReconstructedVertical_comp Q
    (P.comparisonVertical H V U e (edgeArrow H V f))
    (P.comparisonVertical H V U e (edgeArrow H V g))

/-- Assemble the forward strict double functor from the two vertical comparisons. -/
noncomputable def forwardOfVerticalLaws
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    (Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U))
    (hid : ∀ X, P.forwardVertical H V U e Q (VerticalArrow.id X) =
      CoalgebraArrow.identityCoalgebra Q.toAlgebraicWFS (U.obj X))
    (hcomp : ∀ {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z),
      P.forwardVertical H V U e Q (edgeArrow H V (edgeComp V f g)) =
        CoalgebraArrow.comp Q.toAlgebraicWFS
          (P.forwardVertical H V U e Q (edgeArrow H V f))
          (P.forwardVertical H V U e Q (edgeArrow H V g))) :
    StrictDoubleFunctor D (CoalgebraArrow.doubleCategory Q.toAlgebraicWFS) where
  obj := U.obj
  hMap := U.hMap
  hMap_id := U.hMap_id
  hMap_comp := U.hMap_comp
  vMap f := P.forwardVertical H V U e Q (edgeArrow H V f)
  vMap_id := hid
  vMap_comp := hcomp
  map α := ⟨P.forwardCell H V U e Q α⟩
  map_hId _ := by apply PLift.ext; apply Subsingleton.elim
  map_vId _ := by apply PLift.ext; apply Subsingleton.elim
  map_hComp _ _ := by apply PLift.ext; apply Subsingleton.elim
  map_vComp _ _ := by apply PLift.ext; apply Subsingleton.elim

/-- The assembled comparison lies over the original concrete commutative-square functor. -/
theorem forwardOfVerticalLaws_comp_forgetful
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    (Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U))
    (hid : ∀ X, P.forwardVertical H V U e Q (VerticalArrow.id X) =
      CoalgebraArrow.identityCoalgebra Q.toAlgebraicWFS (U.obj X))
    (hcomp : ∀ {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z),
      P.forwardVertical H V U e Q (edgeArrow H V (edgeComp V f g)) =
        CoalgebraArrow.comp Q.toAlgebraicWFS
          (P.forwardVertical H V U e Q (edgeArrow H V f))
          (P.forwardVertical H V U e Q (edgeArrow H V g))) :
    (P.forwardOfVerticalLaws H V U e Q hid hcomp).comp
      (CoalgebraArrow.forgetful Q.toAlgebraicWFS) = U := by
  refine StrictDoubleFunctor.hext
    (F := (P.forwardOfVerticalLaws H V U e Q hid hcomp).comp
      (CoalgebraArrow.forgetful Q.toAlgebraicWFS)) (G := U)
    (fun _ => rfl) (fun _ => .rfl) (fun _ => .rfl) ?_
  intro a b c d p q l r α
  apply heq_of_eq
  apply Subsingleton.elim

end ComonadicPresentation
end CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition
