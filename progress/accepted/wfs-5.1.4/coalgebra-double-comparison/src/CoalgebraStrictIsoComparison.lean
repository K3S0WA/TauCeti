/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import CoalgebraInverseComparison
public import ComonadicVerticalCells

/-!
# The original strict double-category coalgebra comparison

Forward and inverse comparisons assemble into a strict double isomorphism over the original
concrete commutative squares. The only vertical inputs are a genuine original-to-top comonad
isomorphism, a full vertical composition, and its two raw identity/composition comparisons.
This file is a conditional bridge, not a claim that those inputs have already been constructed.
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

local instance coalgebraStrictIsoVerticalArrowCategory :
    Category.{max v s} (VerticalArrow D) := verticalArrowCategory (D := D)

namespace ComonadicPresentation

variable {F : CArrow H ⥤ VerticalArrow D}
  (P : ComonadicPresentation (D := D) H V U F)

/-- Raw coalgebra cells are heterogeneously equal once all their boundaries agree. -/
theorem coalgebraCell_heq
    {Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U)}
    {a b c d a' b' c' d' : C}
    {p : Edge H a b} {q : Edge H c d} {p' : Edge H a' b'} {q' : Edge H c' d'}
    {l : CoalgebraArrow Q.toAlgebraicWFS a c} {r : CoalgebraArrow Q.toAlgebraicWFS b d}
    {l' : CoalgebraArrow Q.toAlgebraicWFS a' c'}
    {r' : CoalgebraArrow Q.toAlgebraicWFS b' d'}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    (hp : p ≍ p') (hq : q ≍ q') (hl : l ≍ l') (hr : r ≍ r')
    (α : CoalgebraArrow.Cell Q.toAlgebraicWFS p q l r)
    (β : CoalgebraArrow.Cell Q.toAlgebraicWFS p' q' l' r') : α ≍ β := by
  cases ha
  cases hb
  cases hc
  cases hd
  cases eq_of_heq hp
  cases eq_of_heq hq
  cases eq_of_heq hl
  cases eq_of_heq hr
  apply heq_of_eq
  apply Subsingleton.elim

/-- Lifted coalgebra cells are heterogeneously equal once all their boundaries agree. -/
theorem coalgebraCellPLift_heq
    {Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U)}
    {a b c d a' b' c' d' : C}
    {p : Edge H a b} {q : Edge H c d} {p' : Edge H a' b'} {q' : Edge H c' d'}
    {l : CoalgebraArrow Q.toAlgebraicWFS a c} {r : CoalgebraArrow Q.toAlgebraicWFS b d}
    {l' : CoalgebraArrow Q.toAlgebraicWFS a' c'}
    {r' : CoalgebraArrow Q.toAlgebraicWFS b' d'}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    (hp : p ≍ p') (hq : q ≍ q') (hl : l ≍ l') (hr : r ≍ r')
    (α : (CoalgebraArrow.doubleCategory Q.toAlgebraicWFS).Cell p q l r)
    (β : (CoalgebraArrow.doubleCategory Q.toAlgebraicWFS).Cell p' q' l' r') : α ≍ β := by
  cases ha
  cases hb
  cases hc
  cases hd
  cases eq_of_heq hp
  cases eq_of_heq hq
  cases eq_of_heq hl
  cases eq_of_heq hr
  apply heq_of_eq
  apply PLift.ext
  apply Subsingleton.elim

/-- The inverse preserves vertical identities, by cancellation against the forward identity. -/
theorem inverseVertical_id
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    (Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U))
    (hid : ∀ X, P.forwardVertical H V U e Q (VerticalArrow.id X) =
      CoalgebraArrow.identityCoalgebra Q.toAlgebraicWFS (U.obj X)) (X : C) :
    P.inverseVertical H V U e (CoalgebraArrow.identityCoalgebra Q.toAlgebraicWFS X) =
      edgeId V X := by
  apply P.forwardVertical_injective H V U e Q
  let hrt := P.forwardVertical_inverseVertical H V U e
    (CoalgebraArrow.identityCoalgebra Q.toAlgebraicWFS X)
  let hi := congr_arg_heq
    (fun Z : C => CoalgebraArrow.identityCoalgebra Q.toAlgebraicWFS Z) (P.obj_eq X)
  exact eq_of_heq ((hrt.trans hi.symm).trans (heq_of_eq (hid X)).symm)

/-- The inverse preserves vertical composition, by cancellation against forward composition. -/
theorem inverseVertical_comp
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    (Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U))
    (hcomp : ∀ {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z),
      P.forwardVertical H V U e Q (edgeArrow H V (edgeComp V f g)) =
        CoalgebraArrow.comp Q.toAlgebraicWFS
          (P.forwardVertical H V U e Q (edgeArrow H V f))
          (P.forwardVertical H V U e Q (edgeArrow H V g)))
    {X Y Z : C} (f : CoalgebraArrow Q.toAlgebraicWFS X Y)
    (g : CoalgebraArrow Q.toAlgebraicWFS Y Z) :
    P.inverseVertical H V U e (CoalgebraArrow.comp Q.toAlgebraicWFS f g) =
      edgeComp V (P.inverseVertical H V U e f) (P.inverseVertical H V U e g) := by
  apply P.forwardVertical_injective H V U e Q
  let hrt := P.forwardVertical_inverseVertical H V U e
    (CoalgebraArrow.comp Q.toAlgebraicWFS f g)
  let hf := P.forwardVertical_inverseVertical H V U e f
  let hg := P.forwardVertical_inverseVertical H V U e g
  let hc := @CategoryTheory.heq_comp C (CoalgebraArrow.verticalCategory Q.toAlgebraicWFS)
    (U.obj X) (U.obj Y) (U.obj Z) X Y Z
    (P.forwardVertical H V U e Q (P.inverseVerticalArrow H V U e f))
    (P.forwardVertical H V U e Q (P.inverseVerticalArrow H V U e g)) f g
    (P.obj_eq X) (P.obj_eq Y) (P.obj_eq Z) hf hg
  exact eq_of_heq ((hrt.trans hc.symm).trans
    (heq_of_eq (hcomp (P.inverseVertical H V U e f)
      (P.inverseVertical H V U e g))).symm)

/-- The complete raw-comonad coalgebra morphism represented by a reconstructed cell. -/
noncomputable def reconstructedCellHom
    {Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U)}
    {a b c d : C} {p : Edge H a b} {q : Edge H c d}
    {l : CoalgebraArrow Q.toAlgebraicWFS a c} {r : CoalgebraArrow Q.toAlgebraicWFS b d}
    (α : CoalgebraArrow.Cell Q.toAlgebraicWFS p q l r) :
    reconstructedCoalgebra H V U P l ⟶ reconstructedCoalgebra H V U P r where
  f := α.arrowHom
  h := α.h

@[simp] lemma reconstructedCellHom_f
    {Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U)}
    {a b c d : C} {p : Edge H a b} {q : Edge H c d}
    {l : CoalgebraArrow Q.toAlgebraicWFS a c} {r : CoalgebraArrow Q.toAlgebraicWFS b d}
    (α : CoalgebraArrow.Cell Q.toAlgebraicWFS p q l r) :
    (P.reconstructedCellHom H V U α).f = α.arrowHom := rfl

/-- Transport a reconstructed cell back to the original comonad. -/
noncomputable def originalCellHom
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    {Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U)}
    {a b c d : C} {p : Edge H a b} {q : Edge H c d}
    {l : CoalgebraArrow Q.toAlgebraicWFS a c} {r : CoalgebraArrow Q.toAlgebraicWFS b d}
    (α : CoalgebraArrow.Cell Q.toAlgebraicWFS p q l r) :
    P.originalReconstructedCoalgebra H V U e l ⟶ P.originalReconstructedCoalgebra H V U e r :=
  untransportHom e (P.reconstructedCellHom H V U α)

@[simp] lemma originalCellHom_f
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    {Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U)}
    {a b c d : C} {p : Edge H a b} {q : Edge H c d}
    {l : CoalgebraArrow Q.toAlgebraicWFS a c} {r : CoalgebraArrow Q.toAlgebraicWFS b d}
    (α : CoalgebraArrow.Cell Q.toAlgebraicWFS p q l r) :
    (P.originalCellHom H V U e α).f = α.arrowHom := rfl

/-- The strict-inverse square before its horizontal and vertical boundaries are reindexed. -/
noncomputable def inverseRawSquare
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    {Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U)}
    {a b c d : C} {p : Edge H a b} {q : Edge H c d}
    {l : CoalgebraArrow Q.toAlgebraicWFS a c} {r : CoalgebraArrow Q.toAlgebraicWFS b d}
    (α : CoalgebraArrow.Cell Q.toAlgebraicWFS p q l r) :=
  P.inverse.inverse.map (P.originalCellHom H V U e α)

/-- The raw inverse square has the required upper horizontal boundary. -/
lemma inverseRawSquare_top_heq
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    {Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U)}
    {a b c d : C} {p : Edge H a b} {q : Edge H c d}
    {l : CoalgebraArrow Q.toAlgebraicWFS a c} {r : CoalgebraArrow Q.toAlgebraicWFS b d}
    (α : CoalgebraArrow.Cell Q.toAlgebraicWFS p q l r) :
    (P.inverseRawSquare H V U e α).top ≍ p := by
  let _ : Category.{v} C := H
  let hL := P.inverse.comparison_inverse_obj P.adj (P.originalReconstructedCoalgebra H V U e l)
  let hR := P.inverse.comparison_inverse_obj P.adj (P.originalReconstructedCoalgebra H V U e r)
  have hf : ((Comonad.comparison P.adj).map (P.inverseRawSquare H V U e α)).f ≍
      (P.originalCellHom H V U e α).f := by
    exact Functor.postcomp_map_heq
      (F := P.inverse.inverse ⋙ Comonad.comparison P.adj)
      (G := 𝟭 P.adj.toComonad.Coalgebra) (f := P.originalCellHom H V U e α)
      P.adj.toComonad.forget hL hR
      (P.inverse_comparison_map_heq H V U (P.originalCellHom H V U e α))
  have hLA := congrArg (fun x : P.adj.toComonad.Coalgebra => x.A) hL
  have hRA := congrArg (fun x : P.adj.toComonad.Coalgebra => x.A) hR
  have ht := Prefunctor.map_congr_heq (@Arrow.leftFunc C H).toPrefunctor hLA hRA hf
  exact (P.hMap_self_heq H V U (P.inverseRawSquare H V U e α).top).symm.trans
    (ht.trans (heq_of_eq α.arrowHom_left))

/-- The raw inverse square has the required lower horizontal boundary. -/
lemma inverseRawSquare_bottom_heq
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    {Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U)}
    {a b c d : C} {p : Edge H a b} {q : Edge H c d}
    {l : CoalgebraArrow Q.toAlgebraicWFS a c} {r : CoalgebraArrow Q.toAlgebraicWFS b d}
    (α : CoalgebraArrow.Cell Q.toAlgebraicWFS p q l r) :
    (P.inverseRawSquare H V U e α).bottom ≍ q := by
  let _ : Category.{v} C := H
  let hL := P.inverse.comparison_inverse_obj P.adj (P.originalReconstructedCoalgebra H V U e l)
  let hR := P.inverse.comparison_inverse_obj P.adj (P.originalReconstructedCoalgebra H V U e r)
  have hf : ((Comonad.comparison P.adj).map (P.inverseRawSquare H V U e α)).f ≍
      (P.originalCellHom H V U e α).f := by
    exact Functor.postcomp_map_heq
      (F := P.inverse.inverse ⋙ Comonad.comparison P.adj)
      (G := 𝟭 P.adj.toComonad.Coalgebra) (f := P.originalCellHom H V U e α)
      P.adj.toComonad.forget hL hR
      (P.inverse_comparison_map_heq H V U (P.originalCellHom H V U e α))
  have hLA := congrArg (fun x : P.adj.toComonad.Coalgebra => x.A) hL
  have hRA := congrArg (fun x : P.adj.toComonad.Coalgebra => x.A) hR
  have ht := Prefunctor.map_congr_heq (@Arrow.rightFunc C H).toPrefunctor hLA hRA hf
  exact (P.hMap_self_heq H V U (P.inverseRawSquare H V U e α).bottom).symm.trans
    (ht.trans (heq_of_eq α.arrowHom_right))

/-- Reindex the strict-inverse square to the exact boundaries of the input cell. -/
noncomputable def inverseSquare
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    {Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U)}
    {a b c d : C} {p : Edge H a b} {q : Edge H c d}
    {l : CoalgebraArrow Q.toAlgebraicWFS a c} {r : CoalgebraArrow Q.toAlgebraicWFS b d}
    (α : CoalgebraArrow.Cell Q.toAlgebraicWFS p q l r) :
    Square D (P.inverseVerticalArrow H V U e l) (P.inverseVerticalArrow H V U e r) :=
  Square.reindex H V
    (VerticalArrow.reendpoint_eq H V (P.inverseRaw H V U e l)
      (P.inverseRaw_src H V U e l) (P.inverseRaw_tgt H V U e l)).symm
    (VerticalArrow.reendpoint_eq H V (P.inverseRaw H V U e r)
      (P.inverseRaw_src H V U e r) (P.inverseRaw_tgt H V U e r)).symm
    (P.inverseRawSquare H V U e α)
    (P.inverseRawSquare_top_heq H V U e α)
    (P.inverseRawSquare_bottom_heq H V U e α)

@[simp] lemma inverseSquare_top
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    {Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U)}
    {a b c d : C} {p : Edge H a b} {q : Edge H c d}
    {l : CoalgebraArrow Q.toAlgebraicWFS a c} {r : CoalgebraArrow Q.toAlgebraicWFS b d}
    (α : CoalgebraArrow.Cell Q.toAlgebraicWFS p q l r) :
    (P.inverseSquare H V U e α).top = p := by
  apply Square.reindex_top

@[simp] lemma inverseSquare_bottom
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    {Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U)}
    {a b c d : C} {p : Edge H a b} {q : Edge H c d}
    {l : CoalgebraArrow Q.toAlgebraicWFS a c} {r : CoalgebraArrow Q.toAlgebraicWFS b d}
    (α : CoalgebraArrow.Cell Q.toAlgebraicWFS p q l r) :
    (P.inverseSquare H V U e α).bottom = q := by
  apply Square.reindex_bottom

/-- The inverse map on structured cells, with exact displayed horizontal boundaries. -/
noncomputable def inverseCell
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    {Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U)}
    {a b c d : C} {p : Edge H a b} {q : Edge H c d}
    {l : CoalgebraArrow Q.toAlgebraicWFS a c} {r : CoalgebraArrow Q.toAlgebraicWFS b d}
    (α : CoalgebraArrow.Cell Q.toAlgebraicWFS p q l r) :
    D.Cell p q (P.inverseVertical H V U e l) (P.inverseVertical H V U e r) :=
  DoubleCategoryStruct.Cell.cast (P.inverseSquare_top H V U e α)
    (P.inverseSquare_bottom H V U e α) rfl rfl (P.inverseSquare H V U e α).cell

/-- Forward comparison after inverse comparison is the input coalgebra cell. -/
theorem forwardCell_inverseCell
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    {Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U)}
    {a b c d : C} {p : Edge H a b} {q : Edge H c d}
    {l : CoalgebraArrow Q.toAlgebraicWFS a c} {r : CoalgebraArrow Q.toAlgebraicWFS b d}
    (α : CoalgebraArrow.Cell Q.toAlgebraicWFS p q l r) :
    P.forwardCell H V U e Q (P.inverseCell H V U e α) ≍ α := by
  apply coalgebraCell_heq H V U P (P.obj_eq a) (P.obj_eq b) (P.obj_eq c) (P.obj_eq d)
  · exact P.hMap_self_heq H V U p
  · exact P.hMap_self_heq H V U q
  · exact P.forwardVertical_inverseVertical H V U e l
  · exact P.forwardVertical_inverseVertical H V U e r

include P in
/-- Original structured cells with fixed boundaries are equal by strict co-EM faithfulness. -/
theorem cell_eq {a b c d : C} {p : Edge H a b} {q : Edge H c d}
    {l : Edge V a c} {r : Edge V b d} (α β : D.Cell p q l r) : α = β := by
  let x : VerticalArrow D := edgeArrow H V l
  let y : VerticalArrow D := edgeArrow H V r
  let αs : Square D x y := { top := p, bottom := q, cell := α }
  let βs : Square D x y := { top := p, bottom := q, cell := β }
  have hm : (totalArrowFunctor (D := D) H V U).map αs =
      (totalArrowFunctor (D := D) H V U).map βs := by
    apply Arrow.hom_ext <;> rfl
  have hk : (Comonad.comparison P.adj).map αs = (Comonad.comparison P.adj).map βs := by
    apply Comonad.Coalgebra.Hom.ext' _ _ _ _ hm
  have hi := congrArg
    (fun φ : (Comonad.comparison P.adj).obj x ⟶ (Comonad.comparison P.adj).obj y =>
      P.inverse.inverse.map φ) hk
  have hα := P.comparison_inverse_map_heq H V U αs
  have hβ := P.comparison_inverse_map_heq H V U βs
  have hs : αs = βs := eq_of_heq (hα.symm.trans ((heq_of_eq hi).trans hβ))
  have hc : αs.cell ≍ βs.cell := by rw [hs]
  exact eq_of_heq hc

include P in
/-- Original structured cells are heterogeneously equal whenever all boundaries agree. -/
theorem cell_heq {a b c d a' b' c' d' : C}
    {p : Edge H a b} {q : Edge H c d} {p' : Edge H a' b'} {q' : Edge H c' d'}
    {l : Edge V a c} {r : Edge V b d} {l' : Edge V a' c'} {r' : Edge V b' d'}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    (hp : p ≍ p') (hq : q ≍ q') (hl : l ≍ l') (hr : r ≍ r')
    (α : D.Cell p q l r) (β : D.Cell p' q' l' r') : α ≍ β := by
  cases ha
  cases hb
  cases hc
  cases hd
  cases eq_of_heq hp
  cases eq_of_heq hq
  cases eq_of_heq hl
  cases eq_of_heq hr
  exact heq_of_eq (P.cell_eq H V U α β)

/-- Assemble the inverse strict double functor from the two forward comparisons. -/
noncomputable def inverseOfVerticalLaws
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    (Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U))
    (hid : ∀ X, P.forwardVertical H V U e Q (VerticalArrow.id X) =
      CoalgebraArrow.identityCoalgebra Q.toAlgebraicWFS (U.obj X))
    (hcomp : ∀ {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z),
      P.forwardVertical H V U e Q (edgeArrow H V (edgeComp V f g)) =
        CoalgebraArrow.comp Q.toAlgebraicWFS
          (P.forwardVertical H V U e Q (edgeArrow H V f))
          (P.forwardVertical H V U e Q (edgeArrow H V g))) :
    StrictDoubleFunctor (CoalgebraArrow.doubleCategory Q.toAlgebraicWFS) D where
  obj a := a
  hMap f := f
  hMap_id _ := rfl
  hMap_comp _ _ := rfl
  vMap f := P.inverseVertical H V U e f
  vMap_id := P.inverseVertical_id H V U e Q hid
  vMap_comp := P.inverseVertical_comp H V U e Q hcomp
  map α := P.inverseCell H V U e α.down
  map_hId _ := P.cell_eq H V U _ _
  map_vId _ := P.cell_eq H V U _ _
  map_hComp _ _ := P.cell_eq H V U _ _
  map_vComp _ _ := P.cell_eq H V U _ _

/-- Conditional strict-double recognition, with only the displayed genuine inputs remaining. -/
noncomputable def strictDoubleIsoOfVerticalLaws
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    (Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U))
    (hid : ∀ X, P.forwardVertical H V U e Q (VerticalArrow.id X) =
      CoalgebraArrow.identityCoalgebra Q.toAlgebraicWFS (U.obj X))
    (hcomp : ∀ {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z),
      P.forwardVertical H V U e Q (edgeArrow H V (edgeComp V f g)) =
        CoalgebraArrow.comp Q.toAlgebraicWFS
          (P.forwardVertical H V U e Q (edgeArrow H V f))
          (P.forwardVertical H V U e Q (edgeArrow H V g))) :
    StrictDoubleIso D (CoalgebraArrow.doubleCategory Q.toAlgebraicWFS) where
  hom := P.forwardOfVerticalLaws H V U e Q hid hcomp
  inv := P.inverseOfVerticalLaws H V U e Q hid hcomp
  hom_inv_id := by
    apply StrictDoubleFunctor.hext
    · exact P.obj_eq
    · intro a b f
      exact P.hMap_self_heq H V U f
    · intro a b f
      exact P.inverseVertical_forward H V U e Q f
    · intro a b c d p q l r α
      apply P.cell_heq H V U (P.obj_eq a) (P.obj_eq b) (P.obj_eq c) (P.obj_eq d)
      · exact P.hMap_self_heq H V U p
      · exact P.hMap_self_heq H V U q
      · exact P.inverseVertical_forward H V U e Q l
      · exact P.inverseVertical_forward H V U e Q r
  inv_hom_id := by
    apply StrictDoubleFunctor.hext
    · exact P.obj_eq
    · intro a b f
      exact P.hMap_self_heq H V U f
    · intro a b f
      exact P.forwardVertical_inverseVertical H V U e f
    · intro a b c d p q l r α
      apply coalgebraCellPLift_heq H V U P (P.obj_eq a) (P.obj_eq b)
        (P.obj_eq c) (P.obj_eq d)
      · exact P.hMap_self_heq H V U p
      · exact P.hMap_self_heq H V U q
      · exact P.forwardVertical_inverseVertical H V U e l
      · exact P.forwardVertical_inverseVertical H V U e r

/-- The forward half of the strict double iso recovers the original concrete functor. -/
theorem strictDoubleIsoOfVerticalLaws_hom_comp_forgetful
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    (Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U))
    (hid : ∀ X, P.forwardVertical H V U e Q (VerticalArrow.id X) =
      CoalgebraArrow.identityCoalgebra Q.toAlgebraicWFS (U.obj X))
    (hcomp : ∀ {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z),
      P.forwardVertical H V U e Q (edgeArrow H V (edgeComp V f g)) =
        CoalgebraArrow.comp Q.toAlgebraicWFS
          (P.forwardVertical H V U e Q (edgeArrow H V f))
          (P.forwardVertical H V U e Q (edgeArrow H V g))) :
    (P.strictDoubleIsoOfVerticalLaws H V U e Q hid hcomp).hom.comp
      (CoalgebraArrow.forgetful Q.toAlgebraicWFS) = U :=
  P.forwardOfVerticalLaws_comp_forgetful H V U e Q hid hcomp

/-- The forward comparison satisfies the recorded identity-on-objects equation. -/
theorem strictDoubleIsoOfVerticalLaws_hom_obj
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    (Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U))
    (hid : ∀ X, P.forwardVertical H V U e Q (VerticalArrow.id X) =
      CoalgebraArrow.identityCoalgebra Q.toAlgebraicWFS (U.obj X))
    (hcomp : ∀ {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z),
      P.forwardVertical H V U e Q (edgeArrow H V (edgeComp V f g)) =
        CoalgebraArrow.comp Q.toAlgebraicWFS
          (P.forwardVertical H V U e Q (edgeArrow H V f))
          (P.forwardVertical H V U e Q (edgeArrow H V g))) (a : C) :
    (P.strictDoubleIsoOfVerticalLaws H V U e Q hid hcomp).hom.obj a = a :=
  P.obj_eq a

/-- The strict inverse is definitionally the identity on objects. -/
theorem strictDoubleIsoOfVerticalLaws_inv_obj
    (e : P.adj.toComonad ≅ (P.topSourceComonad H V U).toComonad)
    (Q : FactorizationComonad.VerticalComposition (P.topSourceComonad H V U))
    (hid : ∀ X, P.forwardVertical H V U e Q (VerticalArrow.id X) =
      CoalgebraArrow.identityCoalgebra Q.toAlgebraicWFS (U.obj X))
    (hcomp : ∀ {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z),
      P.forwardVertical H V U e Q (edgeArrow H V (edgeComp V f g)) =
        CoalgebraArrow.comp Q.toAlgebraicWFS
          (P.forwardVertical H V U e Q (edgeArrow H V f))
          (P.forwardVertical H V U e Q (edgeArrow H V g))) (a : C) :
    (P.strictDoubleIsoOfVerticalLaws H V U e Q hid hcomp).inv.obj a = a := rfl

end ComonadicPresentation
end CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition
