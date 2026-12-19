/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import ComonadicComposition

/-!
# Cells for transported vertical composition in strict coalgebra recognition

Middle objects and middle horizontal boundaries are retained explicitly. The constructions below
paste original structured cells after eliminating only generic vertical-object equalities. They
also record the heterogeneous recovery of raw horizontal boundaries from the strict EM inverse.
-/

@[expose] public section

universe s v u w

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition

open CategoryTheory
open TauCeti StrictDoubleCategory DoubleCategoryStruct
open CategoryTheory.Comonad

variable {C : Type u} (H : Category.{v} C) (V : Category.{w} C)
  {D : StrictDoubleCategory.{s} C H V}
  (U : StrictDoubleFunctor D (@commutativeSquares C H))

local instance : Category.{max v s} (VerticalArrow D) := verticalArrowCategory (D := D)

/-- Transporting a horizontal edge along equal endpoints is heterogeneously itself. -/
theorem horizontalTransport_heq {X Y X' Y' : C} (hX : X' = X)
    (hY : Y' = Y) (f : Edge H X Y) :
    Hcomp H (Hcomp H (Hcast H hX) f) (Hcast H hY.symm) ≍ f := by
  cases hX
  cases hY
  simp [Hcomp, Hcast]


/-- Reindex the source object of an original square without choosing its raw boundaries anew. -/
def reindexSquareLeft {f f' g : VerticalArrow D} (hf : f = f')
    (α : Square D f g) : Square D f' g := by
  cases hf
  exact α

/-- Reindex the target object of an original square without choosing its raw boundaries anew. -/
def reindexSquareRight {f g g' : VerticalArrow D} (hg : g = g')
    (α : Square D f g) : Square D f g' := by
  cases hg
  exact α

theorem reindexSquareLeft_top_heq {f f' g : VerticalArrow D} (hf : f = f')
    (α : Square D f g) : (reindexSquareLeft H V hf α).top ≍ α.top := by
  cases hf
  rfl

/-- Reindexing on the target preserves the raw upper boundary heterogeneously. -/
theorem reindexSquareRight_top_heq {f g g' : VerticalArrow D} (hg : g = g')
    (α : Square D f g) : (reindexSquareRight H V hg α).top ≍ α.top := by
  cases hg
  rfl

/-- Reindexing on the target preserves the raw lower boundary heterogeneously. -/
theorem reindexSquareRight_bottom_heq {f g g' : VerticalArrow D} (hg : g = g')
    (α : Square D f g) : (reindexSquareRight H V hg α).bottom ≍ α.bottom := by
  cases hg
  rfl

/-- Reindexing on the source preserves the raw lower boundary heterogeneously. -/
theorem reindexSquareLeft_bottom_heq {f f' g : VerticalArrow D} (hf : f = f')
    (α : Square D f g) : (reindexSquareLeft H V hf α).bottom ≍ α.bottom := by
  cases hf
  rfl

namespace ComonadicPresentation

variable {F : CArrow H ⥤ VerticalArrow D}
  (P : ComonadicPresentation (D := D) H V U F)

include P in
/-- The concrete horizontal map is heterogeneously the original horizontal edge. -/
theorem hMap_self_heq {X Y : C} (f : Edge H X Y) : U.hMap f ≍ f := by
  exact (heq_of_eq (P.hMap_eq f)).trans
    (horizontalTransport_heq H (P.obj_eq X) (P.obj_eq Y) f)

/-- The other strict inverse law on original structured squares, on morphisms. -/
theorem comparison_inverse_map_heq {x y : VerticalArrow D} (φ : x ⟶ y) :
    P.inverse.inverse.map ((Comonad.comparison P.adj).map φ) ≍ φ := by
  exact Functor.hcongr_hom P.comparison_inverse φ

/-- Applying comparison after the strict inverse recovers a coalgebra morphism, up to its recorded
carrier endpoints. -/
theorem inverse_comparison_map_heq {a b : P.adj.toComonad.Coalgebra} (φ : a ⟶ b) :
    (Comonad.comparison P.adj).map (P.inverse.inverse.map φ) ≍ φ := by
  exact Functor.hcongr_hom P.inverse.inverse_comparison φ

/-- The total-arrow square of a strict-inverse image is the input ordinary square, up to carrier
transport. -/
theorem inverse_map_f_heq {a b : P.adj.toComonad.Coalgebra} (φ : a ⟶ b) :
    (totalArrowFunctor (D := D) H V U).map (P.inverse.inverse.map φ) ≍ φ.f := by
  let hL := P.inverse.comparison_inverse_obj P.adj a
  let hR := P.inverse.comparison_inverse_obj P.adj b
  exact Functor.postcomp_map_heq
    (F := P.inverse.inverse ⋙ Comonad.comparison P.adj)
    (G := 𝟭 P.adj.toComonad.Coalgebra) (f := φ) P.adj.toComonad.forget hL hR
    (inverse_comparison_map_heq H V U P φ)

/-- The raw top boundary of a strict-inverse square is recovered by the ordinary left component. -/
theorem inverse_map_top_heq {a b : P.adj.toComonad.Coalgebra} (φ : a ⟶ b) :
    (P.inverse.inverse.map φ).top ≍ φ.f.left := by
  let _ : Category.{v} C := H
  let hL := P.inverse.comparison_inverse_obj P.adj a
  let hR := P.inverse.comparison_inverse_obj P.adj b
  have hLA := congrArg (fun x : P.adj.toComonad.Coalgebra => x.A) hL
  have hRA := congrArg (fun x : P.adj.toComonad.Coalgebra => x.A) hR
  have ht := Prefunctor.map_congr_heq (@Arrow.leftFunc C H).toPrefunctor hLA hRA
    (inverse_map_f_heq H V U P φ)
  exact (P.hMap_self_heq H V U (P.inverse.inverse.map φ).top).symm.trans ht

/-- The raw bottom boundary is recovered by the ordinary right component. -/
theorem inverse_map_bottom_heq {a b : P.adj.toComonad.Coalgebra} (φ : a ⟶ b) :
    (P.inverse.inverse.map φ).bottom ≍ φ.f.right := by
  let _ : Category.{v} C := H
  let hL := P.inverse.comparison_inverse_obj P.adj a
  let hR := P.inverse.comparison_inverse_obj P.adj b
  have hLA := congrArg (fun x : P.adj.toComonad.Coalgebra => x.A) hL
  have hRA := congrArg (fun x : P.adj.toComonad.Coalgebra => x.A) hR
  have ht := Prefunctor.map_congr_heq (@Arrow.rightFunc C H).toPrefunctor hLA hRA
    (inverse_map_f_heq H V U P φ)
  exact (P.hMap_self_heq H V U (P.inverse.inverse.map φ).bottom).symm.trans ht

/-- The strict comparison object on a structured square source is inverted by the presentation. -/
theorem comparison_inverse_obj (x : VerticalArrow D) :
    P.inverse.inverse.obj ((Comonad.comparison P.adj).obj x) = x := by
  exact congrArg (fun K : VerticalArrow D ⥤ VerticalArrow D => K.obj x)
    P.comparison_inverse

/-- The strict-inverse square associated to a coalgebra isomorphism out of a comparison object. -/
noncomputable def strictInverseSquareOfIso (x : VerticalArrow D)
    (a : P.adj.toComonad.Coalgebra) (i : (Comonad.comparison P.adj).obj x ≅ a) :
    Square D (P.inverse.inverse.obj a) x :=
  reindexSquareRight H V (P.comparison_inverse_obj H V U x)
    (P.inverse.inverse.map i.inv)

/-- The reversed strict-inverse square associated to the same coalgebra isomorphism. -/
noncomputable def strictInverseSquareOfIsoSymm (x : VerticalArrow D)
    (a : P.adj.toComonad.Coalgebra) (i : (Comonad.comparison P.adj).obj x ≅ a) :
    Square D x (P.inverse.inverse.obj a) :=
  reindexSquareLeft H V (P.comparison_inverse_obj H V U x)
    (P.inverse.inverse.map i.hom)

theorem strictInverseSquareOfIso_top_heq (x : VerticalArrow D)
    (a : P.adj.toComonad.Coalgebra) (i : (Comonad.comparison P.adj).obj x ≅ a) :
    (P.strictInverseSquareOfIso H V U x a i).top ≍ i.inv.f.left := by
  exact (reindexSquareRight_top_heq H V (P.comparison_inverse_obj H V U x)
    (P.inverse.inverse.map i.inv)).trans (P.inverse_map_top_heq H V U i.inv)

theorem strictInverseSquareOfIso_bottom_heq (x : VerticalArrow D)
    (a : P.adj.toComonad.Coalgebra) (i : (Comonad.comparison P.adj).obj x ≅ a) :
    (P.strictInverseSquareOfIso H V U x a i).bottom ≍ i.inv.f.right := by
  exact (reindexSquareRight_bottom_heq H V (P.comparison_inverse_obj H V U x)
    (P.inverse.inverse.map i.inv)).trans (P.inverse_map_bottom_heq H V U i.inv)

theorem strictInverseSquareOfIsoSymm_top_heq (x : VerticalArrow D)
    (a : P.adj.toComonad.Coalgebra) (i : (Comonad.comparison P.adj).obj x ≅ a) :
    (P.strictInverseSquareOfIsoSymm H V U x a i).top ≍ i.hom.f.left := by
  exact (reindexSquareLeft_top_heq H V (P.comparison_inverse_obj H V U x)
    (P.inverse.inverse.map i.hom)).trans (P.inverse_map_top_heq H V U i.hom)

theorem strictInverseSquareOfIsoSymm_bottom_heq (x : VerticalArrow D)
    (a : P.adj.toComonad.Coalgebra) (i : (Comonad.comparison P.adj).obj x ≅ a) :
    (P.strictInverseSquareOfIsoSymm H V U x a i).bottom ≍ i.hom.f.right := by
  exact (reindexSquareLeft_bottom_heq H V (P.comparison_inverse_obj H V U x)
    (P.inverse.inverse.map i.hom)).trans (P.inverse_map_bottom_heq H V U i.hom)

end ComonadicPresentation

/-- Vertical pasting with an explicit equality between the middle objects. -/
def verticalPaste (x y : VerticalArrow D) (h : x.tgt = y.src) : VerticalArrow D where
  src := x.src
  tgt := y.tgt
  hom := edgeComp V (edgeComp V x.hom (ComonadicPresentation.Vcast V h)) y.hom

/-- The accepted original precomposite is vertical pasting of its strict-inverse representatives. -/
theorem precomposite_eq_verticalPaste {F : CArrow H ⥤ VerticalArrow D}
    (P : ComonadicPresentation (D := D) H V U F) (a b : P.adj.toComonad.Coalgebra)
    (hab : a.A.right = b.A.left) :
    P.precomposite H V U a b hab =
      verticalPaste H V (P.inverse.inverse.obj a) (P.inverse.inverse.obj b)
        (P.precompose H V U a b hab) := rfl

/-- Paste compatible original cells on two explicit vertical pastings. Only generic object
identifications and the heterogeneous middle horizontal boundary are eliminated. -/
def verticalPasteCell {x x' y y' : VerticalArrow D}
    (h : x.tgt = y.src) (h' : x'.tgt = y'.src)
    (α : Square D x x') (β : Square D y y') (hmid : α.bottom ≍ β.top) :
    Square D (verticalPaste H V x y h) (verticalPaste H V x' y' h') := by
  cases x
  cases y
  cases x'
  cases y'
  cases h
  cases h'
  cases α with | mk atop abottom acell =>
    cases β with | mk btop bbottom bcell =>
      cases eq_of_heq hmid
      exact {
        top := atop
        bottom := bbottom
        cell := D.vComp (D.vComp acell (D.vId abottom)) bcell }

@[simp] lemma verticalPasteCell_top {x x' y y' : VerticalArrow D}
    (h : x.tgt = y.src) (h' : x'.tgt = y'.src)
    (α : Square D x x') (β : Square D y y') (hmid : α.bottom ≍ β.top) :
    (verticalPasteCell H V h h' α β hmid).top = α.top := by
  cases x
  cases y
  cases x'
  cases y'
  cases h
  cases h'
  cases α with | mk atop abottom acell =>
    cases β with | mk btop bbottom bcell =>
      cases eq_of_heq hmid
      rfl

@[simp] lemma verticalPasteCell_bottom {x x' y y' : VerticalArrow D}
    (h : x.tgt = y.src) (h' : x'.tgt = y'.src)
    (α : Square D x x') (β : Square D y y') (hmid : α.bottom ≍ β.top) :
    (verticalPasteCell H V h h' α β hmid).bottom = β.bottom := by
  cases x
  cases y
  cases x'
  cases y'
  cases h
  cases h'
  cases α with | mk atop abottom acell =>
    cases β with | mk btop bbottom bcell =>
      cases eq_of_heq hmid
      rfl

/-- The left-unit cell for an explicitly midpoint-transported vertical identity paste. -/
def verticalPasteLeftIdSquare {X : C} (x : VerticalArrow D) (h : X = x.src) :
    Square D (verticalPaste H V (VerticalArrow.id X) x h) x := by
  cases x with | mk src tgt hom =>
    cases h
    exact {
      top := Hid H _
      bottom := Hid H _
      cell := DoubleCategoryStruct.Cell.cast rfl rfl
        (by simp [verticalPaste, VerticalArrow.id, edgeComp]) rfl
        (D.hId hom) }

/-- The right-unit cell for an explicitly midpoint-transported vertical identity paste. -/
def verticalPasteRightIdSquare {Y : C} (x : VerticalArrow D) (h : x.tgt = Y) :
    Square D (verticalPaste H V x (VerticalArrow.id Y) h) x := by
  cases x with | mk src tgt hom =>
    cases h
    exact {
      top := Hid H _
      bottom := Hid H _
      cell := DoubleCategoryStruct.Cell.cast rfl rfl
        (by simp [verticalPaste, VerticalArrow.id, edgeComp]) rfl
        (D.hId hom) }

theorem verticalPasteLeftIdSquare_top_heq {X : C}
    (x : VerticalArrow D) (h : X = x.src) :
    (verticalPasteLeftIdSquare H V x h).top ≍ Hid H X := by
  cases x
  cases h
  rfl

theorem verticalPasteLeftIdSquare_bottom_heq {X : C}
    (x : VerticalArrow D) (h : X = x.src) :
    (verticalPasteLeftIdSquare H V x h).bottom ≍ Hid H x.tgt := by
  cases x
  cases h
  rfl

theorem verticalPasteRightIdSquare_top_heq {Y : C}
    (x : VerticalArrow D) (h : x.tgt = Y) :
    (verticalPasteRightIdSquare H V x h).top ≍ Hid H x.src := by
  cases x
  cases h
  rfl

theorem verticalPasteRightIdSquare_bottom_heq {Y : C}
    (x : VerticalArrow D) (h : x.tgt = Y) :
    (verticalPasteRightIdSquare H V x h).bottom ≍ Hid H Y := by
  cases x
  cases h
  rfl

/-- Vertical associativity for pastes with independently retained midpoint equalities. -/
def verticalPasteAssocSquare {x y z : VerticalArrow D}
    (hxy : x.tgt = y.src) (hyz : y.tgt = z.src)
    (hxy' : x.tgt = y.src) (hyz' : y.tgt = z.src) :
    Square D
      (verticalPaste H V (verticalPaste H V x y hxy) z hyz)
      (verticalPaste H V x (verticalPaste H V y z hyz') hxy') := by
  cases x
  cases y
  cases z
  cases hxy
  cases hyz
  cases hxy'
  cases hyz'
  exact {
    top := Hid H _
    bottom := Hid H _
    cell := DoubleCategoryStruct.Cell.cast rfl rfl
      (by simp [verticalPaste, edgeComp, Category.assoc]) rfl
      (D.hId _) }

theorem verticalPasteAssocSquare_top_heq {x y z : VerticalArrow D}
    (hxy : x.tgt = y.src) (hyz : y.tgt = z.src)
    (hxy' : x.tgt = y.src) (hyz' : y.tgt = z.src) :
    (verticalPasteAssocSquare H V hxy hyz hxy' hyz').top ≍ Hid H x.src := by
  cases x
  cases y
  cases z
  cases hxy
  cases hyz
  cases hxy'
  cases hyz'
  rfl

/-- The associator's lower boundary is the identity up to object transport. -/
theorem verticalPasteAssocSquare_bottom_heq {x y z : VerticalArrow D}
    (hxy : x.tgt = y.src) (hyz : y.tgt = z.src)
    (hxy' : x.tgt = y.src) (hyz' : y.tgt = z.src) :
    (verticalPasteAssocSquare H V hxy hyz hxy' hyz').bottom ≍ Hid H z.tgt := by
  cases x
  cases y
  cases z
  cases hxy
  cases hyz
  cases hxy'
  cases hyz'
  rfl

end CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition
