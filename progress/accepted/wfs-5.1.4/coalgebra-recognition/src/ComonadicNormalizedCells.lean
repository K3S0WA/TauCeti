/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import ComonadicNormalizedOperations

/-!
# Source cells for normalized strict-recognition composition

Two ordinary full-coalgebra squares are mapped through the actual strict co-EM inverse and
vertically pasted in the original double category. Exact composite comparison isomorphisms then
place the result on the required ordinary composite square. Full coalgebra compatibility is
inherited from functoriality rather than asserted from underlying arrows alone.
-/

@[expose] public section

universe s v u w

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition

open CategoryTheory
open TauCeti StrictDoubleCategory DoubleCategoryStruct
open CategoryTheory.Comonad
open CategoryTheory.MorphismProperty.FunctorialFactorizationData

variable {C : Type u} (H : Category.{v} C) (V : Category.{w} C)
  {D : StrictDoubleCategory.{s} C H V}
  (U : StrictDoubleFunctor D (@commutativeSquares C H))

local instance : Category.{max v s} (VerticalArrow D) := verticalArrowCategory (D := D)

namespace ComonadicPresentation

variable {F : CArrow H ⥤ VerticalArrow D}
  (P : ComonadicPresentation (D := D) H V U F)
  {L R : @MorphismProperty C H.toCategoryStruct}
  {G : @FunctorialFactorizationData C H L R}
  (K : @FactorizationComonad C H L R G) (e : P.adj.toComonad ≅ K.toComonad)

/-- The original structured vertical pasting of two source coalgebra cells. -/
noncomputable def structuredCompositeCell {X Y Z X' Y' Z' : C}
    {f : Edge H X Y} {g : Edge H Y Z} {f' : Edge H X' Y'} {g' : Edge H Y' Z'}
    {p : Edge H X X'} {q : Edge H Y Y'} {r : Edge H Z Z'}
    (wf : Hcomp H p f' = Hcomp H f q) (wg : Hcomp H q g' = Hcomp H g r)
    {a : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ f)}
    {b : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ g)}
    {a' : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ f')}
    {b' : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ g')}
    (α : FactorizationComonad.Cell a a' (@Arrow.homMk C H _ _ p q wf))
    (β : FactorizationComonad.Cell b b' (@Arrow.homMk C H _ _ q r wg)) :
    Square D
      (P.precomposite H V U (P.originalCoalgebra H V U K e a)
        (P.originalCoalgebra H V U K e b) rfl)
      (P.precomposite H V U (P.originalCoalgebra H V U K e a')
        (P.originalCoalgebra H V U K e b') rfl) :=
  verticalPasteCell H V _ _
    (P.inverse.inverse.map (untransportHom e α.toHom))
    (P.inverse.inverse.map (untransportHom e β.toHom))
    ((P.inverse_map_bottom_heq H V U (untransportHom e α.toHom)).trans
      (P.inverse_map_top_heq H V U (untransportHom e β.toHom)).symm)

@[simp] theorem structuredCompositeCell_top {X Y Z X' Y' Z' : C}
    {f : Edge H X Y} {g : Edge H Y Z} {f' : Edge H X' Y'} {g' : Edge H Y' Z'}
    {p : Edge H X X'} {q : Edge H Y Y'} {r : Edge H Z Z'}
    (wf : Hcomp H p f' = Hcomp H f q) (wg : Hcomp H q g' = Hcomp H g r)
    {a : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ f)}
    {b : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ g)}
    {a' : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ f')}
    {b' : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ g')}
    (α : FactorizationComonad.Cell a a' (@Arrow.homMk C H _ _ p q wf))
    (β : FactorizationComonad.Cell b b' (@Arrow.homMk C H _ _ q r wg)) :
    (P.structuredCompositeCell H V U K e wf wg α β).top =
      (P.inverse.inverse.map (untransportHom e α.toHom)).top := by
  apply verticalPasteCell_top

@[simp] theorem structuredCompositeCell_bottom {X Y Z X' Y' Z' : C}
    {f : Edge H X Y} {g : Edge H Y Z} {f' : Edge H X' Y'} {g' : Edge H Y' Z'}
    {p : Edge H X X'} {q : Edge H Y Y'} {r : Edge H Z Z'}
    (wf : Hcomp H p f' = Hcomp H f q) (wg : Hcomp H q g' = Hcomp H g r)
    {a : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ f)}
    {b : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ g)}
    {a' : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ f')}
    {b' : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ g')}
    (α : FactorizationComonad.Cell a a' (@Arrow.homMk C H _ _ p q wf))
    (β : FactorizationComonad.Cell b b' (@Arrow.homMk C H _ _ q r wg)) :
    (P.structuredCompositeCell H V U K e wf wg α β).bottom =
      (P.inverse.inverse.map (untransportHom e β.toHom)).bottom := by
  apply verticalPasteCell_bottom

/-- The original full-coalgebra map between exact ordinary composites. -/
noncomputable def originalCompositeHom {X Y Z X' Y' Z' : C}
    {f : Edge H X Y} {g : Edge H Y Z} {f' : Edge H X' Y'} {g' : Edge H Y' Z'}
    {p : Edge H X X'} {q : Edge H Y Y'} {r : Edge H Z Z'}
    (wf : Hcomp H p f' = Hcomp H f q) (wg : Hcomp H q g' = Hcomp H g r)
    {a : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ f)}
    {b : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ g)}
    {a' : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ f')}
    {b' : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ g')}
    (α : FactorizationComonad.Cell a a' (@Arrow.homMk C H _ _ p q wf))
    (β : FactorizationComonad.Cell b b' (@Arrow.homMk C H _ _ q r wg)) :
    P.originalComposite H V U K e a b ⟶ P.originalComposite H V U K e a' b' :=
  (P.originalCompositeIso H V U K e a b).inv ≫
    (Comonad.comparison P.adj).map (P.structuredCompositeCell H V U K e wf wg α β) ≫
    (P.originalCompositeIso H V U K e a' b').hom

/-- Transport the exact original composite cell to the normalized comonad. -/
noncomputable def normalizedCompositeHom {X Y Z X' Y' Z' : C}
    {f : Edge H X Y} {g : Edge H Y Z} {f' : Edge H X' Y'} {g' : Edge H Y' Z'}
    {p : Edge H X X'} {q : Edge H Y Y'} {r : Edge H Z Z'}
    (wf : Hcomp H p f' = Hcomp H f q) (wg : Hcomp H q g' = Hcomp H g r)
    {a : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ f)}
    {b : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ g)}
    {a' : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ f')}
    {b' : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ g')}
    (α : FactorizationComonad.Cell a a' (@Arrow.homMk C H _ _ p q wf))
    (β : FactorizationComonad.Cell b b' (@Arrow.homMk C H _ _ q r wg)) :
    transportCoalgebra e (P.originalComposite H V U K e a b) ⟶
      transportCoalgebra e (P.originalComposite H V U K e a' b') :=
  transportHom e (P.originalCompositeHom H V U K e wf wg α β)

/-- The normalized composite cell has the required left boundary. -/
theorem normalizedCompositeHom_f_left {X Y Z X' Y' Z' : C}
    {f : Edge H X Y} {g : Edge H Y Z} {f' : Edge H X' Y'} {g' : Edge H Y' Z'}
    {p : Edge H X X'} {q : Edge H Y Y'} {r : Edge H Z Z'}
    (wf : Hcomp H p f' = Hcomp H f q) (wg : Hcomp H q g' = Hcomp H g r)
    {a : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ f)}
    {b : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ g)}
    {a' : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ f')}
    {b' : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ g')}
    (α : FactorizationComonad.Cell a a' (@Arrow.homMk C H _ _ p q wf))
    (β : FactorizationComonad.Cell b b' (@Arrow.homMk C H _ _ q r wg)) :
    (P.normalizedCompositeHom H V U K e wf wg α β).f.left = p := by
  let _ : Category.{v} C := H
  change ((P.originalCompositeIso H V U K e a b).inv.f ≫
    (totalArrowFunctor (D := D) H V U).map
      (P.structuredCompositeCell H V U K e wf wg α β) ≫
    (P.originalCompositeIso H V U K e a' b').hom.f).left = p
  have hproj : ((P.originalCompositeIso H V U K e a b).inv.f ≫
      (totalArrowFunctor (D := D) H V U).map
        (P.structuredCompositeCell H V U K e wf wg α β) ≫
      (P.originalCompositeIso H V U K e a' b').hom.f).left =
      (P.originalCompositeIso H V U K e a b).inv.f.left ≫
        U.hMap (P.structuredCompositeCell H V U K e wf wg α β).top ≫
        (P.originalCompositeIso H V U K e a' b').hom.f.left := rfl
  erw [hproj, originalCompositeIso_inv_left, originalCompositeIso_hom_left,
    structuredCompositeCell_top]
  symm
  apply (conj_eqToHom_iff_heq p (U.hMap
    (P.inverse.inverse.map (untransportHom e α.toHom)).top)
    (congrArg Arrow.left (P.inverseCarrier H V U (P.originalCoalgebra H V U K e a))).symm
    (congrArg Arrow.left (P.inverseCarrier H V U (P.originalCoalgebra H V U K e a'))).symm).2
  exact ((P.hMap_self_heq H V U _).trans
    (P.inverse_map_top_heq H V U (untransportHom e α.toHom))).symm

/-- The normalized composite cell has the required right boundary. -/
theorem normalizedCompositeHom_f_right {X Y Z X' Y' Z' : C}
    {f : Edge H X Y} {g : Edge H Y Z} {f' : Edge H X' Y'} {g' : Edge H Y' Z'}
    {p : Edge H X X'} {q : Edge H Y Y'} {r : Edge H Z Z'}
    (wf : Hcomp H p f' = Hcomp H f q) (wg : Hcomp H q g' = Hcomp H g r)
    {a : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ f)}
    {b : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ g)}
    {a' : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ f')}
    {b' : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ g')}
    (α : FactorizationComonad.Cell a a' (@Arrow.homMk C H _ _ p q wf))
    (β : FactorizationComonad.Cell b b' (@Arrow.homMk C H _ _ q r wg)) :
    (P.normalizedCompositeHom H V U K e wf wg α β).f.right = r := by
  let _ : Category.{v} C := H
  change ((P.originalCompositeIso H V U K e a b).inv.f ≫
    (totalArrowFunctor (D := D) H V U).map
      (P.structuredCompositeCell H V U K e wf wg α β) ≫
    (P.originalCompositeIso H V U K e a' b').hom.f).right = r
  have hproj : ((P.originalCompositeIso H V U K e a b).inv.f ≫
      (totalArrowFunctor (D := D) H V U).map
        (P.structuredCompositeCell H V U K e wf wg α β) ≫
      (P.originalCompositeIso H V U K e a' b').hom.f).right =
      (P.originalCompositeIso H V U K e a b).inv.f.right ≫
        U.hMap (P.structuredCompositeCell H V U K e wf wg α β).bottom ≫
        (P.originalCompositeIso H V U K e a' b').hom.f.right := rfl
  erw [hproj, originalCompositeIso_inv_right, originalCompositeIso_hom_right,
    structuredCompositeCell_bottom]
  symm
  apply (conj_eqToHom_iff_heq r (U.hMap
    (P.inverse.inverse.map (untransportHom e β.toHom)).bottom)
    (congrArg Arrow.right (P.inverseCarrier H V U (P.originalCoalgebra H V U K e b))).symm
    (congrArg Arrow.right (P.inverseCarrier H V U (P.originalCoalgebra H V U K e b'))).symm).2
  exact ((P.hMap_self_heq H V U _).trans
    (P.inverse_map_bottom_heq H V U (untransportHom e β.toHom))).symm

/-- The binary normalized source-cell operation required by Proposition 4. -/
theorem normalizedCompositeCell {X Y Z X' Y' Z' : C}
    {f : Edge H X Y} {g : Edge H Y Z} {f' : Edge H X' Y'} {g' : Edge H Y' Z'}
    {p : Edge H X X'} {q : Edge H Y Y'} {r : Edge H Z Z'}
    (wf : Hcomp H p f' = Hcomp H f q) (wg : Hcomp H q g' = Hcomp H g r)
    {a : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ f)}
    {b : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ g)}
    {a' : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ f')}
    {b' : ExactArrowCoalgebra H G K (@Arrow.mk C H _ _ g')}
    (α : FactorizationComonad.Cell a a' (@Arrow.homMk C H _ _ p q wf))
    (β : FactorizationComonad.Cell b b' (@Arrow.homMk C H _ _ q r wg)) :
    FactorizationComonad.Cell (P.normalizedComposite H V U K e a b)
      (P.normalizedComposite H V U K e a' b')
      (FactorizationComonad.Cell.verticalCompositeSquare (wα := wf.symm) (wβ := wg.symm)) where
  h := by
    have h := (P.normalizedCompositeHom H V U K e wf wg α β).h
    have hs : (P.normalizedCompositeHom H V U K e wf wg α β).f =
        FactorizationComonad.Cell.verticalCompositeSquare (wα := wf.symm) (wβ := wg.symm) := by
      apply Arrow.hom_ext
      · exact P.normalizedCompositeHom_f_left H V U K e wf wg α β
      · exact P.normalizedCompositeHom_f_right H V U K e wf wg α β
    rw [hs] at h
    exact h

end ComonadicPresentation
end CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition
