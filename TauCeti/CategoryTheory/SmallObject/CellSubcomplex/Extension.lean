/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.SmallObject.CellSubcomplex.Filtered
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Assoc
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Base extension of selected-cell subdiagrams

Pushout associativity transports an attachment through a change of its initial stage.
-/

public section

namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram

open CategoryTheory Limits

universe w v u

variable {C : Type u} [Category.{v} C]

/-- Base change of a pushout attachment along a map from the initial stage. -/
lemma IsPushout.baseChange {A B X Y Z T : C} [HasPushouts C] (p : A ⟶ B) (a : A ⟶ X)
    (step : X ⟶ Y) (b : B ⟶ Y) (bot : Z ⟶ X) (g : Z ⟶ T)
    (bot' : Z ⟶ Y) (hbot : bot ≫ step = bot') (sq : IsPushout a p step b) :
    IsPushout (a ≫ pushout.inl bot g) p
      (pushout.desc (step ≫ pushout.inl bot' g) (pushout.inr bot' g) (by
        rw [← hbot]
        simpa only [Category.assoc] using
          (pushout.condition : (bot ≫ step) ≫ pushout.inl (bot ≫ step) g =
            g ≫ pushout.inr (bot ≫ step) g))) (b ≫ pushout.inl bot' g) := by
  subst bot' 
  let eY : Y ≅ pushout p a := sq.isoPushout ≪≫ (pushoutSymmetry p a).symm
  have hb : b ≫ eY.hom = pushout.inl p a := by simp [eY]
  have hs : step ≫ eY.hom = pushout.inr p a := by simp [eY]
  have _hb' : pushout.inl p a ≫ eY.inv = b := by simp [← hb]
  have hs' : pushout.inr p a ≫ eY.inv = step := by simp [← hs]
  let e : pushout (bot ≫ pushout.inr p a) g ≅ pushout (bot ≫ step) g :=
    asIso (pushout.map _ _ _ _ eY.inv (𝟙 T) (𝟙 Z) (by simp [Category.assoc, hs']) (by simp))
  have hc : IsPushout p (a ≫ pushout.inl bot g)
      (pushout.inl p a ≫ pushout.inl (bot ≫ pushout.inr p a) g)
      (pushout.desc (pushout.inr p a ≫ pushout.inl (bot ≫ pushout.inr p a) g)
        (pushout.inr (bot ≫ pushout.inr p a) g) (by
          simpa only [Category.assoc] using
            (pushout.condition : (bot ≫ pushout.inr p a) ≫
              pushout.inl (bot ≫ pushout.inr p a) g =
                g ≫ pushout.inr (bot ≫ pushout.inr p a) g))) := by
    exact IsPushout.of_iso_pushout (by
      constructor
      simp only [Category.assoc, pushout.inl_desc]
      simp only [← Category.assoc, pushout.condition]) (pushoutAssoc p a bot g)
      (by cat_disch) (by cat_disch)
  apply hc.flip.of_iso (Iso.refl A) (Iso.refl _) (Iso.refl B) e
  all_goals cat_disch



end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram
