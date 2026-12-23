/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Localization.HomotopyColimits
public import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory

/-!
# Using invariance and uniqueness of homotopy-colimit cocones

The main consumer transports an exhibited homotopy colimit along a levelwise weak equivalence and
compares it with a second exhibited homotopy colimit of the new diagram. A terminal-category
example shows that all the hypotheses, including both exhibited cocones, are inhabited.
-/

public section

noncomputable section

namespace CategoryTheory.Localization.HomotopyColimitInvarianceConsumer

open CategoryTheory Category Limits

universe vJ uJ vC uC vD uD vDJ uDJ

variable {J : Type uJ} [SmallCategory J]
variable {C : Type uC} [Category.{vC} C] (W : MorphismProperty C)
variable {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]
variable (L : C ⥤ D) [L.IsLocalization W]
variable (LJ : (J ⥤ C) ⥤ DJ) [LJ.IsLocalization (W.functorCategory J)]

/-- Compare a levelwise transport of one homotopy colimit with another exhibited homotopy
colimit. -/
def precomposedComparisonIso {F G : J ⥤ C} (τ : G ⟶ F) (hτ : ∀ j, W (τ.app j))
    (c : Cocone F) (h : IsHomotopyColimitCocone W L LJ c)
    (d : Cocone G) (hd : IsHomotopyColimitCocone W L LJ d) :
    L.obj c.pt ≅ L.obj d.pt :=
  IsHomotopyColimitCocone.comparisonIso W L LJ
    ((isHomotopyColimitCocone_precompose_iff W L LJ τ hτ c).2 h) hd

/-- The comparison of a levelwise transport with a second cocone respects the localized legs. -/
lemma precomposedComparisonIso_hom_comp_coconeι {F G : J ⥤ C} (τ : G ⟶ F)
    (hτ : ∀ j, W (τ.app j)) (c : Cocone F)
    (h : IsHomotopyColimitCocone W L LJ c) (d : Cocone G)
    (hd : IsHomotopyColimitCocone W L LJ d) :
    homotopyColimitCoconeι W L LJ ((Cocone.precompose τ).obj c) ≫
        (homotopyConst W L LJ).map (precomposedComparisonIso W L LJ τ hτ c h d hd).hom =
      homotopyColimitCoconeι W L LJ d :=
  IsHomotopyColimitCocone.comparisonIso_hom_comp_coconeι W L LJ _ _

/-- Extend an exhibited homotopy colimit by a weak equivalence and induce a map from its
new point. -/
def extendedDesc {F : J ⥤ C} (c : Cocone F) {X : C} (w : c.pt ⟶ X) (hw : W w)
    (h : IsHomotopyColimitCocone W L LJ c) {Y : D}
    (τ : LJ.obj F ⟶ (homotopyConst W L LJ).obj Y) : L.obj X ⟶ Y :=
  IsHomotopyColimitCocone.desc W L LJ
    ((isHomotopyColimitCocone_extend_iff W L LJ c w hw).2 h) τ

/-- The induced map from an extended homotopy-colimit point has the prescribed cocone image. -/
lemma extendedDesc_spec {F : J ⥤ C} (c : Cocone F) {X : C} (w : c.pt ⟶ X) (hw : W w)
    (h : IsHomotopyColimitCocone W L LJ c) {Y : D}
    (τ : LJ.obj F ⟶ (homotopyConst W L LJ).obj Y) :
    homotopyColimitMap W L LJ (c.extend w) (extendedDesc W L LJ c w hw h τ) = τ :=
  IsHomotopyColimitCocone.desc_spec W L LJ _ _

namespace DiscretePUnit

local instance {F G : Discrete PUnit ⥤ Discrete PUnit} : Subsingleton (F ⟶ G) where
  allEq _ _ := by
    ext j
    exact Subsingleton.elim _ _

local instance : (𝟭 (Discrete PUnit ⥤ Discrete PUnit)).IsLocalization
    ((MorphismProperty.isomorphisms (Discrete PUnit)).functorCategory (Discrete PUnit)) := by
  rw [MorphismProperty.functorCategory_isomorphisms]
  infer_instance

/-- Every cocone in the terminal category exhibits a homotopy colimit for identity localizations. -/
lemma isHomotopyColimitCocone {F : Discrete PUnit ⥤ Discrete PUnit} (c : Cocone F) :
    IsHomotopyColimitCocone (MorphismProperty.isomorphisms (Discrete PUnit))
      (𝟭 (Discrete PUnit)) (𝟭 (Discrete PUnit ⥤ Discrete PUnit)) c := by
  apply IsHomotopyColimitCocone.of_bijective
  intro Y
  constructor
  · intro f g _
    exact Subsingleton.elim _ _
  · intro τ
    let f : (𝟭 (Discrete PUnit)).obj c.pt ⟶ Y :=
      Discrete.eqToHom (Subsingleton.elim _ _)
    exact ⟨f, Subsingleton.elim _ _⟩

/-- The constant diagram at the unique object of the terminal category. -/
def diagram : Discrete PUnit ⥤ Discrete PUnit := 𝟭 _

/-- A first explicit cocone over the terminal-category diagram. -/
def firstCocone : Cocone diagram where
  pt := Discrete.mk PUnit.unit
  ι := 𝟙 diagram

/-- A second explicit cocone over the terminal-category diagram. -/
def secondCocone : Cocone diagram where
  pt := Discrete.mk PUnit.unit
  ι := { app := fun _ ↦ 𝟙 _ }

/-- A concrete comparison using levelwise transport and two exhibited homotopy-colimit cocones. -/
def concreteComparisonIso :
    (𝟭 (Discrete PUnit)).obj firstCocone.pt ≅ (𝟭 (Discrete PUnit)).obj secondCocone.pt :=
  precomposedComparisonIso (MorphismProperty.isomorphisms (Discrete PUnit))
    (𝟭 (Discrete PUnit)) (𝟭 (Discrete PUnit ⥤ Discrete PUnit)) (𝟙 diagram)
    (fun _ ↦ by change IsIso (𝟙 _); infer_instance) firstCocone
    (isHomotopyColimitCocone firstCocone) secondCocone (isHomotopyColimitCocone secondCocone)

end DiscretePUnit

end CategoryTheory.Localization.HomotopyColimitInvarianceConsumer
