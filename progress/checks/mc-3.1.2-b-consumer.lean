/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Localization.HomotopyColimitInvariance
public import Mathlib.CategoryTheory.Limits.Unit
public import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory

-- Unfold the universal property only for the elementary `Discrete PUnit` witness below.
import all TauCeti.CategoryTheory.Localization.HomotopyColimits

/-!
# Using invariance and uniqueness of homotopy-colimit cocones

The general consumer below transports two exhibited homotopy-colimit cocones along one actual
levelwise weak equivalence and constructs the compatible comparison isomorphism for the transported
cocones. It also exposes point-extension invariance. The final section instantiates every input on
`Discrete PUnit`, including two separately constructed cocones and a non-definitionally-equal pair
of diagrams.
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

/-- Transport an exhibited homotopy colimit along a levelwise weak equivalence. -/
lemma transportedIsHomotopyColimitCocone {F G : J ⥤ C} (τ : F ⟶ G)
    (hτ : W.functorCategory J τ) (c : Cocone G) (h : IsHomotopyColimitCocone W L LJ c) :
    IsHomotopyColimitCocone W L LJ ((Cocone.precompose τ).obj c) :=
  (isHomotopyColimitCocone_precompose_iff W L LJ τ hτ c).mpr h

/-- Extend an exhibited homotopy colimit by a weak equivalence out of its point. -/
lemma extendedIsHomotopyColimitCocone {F : J ⥤ C} (c : Cocone F) {X : C}
    (f : c.pt ⟶ X) (hf : W f) (h : IsHomotopyColimitCocone W L LJ c) :
    IsHomotopyColimitCocone W L LJ (c.extend f) :=
  (isHomotopyColimitCocone_extend_iff W L LJ c f hf).mpr h

/-- Compare two exhibited homotopy colimits after an actual levelwise-weak-equivalence transport. -/
def precomposedComparisonIso {F G : J ⥤ C} (τ : F ⟶ G) (hτ : W.functorCategory J τ)
    (c c' : Cocone G) (h : IsHomotopyColimitCocone W L LJ c)
    (h' : IsHomotopyColimitCocone W L LJ c') : L.obj c.pt ≅ L.obj c'.pt :=
  homotopyColimitIso (c := (Cocone.precompose τ).obj c)
    (c' := (Cocone.precompose τ).obj c') W L LJ
    (transportedIsHomotopyColimitCocone W L LJ τ hτ c h)
    (transportedIsHomotopyColimitCocone W L LJ τ hτ c' h')

/-- The comparison of the transported cocones has the required forward compatibility. -/
lemma precomposedComparisonIso_hom_spec {F G : J ⥤ C} (τ : F ⟶ G)
    (hτ : W.functorCategory J τ) (c c' : Cocone G) (h : IsHomotopyColimitCocone W L LJ c)
    (h' : IsHomotopyColimitCocone W L LJ c') :
    homotopyColimitCoconeι W L LJ ((Cocone.precompose τ).obj c) ≫
        (homotopyConst W L LJ).map (precomposedComparisonIso W L LJ τ hτ c c' h h').hom =
      homotopyColimitCoconeι W L LJ ((Cocone.precompose τ).obj c') :=
  homotopyColimitIso_hom_spec W L LJ
    (transportedIsHomotopyColimitCocone W L LJ τ hτ c h)
    (transportedIsHomotopyColimitCocone W L LJ τ hτ c' h')

/-- Identity localization of diagrams over `Discrete PUnit`, after identifying objectwise
isomorphisms with natural isomorphisms. -/
instance discretePUnitDiagramLocalization :
    (𝟭 (Discrete PUnit ⥤ Discrete PUnit)).IsLocalization
      ((MorphismProperty.isomorphisms (Discrete PUnit)).functorCategory (Discrete PUnit)) := by
  rw [MorphismProperty.functorCategory_isomorphisms]
  infer_instance

/-- Every cocone in `Discrete PUnit` exhibits a homotopy colimit for identity localizations. -/
lemma discretePUnit_isHomotopyColimitCocone {F : Discrete PUnit ⥤ Discrete PUnit}
    (c : Cocone F) :
    IsHomotopyColimitCocone (MorphismProperty.isomorphisms (Discrete PUnit))
      (𝟭 _) (𝟭 _) c := by
  intro Y
  constructor
  · intro f g _
    exact Subsingleton.elim _ _
  · intro τ
    refine ⟨eqToHom (Subsingleton.elim _ _), ?_⟩
    ext j
    exact Subsingleton.elim _ _

/-- A non-definitionally-constant source diagram for the concrete transport witness. -/
def discretePUnitSource : Discrete PUnit ⥤ Discrete PUnit := 𝟭 _

/-- A constant target diagram for the concrete transport witness. -/
def discretePUnitTarget : Discrete PUnit ⥤ Discrete PUnit := Functor.star _

/-- A levelwise isomorphism between the two concrete diagrams. -/
def discretePUnitDiagramMap : discretePUnitSource ⟶ discretePUnitTarget :=
  (Functor.punitExt _ _).hom

/-- The concrete diagram map is an objectwise weak equivalence. -/
lemma discretePUnitDiagramMap_isWeakEquivalence :
    (MorphismProperty.isomorphisms (Discrete PUnit)).functorCategory (Discrete PUnit)
      discretePUnitDiagramMap := by
  rw [MorphismProperty.functorCategory_isomorphisms]
  exact (MorphismProperty.isomorphisms.iff _).mpr (NatIso.isIso_of_isIso_app _)

/-- The first of two concrete cocones on the target diagram. -/
def discretePUnitCocone : Cocone discretePUnitTarget := punitCocone

/-- A second concrete cocone, obtained by a weak equivalence out of the first cocone's point. -/
def discretePUnitExtendedCocone : Cocone discretePUnitTarget :=
  discretePUnitCocone.extend (𝟙 _)

/-- The first concrete cocone exhibits a homotopy colimit. -/
lemma discretePUnitCocone_isHomotopyColimit :
    IsHomotopyColimitCocone (MorphismProperty.isomorphisms (Discrete PUnit))
      (𝟭 _) (𝟭 _) discretePUnitCocone :=
  discretePUnit_isHomotopyColimitCocone _

/-- The second concrete cocone also exhibits a homotopy colimit, by point-extension invariance. -/
lemma discretePUnitExtendedCocone_isHomotopyColimit :
    IsHomotopyColimitCocone (MorphismProperty.isomorphisms (Discrete PUnit))
      (𝟭 _) (𝟭 _) discretePUnitExtendedCocone := by
  apply extendedIsHomotopyColimitCocone _ _ _ _ (𝟙 _) _ discretePUnitCocone_isHomotopyColimit
  exact (MorphismProperty.isomorphisms.iff _).mpr inferInstance

/-- The compatible comparison for the two concrete cocones after levelwise transport. -/
def discretePUnitComparisonIso :
    (𝟭 (Discrete PUnit)).obj discretePUnitCocone.pt ≅
      (𝟭 (Discrete PUnit)).obj discretePUnitExtendedCocone.pt :=
  precomposedComparisonIso _ _ _ discretePUnitDiagramMap
    discretePUnitDiagramMap_isWeakEquivalence _ _
    discretePUnitCocone_isHomotopyColimit discretePUnitExtendedCocone_isHomotopyColimit

/-- Concrete compatibility after transporting both exhibited cocones. -/
lemma discretePUnitComparisonIso_hom_spec :
    homotopyColimitCoconeι (MorphismProperty.isomorphisms (Discrete PUnit))
        (𝟭 _) (𝟭 _) ((Cocone.precompose discretePUnitDiagramMap).obj discretePUnitCocone) ≫
      (homotopyConst (MorphismProperty.isomorphisms (Discrete PUnit)) (𝟭 _) (𝟭 _)).map
        discretePUnitComparisonIso.hom =
    homotopyColimitCoconeι (MorphismProperty.isomorphisms (Discrete PUnit))
      (𝟭 _) (𝟭 _)
      ((Cocone.precompose discretePUnitDiagramMap).obj discretePUnitExtendedCocone) :=
  precomposedComparisonIso_hom_spec _ _ _ discretePUnitDiagramMap
    discretePUnitDiagramMap_isWeakEquivalence _ _
    discretePUnitCocone_isHomotopyColimit discretePUnitExtendedCocone_isHomotopyColimit

end CategoryTheory.Localization.HomotopyColimitInvarianceConsumer
