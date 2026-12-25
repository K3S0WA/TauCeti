/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Projective.WellOrder.Reindex

/-!
# Trivial cofibrations of diagrams on a well-order

A relative trivial cofibration induces a trivial cofibration between colimits over any strict
initial segment. Conversely, for a relative cofibration which is a levelwise weak equivalence,
well-founded induction and two-out-of-three show that every relative-latching presentation is a
trivial cofibration.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty

universe w v u

namespace HomotopicalAlgebra.Projective.WellOrder

variable {J : Type w} [LinearOrder J] [WellFoundedLT J]
  {C : Type u} [Category.{v} C] [ModelCategory C] [HasColimitsOfSize.{w, w} C]

omit [ModelCategory C] in
/-- Relative-latching classes restrict to every strict initial segment. -/
lemma relative_restriction (I : MorphismProperty C) {S T : J ⥤ C} {φ : S ⟶ T}
    (hφ : Relative I φ) (t : J) : Relative I (restrictionMap φ t) := by
  exact relative_whisker_initialSeg I ((Set.principalSegIio t : Set.Iio t <i J) : Set.Iio t ≤i J) hφ

/-- The map between latching objects of a relative trivial cofibration is a trivial
cofibration. -/
lemma trivialCofibration_colimMap_restriction {S T : J ⥤ C} {φ : S ⟶ T}
    (hφ : Relative (trivialCofibrations C) φ) (t : J) :
    trivialCofibrations C (colimMap (restrictionMap φ t)) := by
  exact colimMap_mem_of_relative (trivialCofibrations C) (fibrations C)
    (restrictionMap φ t) (relative_restriction _ hφ t)
    (llp_eq_of_wfs (trivialCofibrations C) (fibrations C)).symm

/-- The map between colimits of a relative cofibration is a cofibration. -/
lemma cofibration_colimMap_of_relative {S T : J ⥤ C} (φ : S ⟶ T)
    (hφ : Relative (cofibrations C) φ) : cofibrations C (colimMap φ) := by
  exact colimMap_mem_of_relative (cofibrations C) (trivialFibrations C) φ hφ
    (llp_eq_of_wfs (cofibrations C) (trivialFibrations C)).symm

/-- A relative trivial cofibration is levelwise a weak equivalence. -/
lemma weakEquivalence_app_of_relative_trivialCofibration {S T : J ⥤ C} {φ : S ⟶ T}
    (hφ : Relative (trivialCofibrations C) φ) (t : J) :
    weakEquivalences C (φ.app t) := by
  obtain ⟨d, hd⟩ := hφ t
  have hL : trivialCofibrations C (colimMap (restrictionMap φ t)) :=
    trivialCofibration_colimMap_restriction hφ t
  have hinl : trivialCofibrations C d.inl :=
    MorphismProperty.of_isPushout d.isPushout hL
  rw [← d.inl_corner]
  exact (weakEquivalences C).comp_mem _ _ hinl.2 hd.2

/-- A relative cofibration which is a levelwise weak equivalence is a relative trivial
cofibration. -/
lemma relative_trivialCofibration_of_relative_of_levelwise {S T : J ⥤ C} {φ : S ⟶ T}
    (hc : Relative (cofibrations C) φ) (hw : (weakEquivalences C).functorCategory J φ) :
    Relative (trivialCofibrations C) φ := by
  intro t
  induction t using WellFoundedLT.induction with
  | ind t ih =>
      obtain ⟨d, hd⟩ := hc t
      have hrel : Relative (trivialCofibrations C) (restrictionMap φ t) := by
        intro k
        obtain ⟨dk, hdk⟩ := ih k.val k.property
        exact ⟨dk.reindexInitialSeg
          ((Set.principalSegIio t : Set.Iio t <i J) : Set.Iio t ≤i J) k, hdk⟩
      have hL : trivialCofibrations C (colimMap (restrictionMap φ t)) :=
        colimMap_mem_of_relative (trivialCofibrations C) (fibrations C)
          (restrictionMap φ t) hrel
          (llp_eq_of_wfs (trivialCofibrations C) (fibrations C)).symm
      have hinl : trivialCofibrations C d.inl :=
        MorphismProperty.of_isPushout d.isPushout hL
      have hcomp : weakEquivalences C (d.inl ≫ d.corner) := by
        rw [d.inl_corner]
        exact hw t
      exact ⟨d, hd, (weakEquivalences C).of_precomp _ _ hinl.2 hcomp⟩

/-- Relative trivial cofibrations are exactly relative cofibrations which are levelwise weak
equivalences. -/
lemma relative_trivialCofibration_iff {S T : J ⥤ C} (φ : S ⟶ T) :
    Relative (trivialCofibrations C) φ ↔
      Relative (cofibrations C) φ ∧ (weakEquivalences C).functorCategory J φ := by
  constructor
  · intro h
    refine ⟨?_, fun t ↦ weakEquivalence_app_of_relative_trivialCofibration h t⟩
    intro t
    obtain ⟨d, hd⟩ := h t
    exact ⟨d, hd.1⟩
  · rintro ⟨hc, hw⟩
    exact relative_trivialCofibration_of_relative_of_levelwise hc hw

end HomotopicalAlgebra.Projective.WellOrder
