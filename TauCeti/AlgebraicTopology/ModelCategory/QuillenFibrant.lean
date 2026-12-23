/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Quillen
public import TauCeti.AlgebraicTopology.ModelCategory.Localization

/-!
# Quillen adjunctions detected on fibrant objects

A cofibration is a weak equivalence when it has the left lifting property against every
fibration whose source and target are fibrant. Consequently, an adjunction between model
categories is Quillen exactly when its left adjoint preserves cofibrations and its right adjoint
preserves fibrations between fibrant objects.

## References

* A. Joyal and M. Tierney, *Quasi-categories vs Segal spaces*, Lemma 7.14 and Proposition 7.15.
-/

public section

open CategoryTheory MorphismProperty

universe v v' u u'

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C]

private lemma isIso_middle_of_isIso_composites {W X Y Z : C}
    (u : W ⟶ X) (d : X ⟶ Y) (p : Y ⟶ Z)
    (hud : IsIso (u ≫ d)) (hdp : IsIso (d ≫ p)) : IsIso d := by
  let _ := hud
  let _ := hdp
  let _ : IsSplitMono d := IsSplitMono.mk'
    { retraction := p ≫ inv (d ≫ p)
      id := by rw [← Category.assoc, IsIso.hom_inv_id] }
  let _ : IsSplitEpi d := IsSplitEpi.mk'
    { section_ := inv (u ≫ d) ≫ u
      id := by rw [Category.assoc, IsIso.inv_hom_id] }
  exact isIso_of_mono_of_isSplitEpi d

variable [ModelCategory C]

/-- A cofibration is a weak equivalence if it lifts against every fibration between fibrant
objects. The converse lifting property already holds without fibrancy hypotheses. -/
theorem weakEquivalence_of_cofibration_of_hasLiftingProperty_fibrant
    {A B : C} (u : A ⟶ B) [Cofibration u]
    (hu : ∀ ⦃X Y : C⦄ (p : X ⟶ Y) [IsFibrant X] [IsFibrant Y] [Fibration p],
      HasLiftingProperty u p) : WeakEquivalence u := by
  let j := FibrantObject.HoCat.iResolutionObj B
  let h := factorizationData (trivialCofibrations C) (fibrations C) (u ≫ j)
  let _ : Cofibration h.i := ⟨h.hi.1⟩
  let _ : WeakEquivalence h.i := ⟨h.hi.2⟩
  let _ : Fibration h.p := ⟨h.hp⟩
  let _ : IsFibrant h.Z := isFibrant_of_fibration h.p
  let sq : CommSq h.i u h.p j := ⟨h.fac⟩
  let _ : HasLiftingProperty u h.p := hu h.p
  let L := (weakEquivalences C).Q
  have hi : IsIso (L.map h.i) := (weakEquivalence_iff_isIso_map L h.i).1 inferInstance
  have hj : IsIso (L.map j) := (weakEquivalence_iff_isIso_map L j).1 inferInstance
  have hdi : IsIso (L.map u ≫ L.map sq.lift) := by
    rw [← L.map_comp, sq.fac_left]
    exact hi
  have hdp : IsIso (L.map sq.lift ≫ L.map h.p) := by
    rw [← L.map_comp, sq.fac_right]
    exact hj
  have hd := isIso_middle_of_isIso_composites (L.map u) (L.map sq.lift) (L.map h.p) hdi hdp
  have hu' : IsIso (L.map u) := by
    let _ := hd
    let _ := hdi
    exact IsIso.of_isIso_comp_right (L.map u) (L.map sq.lift)
  exact (weakEquivalence_iff_isIso_map L u).2 hu'

end HomotopicalAlgebra

namespace CategoryTheory.Adjunction

open HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {D : Type u'} [Category.{v'} D] [ModelCategory D]
  {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

include adj

/-- If `F` preserves cofibrations and `G` preserves fibrations between fibrant objects, then
`F` is left Quillen. -/
theorem isLeftQuillen_of_cofibrations_le_and_map_fibration_of_isFibrant
    (hc : cofibrations C ≤ (cofibrations D).inverseImage F)
    (hf : ∀ ⦃X Y : D⦄ (p : X ⟶ Y), IsFibrant X → IsFibrant Y →
      Fibration p → Fibration (G.map p)) : IsLeftQuillen F := by
  refine IsLeftQuillen.of F ?_ ?_
  · intro A B u hu
    exact hc _ hu
  intro A B u hu
  have hcof : cofibrations D (F.map u) :=
    (MorphismProperty.inverseImage_iff _ _ _).1 (hc _ hu.1)
  let _ : Cofibration (F.map u) := (cofibration_iff _).2 hcof
  refine ⟨hcof, (weakEquivalence_iff _).1 ?_⟩
  apply weakEquivalence_of_cofibration_of_hasLiftingProperty_fibrant
  intro X Y p _ _ _
  apply (adj.hasLiftingProperty_iff u p).2
  apply hasLiftingProperty_of_wfs (W₁ := trivialCofibrations C) (W₂ := fibrations C) _ _ hu
  exact (fibration_iff (G.map p)).1 (hf p inferInstance inferInstance inferInstance)

/-- An adjunction between model categories is Quillen exactly when its left adjoint preserves
cofibrations and its right adjoint preserves fibrations whose source and target are fibrant. -/
theorem isQuillen_iff_cofibrations_le_and_map_fibration_of_isFibrant : adj.IsQuillen ↔
    cofibrations C ≤ (cofibrations D).inverseImage F ∧
      ∀ ⦃X Y : D⦄ (p : X ⟶ Y), IsFibrant X → IsFibrant Y →
        Fibration p → Fibration (G.map p) := by
  constructor
  · intro h
    let _ : adj.IsQuillen := h
    let _ : IsRightQuillen G := adj.isRightQuillen
    refine ⟨adj.isLeftQuillen.cofibrations_le, ?_⟩
    intro X Y p _hX _hY hp
    let _ : Fibration p := hp
    infer_instance
  · rintro ⟨hc, hf⟩
    exact adj.isQuillen_iff_isLeftQuillen.2
      (adj.isLeftQuillen_of_cofibrations_le_and_map_fibration_of_isFibrant hc hf)

end CategoryTheory.Adjunction
