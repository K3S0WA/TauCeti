/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Brown
public import TauCeti.AlgebraicTopology.ModelCategory.Quillen

/-!
# Quillen adjunctions detected on fibrant objects

For an adjunction between model categories, preservation of cofibrations by the left adjoint and
preservation of fibrations between fibrant objects by the right adjoint suffice for a Quillen
adjunction. The converse uses fibrant replacement of the target, factorization, and the retract
argument to detect weak equivalences by lifting against fibrations between fibrant objects.

## References

* P. S. Hirschhorn, *Model Categories and Their Localizations*, Proposition 8.5.4.
* A. Joyal and M. Tierney, *Quasi-categories vs Segal spaces*, Proposition 7.15.
-/

public section

open CategoryTheory MorphismProperty
open CategoryTheory.Functor

universe v v' u u'

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]

noncomputable section

/-- A morphism having the left lifting property against every fibration between fibrant objects
is a weak equivalence. -/
lemma weakEquivalence_of_hasLiftingProperty_of_isFibrant {A B : C} (f : A ⟶ B)
    (h : ∀ ⦃X Y : C⦄ (p : X ⟶ Y), IsFibrant X → IsFibrant Y →
      fibrations C p → HasLiftingProperty f p) : WeakEquivalence f := by
  let j := FibrantObject.HoCat.iResolutionObj B
  let d := MorphismProperty.factorizationData (trivialCofibrations C) (fibrations C) (f ≫ j)
  let _ : Fibration d.p := ⟨d.hp⟩
  have hZ : IsFibrant d.Z := isFibrant_of_fibration d.p
  let _ : HasLiftingProperty f d.p := h d.p hZ inferInstance d.hp
  let _ : HasLiftingProperty j d.p :=
    hasLiftingProperty_of_wfs _ _ (mem_trivialCofibrations j) d.hp
  have hg : WeakEquivalence (f ≫ j) := by
    rw [weakEquivalence_iff]
    exact MorphismProperty.of_retract (RetractArrow.ofLeftLiftingProperty d.fac) d.hi.2
  exact (weakEquivalence_postcomp_iff f j).1 hg

end

end HomotopicalAlgebra

namespace CategoryTheory.Adjunction

open HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {D : Type u'} [Category.{v'} D] [ModelCategory D]
  {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

include adj

/-- If the left adjoint preserves cofibrations and the right adjoint preserves fibrations between
fibrant objects, then the right adjoint is right Quillen. -/
lemma isRightQuillen_of_cofibrations_le_and_fibrations_le_of_isFibrant
    (hF : cofibrations C ≤ (cofibrations D).inverseImage F)
    (hG : ∀ ⦃X Y : D⦄ (p : X ⟶ Y), IsFibrant X → IsFibrant Y →
      fibrations D p → fibrations C (G.map p)) : IsRightQuillen G := by
  have hTC : trivialCofibrations C ≤ (trivialCofibrations D).inverseImage F := by
    intro A B i hi
    rw [MorphismProperty.inverseImage_iff]
    have hWi : WeakEquivalence (F.map i) :=
      weakEquivalence_of_hasLiftingProperty_of_isFibrant (F.map i) (by
        intro X Y p hX hY hp
        apply (adj.hasLiftingProperty_iff i p).2
        exact hasLiftingProperty_of_wfs _ _ hi (hG p hX hY hp))
    have hCi : cofibrations D (F.map i) :=
      (MorphismProperty.inverseImage_iff _ _ _).1 (hF _ hi.1)
    exact ⟨hCi, (weakEquivalence_iff _).1 hWi⟩
  exact ⟨
    (adj.trivialCofibrations_le_inverseImage_iff_fibrations_le_inverseImage).1 hTC,
    (adj.cofibrations_le_inverseImage_iff_trivialFibrations_le_inverseImage).1 hF⟩

/-- An adjunction between model categories is Quillen exactly when its left adjoint preserves
cofibrations and its right adjoint preserves fibrations between fibrant objects. -/
theorem isQuillen_iff_cofibrations_le_and_fibrations_le_of_isFibrant : adj.IsQuillen ↔
    cofibrations C ≤ (cofibrations D).inverseImage F ∧
      ∀ ⦃X Y : D⦄ (p : X ⟶ Y), IsFibrant X → IsFibrant Y →
        fibrations D p → fibrations C (G.map p) := by
  constructor
  · intro h
    obtain ⟨hF, hG⟩ := (adj.isQuillen_iff_cofibrations_le_and_fibrations_le).1 h
    refine ⟨hF, ?_⟩
    intro X Y p _ _ hp
    exact (MorphismProperty.inverseImage_iff _ _ _).1 (hG p hp)
  · rintro ⟨hF, hG⟩
    exact (adj.isQuillen_iff_isRightQuillen).2
      (adj.isRightQuillen_of_cofibrations_le_and_fibrations_le_of_isFibrant hF hG)

end CategoryTheory.Adjunction
