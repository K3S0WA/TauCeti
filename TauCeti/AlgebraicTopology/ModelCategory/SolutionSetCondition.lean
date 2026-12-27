/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.IsSmall
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.Retract
public import Mathlib.CategoryTheory.Limits.Comma
public import Mathlib.CategoryTheory.Presentable.SolutionSetCondition
public import TauCeti.CategoryTheory.ObjectProperty.FilteredGeneration
public import TauCeti.CategoryTheory.MorphismProperty.FilteredColimits

import TauCeti.CategoryTheory.Limits.Retraction

/-!
# The solution-set condition for a class of morphisms

`SolutionSetConditionAt W I` says that, for each map `i` of `I`, there is a small subset `W₀`
of `W` through which every commutative square from `i` to a map of `W` factors. This is Beke's
solution-set condition for classes of maps, not `CategoryTheory.SolutionSetCondition` for a
functor.

Accessible, accessibly embedded classes satisfy this condition at every class `I`, by applying
Mathlib's solution-set condition for accessible functors to the inclusion of the full
subcategory of arrows whose underlying map belongs to `W`.

## References

* T. Beke, *Sheafifiable homotopy model categories*, 2000, Definition 1.5 and Proposition 1.15.
-/

public section

namespace CategoryTheory.MorphismProperty

universe w v u vE uE

variable {C : Type u} [Category.{v} C]

/-- For each map `i` of `I`, there is a small subset `W₀` of `W` through which every commutative
square from `i` to a map of `W` factors. -/
def SolutionSetConditionAt (W I : MorphismProperty C) : Prop :=
  ∀ ⦃A B : C⦄ (i : A ⟶ B), I i →
    ∃ W₀ : MorphismProperty C, W₀.IsSmall.{w} ∧ W₀ ≤ W ∧
    ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f →
      ∀ sq : CategoryTheory.Arrow.mk i ⟶ CategoryTheory.Arrow.mk f,
        ∃ (X' Y' : C) (f' : X' ⟶ Y') (_ : W₀ f')
          (a : CategoryTheory.Arrow.mk i ⟶ CategoryTheory.Arrow.mk f')
          (b : CategoryTheory.Arrow.mk f' ⟶ CategoryTheory.Arrow.mk f), a ≫ b = sq

namespace SolutionSetConditionAt

variable {W I I' : MorphismProperty C}

/-- Introduce a solution-set condition from its defining per-source factorization property. -/
lemma of (h : ∀ ⦃A B : C⦄ (i : A ⟶ B), I i → ∃ W₀ : MorphismProperty C,
    W₀.IsSmall.{w} ∧ W₀ ≤ W ∧ ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f →
      ∀ sq : CategoryTheory.Arrow.mk i ⟶ CategoryTheory.Arrow.mk f,
        ∃ (X' Y' : C) (f' : X' ⟶ Y') (_ : W₀ f')
          (a : CategoryTheory.Arrow.mk i ⟶ CategoryTheory.Arrow.mk f')
          (b : CategoryTheory.Arrow.mk f' ⟶ CategoryTheory.Arrow.mk f), a ≫ b = sq) :
    SolutionSetConditionAt.{w} W I := h

/-- Extract the small solution set attached to one source map, together with its factorization
property. -/
lemma exists_solutionSet (h : SolutionSetConditionAt.{w} W I) {A B : C} (i : A ⟶ B)
    (hi : I i) : ∃ W₀ : MorphismProperty C, W₀.IsSmall.{w} ∧ W₀ ≤ W ∧
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f →
        ∀ sq : CategoryTheory.Arrow.mk i ⟶ CategoryTheory.Arrow.mk f,
          ∃ (X' Y' : C) (f' : X' ⟶ Y') (_ : W₀ f')
            (a : CategoryTheory.Arrow.mk i ⟶ CategoryTheory.Arrow.mk f')
            (b : CategoryTheory.Arrow.mk f' ⟶ CategoryTheory.Arrow.mk f), a ≫ b = sq :=
  h i hi

/-- The solution-set condition is antitone in the class of sources. -/
lemma anti (h : SolutionSetConditionAt.{w} W I) (hI : I' ≤ I) :
    SolutionSetConditionAt.{w} W I' := by
  intro A B i hi
  obtain ⟨W₀, hsmall, hle, hfac⟩ := h.exists_solutionSet i (hI _ hi)
  exact ⟨W₀, hsmall, hle, hfac⟩

end SolutionSetConditionAt

/-- A small class of maps satisfies the solution-set condition at every class `I`, with the class
itself as each solution set. -/
theorem solutionSetConditionAt_of_isSmall (W I : MorphismProperty C) [W.IsSmall.{w}] :
    SolutionSetConditionAt.{w} W I := by
  intro A B i _
  refine ⟨W, inferInstance, le_refl _, ?_⟩
  intro X Y f hf sq
  exact ⟨X, Y, f, hf, sq, 𝟙 _, Category.comp_id _⟩

/-- An accessible functor whose strict object image is `W` gives the solution-set condition for
`W` at every class `I`. The two hypotheses say that every image lies in `W` and every arrow of `W`
is equal to an image, so no additional accessibility or smallness assumption on `W` is needed. -/
theorem solutionSetConditionAt_of_isAccessible_image {E : Type uE} [Category.{vE} E]
    (P : E ⥤ Arrow C) (W I : MorphismProperty C)
    [IsAccessibleCategory.{w} E] [IsAccessibleCategory.{w} (Arrow C)] [P.IsAccessible.{w}]
    (hmem : ∀ e, W (P.obj e).hom)
    (hsurj : ∀ f : Arrow C, W f.hom → ∃ e, P.obj e = f) :
    SolutionSetConditionAt.{w} W I := by
  intro A B i _
  obtain ⟨ι, X, s, hs⟩ := SolutionSetCondition.of_isCardinalAccessible.{w} P
    (CategoryTheory.Arrow.mk i)
  refine ⟨ofHoms (fun j ↦ (P.obj (X j)).hom), inferInstance,
    (ofHoms_le_iff _ _).2 (fun j ↦ hmem (X j)), ?_⟩
  intro X' Y' f hf sq
  obtain ⟨x, hx⟩ := hsurj (CategoryTheory.Arrow.mk f) hf
  obtain ⟨j, g, h⟩ := hs x (sq ≫ eqToHom hx.symm)
  let f' := (P.obj (X j)).hom
  let hX : P.obj (X j) = CategoryTheory.Arrow.mk f' := (CategoryTheory.Arrow.mk_eq _).symm
  let a := s j ≫ eqToHom hX
  let b := eqToHom hX.symm ≫ P.map g ≫ eqToHom hx
  refine ⟨_, _, f', .mk j, a, b, ?_⟩
  calc
    a ≫ b = s j ≫ P.map g ≫ eqToHom hx := by
      simp only [a, b, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    _ = sq ≫ eqToHom hx.symm ≫ eqToHom hx := by rw [← Category.assoc, h, Category.assoc]
    _ = sq := by simp

/-- An accessible, accessibly embedded class of maps satisfies the solution-set condition at every
class `I`. This is the special case of `solutionSetConditionAt_of_isAccessible_image` for the
inclusion of the full subcategory of arrows whose underlying map belongs to `W`. -/
theorem solutionSetConditionAt_of_isAccessible (W I : MorphismProperty C)
    [IsAccessibleCategory.{w}
      (ObjectProperty.FullSubcategory (fun f : Arrow C ↦ W f.hom))]
    [IsAccessibleCategory.{w} (Arrow C)]
    [(ObjectProperty.ι (fun f : Arrow C ↦ W f.hom)).IsAccessible.{w}] :
    SolutionSetConditionAt.{w} W I := by
  apply solutionSetConditionAt_of_isAccessible_image
    (ObjectProperty.ι (fun f : Arrow C ↦ W f.hom)) W I
  · intro x
    exact x.property
  · intro f hf
    exact ⟨⟨f, hf⟩, rfl⟩

/-- Filtered-colimit closure in the arrow category implies stability under retracts. A retract
is the sequential colimit obtained by iterating the associated split idempotent. -/
theorem isStableUnderRetracts_of_isClosedUnderFilteredColimits (W : MorphismProperty C)
    [W.objectPropertyArrow.IsClosedUnderCardinalFilteredColimits
      (Cardinal.aleph0 : Cardinal.{w})] : W.IsStableUnderRetracts where
  of_retract h hg := by
    let _ : IsSplitEpi h.r := ⟨⟨h.i, h.retract⟩⟩
    let _ : IsCardinalFiltered (ULift.{w} ℕ) (Cardinal.aleph0 : Cardinal.{w}) :=
      (isCardinalFiltered_aleph0_iff _).2 inferInstance
    let _ : W.objectPropertyArrow.IsClosedUnderColimitsOfShape (ULift.{w} ℕ) :=
      ObjectProperty.IsClosedUnderCardinalFilteredColimits.isCardinalClosedUnderColimitsOfShape'
        W.objectPropertyArrow (Cardinal.aleph0 : Cardinal.{w}) (ULift.{w} ℕ)
    have hc := h.r.isColimitOfSequenceOfIsSplitEpi.whiskerEquivalence
      (ULift.orderIso : ULift.{w} ℕ ≃o ℕ).equivalence
    exact W.objectPropertyArrow.prop_of_isColimit hc (fun _ ↦ hg)

/-- Mathlib's morphism-level filtered-colimit stability also implies stability under retracts. -/
theorem isStableUnderRetracts_of_isStableUnderFilteredColimits
    [Limits.HasFilteredColimitsOfSize.{w, w} C] (W : MorphismProperty C)
    [W.IsStableUnderFilteredColimits.{w, w}] : W.IsStableUnderRetracts := by
  let _ : W.objectPropertyArrow.IsClosedUnderCardinalFilteredColimits
      (Cardinal.aleph0 : Cardinal.{w}) :=
    (isClosedUnderCardinalFilteredColimits_objectPropertyArrow_aleph0_iff W).2 inferInstance
  exact isStableUnderRetracts_of_isClosedUnderFilteredColimits W

/-- An ordinary small class of maps can serve as the essentially small generating object property
in `Arrow C`. -/
theorem hasSmallFilteredGenerator_objectPropertyArrow_of_isSmall
    (W W₀ : MorphismProperty C) [W₀.IsSmall.{w}] (h₀ : W₀ ≤ W)
    (hgen : W.objectPropertyArrow ≤ ObjectProperty.ind.{w} W₀.objectPropertyArrow) :
    W.objectPropertyArrow.HasSmallFilteredGenerator.{w} := by
  let _ : ObjectProperty.Small.{w} W₀.objectPropertyArrow :=
    IsSmall.small_toSet (W := W₀)
  unfold ObjectProperty.HasSmallFilteredGenerator
  refine ⟨W₀.objectPropertyArrow, inferInstance, ?_, hgen⟩
  intro f hf
  exact h₀ f.hom hf

/-- Small filtered generation and filtered-colimit closure give the solution-set condition at
every class `I`, without requiring `W` itself to be small. -/
theorem solutionSetConditionAt_of_hasSmallFilteredGenerator [IsLocallyPresentable.{w} C]
    (W I : MorphismProperty C)
    [W.objectPropertyArrow.IsClosedUnderCardinalFilteredColimits
      (Cardinal.aleph0 : Cardinal.{w})]
    (h : W.objectPropertyArrow.HasSmallFilteredGenerator.{w}) :
    SolutionSetConditionAt.{w} W I := by
  let _ : Limits.HasColimitsOfSize.{w, w} (Arrow C) :=
    inferInstanceAs (Limits.HasColimitsOfSize.{w, w} (Comma (𝟭 C) (𝟭 C)))
  let _ : IsAccessibleCategory.{w}
      (ObjectProperty.FullSubcategory (fun f : Arrow C ↦ W f.hom)) :=
    ObjectProperty.isAccessibleCategory_of_hasSmallFilteredGenerator W.objectPropertyArrow h
  let _ : (ObjectProperty.ι (fun f : Arrow C ↦ W f.hom)).IsAccessible.{w} :=
    ObjectProperty.isAccessible_ι_of_isClosedUnderCardinalFilteredColimits_aleph0
      W.objectPropertyArrow
  exact solutionSetConditionAt_of_isAccessible W I

/-- Small filtered generation and Mathlib's morphism-level filtered-colimit stability give the
solution-set condition at every class `I`. -/
theorem solutionSetConditionAt_of_isStableUnderFilteredColimits [IsLocallyPresentable.{w} C]
    (W I : MorphismProperty C) [W.IsStableUnderFilteredColimits.{w, w}]
    (h : W.objectPropertyArrow.HasSmallFilteredGenerator.{w}) :
    SolutionSetConditionAt.{w} W I := by
  let _ : W.objectPropertyArrow.IsClosedUnderCardinalFilteredColimits
      (Cardinal.aleph0 : Cardinal.{w}) :=
    (isClosedUnderCardinalFilteredColimits_objectPropertyArrow_aleph0_iff W).2 inferInstance
  exact solutionSetConditionAt_of_hasSmallFilteredGenerator W I h

/-- A small class of maps generating `W` under filtered colimits in the arrow category gives the
solution-set condition at every class `I`. -/
theorem solutionSetConditionAt_of_isSmall_filteredGeneration [IsLocallyPresentable.{w} C]
    (W I W₀ : MorphismProperty C)
    [W.objectPropertyArrow.IsClosedUnderCardinalFilteredColimits
      (Cardinal.aleph0 : Cardinal.{w})]
    [W₀.IsSmall.{w}] (h₀ : W₀ ≤ W)
    (hgen : W.objectPropertyArrow ≤ ObjectProperty.ind.{w} W₀.objectPropertyArrow) :
    SolutionSetConditionAt.{w} W I :=
  solutionSetConditionAt_of_hasSmallFilteredGenerator W I
    (hasSmallFilteredGenerator_objectPropertyArrow_of_isSmall W W₀ h₀ hgen)

/-- Two identity maps in a discrete two-object category give a concrete small class satisfying the
solution-set condition at the whole class of maps. -/
private theorem discrete_identity_solutionSetCondition : SolutionSetConditionAt.{0}
    (ofHoms (fun x : Fin 2 ↦ 𝟙 (Discrete.mk x))) (⊤ : MorphismProperty (Discrete (Fin 2))) :=
  solutionSetConditionAt_of_isSmall _ _

end CategoryTheory.MorphismProperty
