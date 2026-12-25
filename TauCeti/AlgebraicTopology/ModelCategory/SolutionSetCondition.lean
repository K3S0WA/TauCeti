/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.IsSmall
public import Mathlib.CategoryTheory.ObjectProperty.Small
public import Mathlib.CategoryTheory.Presentable.SolutionSetCondition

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

universe w v u

variable {C : Type u} [Category.{v} C]

/-- For each map `i` of `I`, there is a small subset `W₀` of `W` through which every commutative
square from `i` to a map of `W` factors. -/
def SolutionSetConditionAt (W I : MorphismProperty C) : Prop :=
  ∀ ⦃A B : C⦄ (i : A ⟶ B), I i → ∃ W₀ : MorphismProperty C, W₀.IsSmall.{w} ∧ W₀ ≤ W ∧
    ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f →
      ∀ sq : Arrow.mk i ⟶ Arrow.mk f,
        ∃ (X' Y' : C) (f' : X' ⟶ Y') (_ : W₀ f')
          (a : Arrow.mk i ⟶ Arrow.mk f')
          (b : Arrow.mk f' ⟶ Arrow.mk f), a ≫ b = sq

namespace SolutionSetConditionAt

variable {W I I' : MorphismProperty C}

/-- Introduce a solution-set condition from its defining per-source factorization property. -/
lemma of (h : ∀ ⦃A B : C⦄ (i : A ⟶ B), I i → ∃ W₀ : MorphismProperty C,
    W₀.IsSmall.{w} ∧ W₀ ≤ W ∧ ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f →
      ∀ sq : Arrow.mk i ⟶ Arrow.mk f,
        ∃ (X' Y' : C) (f' : X' ⟶ Y') (_ : W₀ f')
          (a : Arrow.mk i ⟶ Arrow.mk f')
          (b : Arrow.mk f' ⟶ Arrow.mk f), a ≫ b = sq) :
    SolutionSetConditionAt.{w} W I := h

/-- Extract the small solution set attached to one source map, together with its factorization
property. -/
lemma exists_solutionSet (h : SolutionSetConditionAt.{w} W I) {A B : C} (i : A ⟶ B)
    (hi : I i) : ∃ W₀ : MorphismProperty C, W₀.IsSmall.{w} ∧ W₀ ≤ W ∧
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f →
        ∀ sq : Arrow.mk i ⟶ Arrow.mk f,
          ∃ (X' Y' : C) (f' : X' ⟶ Y') (_ : W₀ f')
            (a : Arrow.mk i ⟶ Arrow.mk f')
            (b : Arrow.mk f' ⟶ Arrow.mk f), a ≫ b = sq :=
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

/-- If every map in `W` is a `κ`-filtered colimit of `κ`-presentable arrows in `W`, and every
arrow of `I` is `κ`-presentable, then `W` satisfies the solution-set condition at `I`. -/
theorem solutionSetConditionAt_of_exists_filtered_colimitPresentation
    (W I : MorphismProperty C) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory C κ]
    [∀ i : I.toSet, IsCardinalPresentable i.val κ]
    (hW : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f →
      ∃ (J : Type w) (_ : SmallCategory J) (_ : IsCardinalFiltered J κ)
        (p : Limits.ColimitPresentation J (Arrow.mk f)),
        ∀ j, W (p.diag.obj j).hom ∧ IsCardinalPresentable (p.diag.obj j) κ) :
    SolutionSetConditionAt.{w} W I := by
  intro A B i hi
  let P : ObjectProperty (Arrow C) := fun a ↦ W a.hom ∧ IsCardinalPresentable a κ
  have hP : ObjectProperty.EssentiallySmall.{w} P :=
    ObjectProperty.EssentiallySmall.of_le (fun _ ha ↦ ha.2)
  obtain ⟨Q, hQ, hQP, hPQ⟩ := hP.exists_small_le
  let W₀ : MorphismProperty C := ofHoms (fun a : Subtype Q ↦ a.val.hom)
  refine ⟨W₀, inferInstance, ?_, ?_⟩
  · rintro _ _ _ ⟨a⟩
    exact (hQP _ a.property).1
  · intro X Y f hf sq
    obtain ⟨J, _, _, p, hp⟩ := hW f hf
    let _ : IsCardinalPresentable (Arrow.mk i) κ :=
      inferInstanceAs (IsCardinalPresentable (⟨Arrow.mk i, hi⟩ : I.toSet).val κ)
    obtain ⟨j, a, ha⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ p.isColimit sq
    obtain ⟨b, hb, ⟨e⟩⟩ := hPQ _ (hp j)
    refine ⟨b.left, b.right, b.hom,
      show W₀ b.hom from ofHoms.mk (⟨b, hb⟩ : Subtype Q),
      a ≫ e.hom, e.inv ≫ p.ι.app j, ?_⟩
    change (a ≫ e.hom) ≫ (e.inv ≫ p.ι.app j) = sq
    rw [Category.assoc, ← Category.assoc e.hom e.inv, e.hom_inv_id,
      Category.id_comp, ha]

/-- An accessible, accessibly embedded class of maps satisfies the solution-set condition at every
class `I`. -/
theorem solutionSetConditionAt_of_isAccessible (W I : MorphismProperty C)
    [IsAccessibleCategory.{w}
      (ObjectProperty.FullSubcategory (fun f : Arrow C ↦ W f.hom))]
    [IsAccessibleCategory.{w} (Arrow C)]
    [(ObjectProperty.ι (fun f : Arrow C ↦ W f.hom)).IsAccessible.{w}] :
    SolutionSetConditionAt.{w} W I := by
  intro A B i _
  obtain ⟨ι, X, s, hs⟩ := SolutionSetCondition.of_isCardinalAccessible.{w}
    (ObjectProperty.ι (fun f : Arrow C ↦ W f.hom)) (Arrow.mk i)
  refine ⟨ofHoms (fun j ↦ (X j).obj.hom), inferInstance,
    (ofHoms_le_iff _ _).2 (fun j ↦ (X j).property), ?_⟩
  intro X' Y' f hf sq
  let x : ObjectProperty.FullSubcategory (fun f : Arrow C ↦ W f.hom) := ⟨Arrow.mk f, hf⟩
  obtain ⟨j, g, h⟩ := hs x sq
  let f' := (X j).obj.hom
  let hX : (X j).obj = Arrow.mk f' := (Arrow.mk_eq _).symm
  let a := s j ≫ eqToHom hX
  let b := eqToHom hX.symm ≫ g.hom
  refine ⟨_, _, f', .mk j, a, b, ?_⟩
  simp only [ObjectProperty.ι_map, ObjectProperty.ι_obj, x] at g h
  simpa only [a, b, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp] using h

/-- Two identity maps in a discrete two-object category give a concrete small class satisfying the
solution-set condition at the whole class of maps. -/
example : SolutionSetConditionAt.{0}
    (ofHoms (fun x : Fin 2 ↦ 𝟙 (Discrete.mk x))) (⊤ : MorphismProperty (Discrete (Fin 2))) :=
  solutionSetConditionAt_of_isSmall _ _

end CategoryTheory.MorphismProperty
