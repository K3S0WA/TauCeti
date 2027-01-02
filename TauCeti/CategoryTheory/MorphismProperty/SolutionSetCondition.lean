/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.Factorization
public import Mathlib.CategoryTheory.MorphismProperty.IsSmall
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.CategoryTheory.Presentable.SolutionSetCondition
import Mathlib.CategoryTheory.Comma.LocallySmall

/-!
# The solution-set condition for a class of morphisms

`SolutionSetConditionAt W I` says that, for each map `i` of `I`, there is a small subset `W₀`
of `W` through which every commutative square from `i` to a map of `W` factors. This is Beke's
solution-set condition for classes of maps, not `CategoryTheory.SolutionSetCondition` for a
functor. It is the set-theoretic hypothesis on the weak equivalences `W` in Smith's recognition
theorem for combinatorial model categories, where `I` is a set of generating cofibrations.

If the arrow category of `C` is accessible, then every accessible, accessibly embedded class `W`
(the full subcategory of arrows in `W` is accessible, with accessible inclusion) satisfies this
condition at every class `I`.

If `W` contains `I.rlp` and satisfies the condition at a small class `I`, then the solution sets can
be replaced by one small class `J` of maps which belong to `W` and to `I.rlp.llp`, and the maps of
`W` with the right lifting property against `J` have it against `I`
(`CategoryTheory.MorphismProperty.SolutionSetConditionAt.exists_isSmall_inf_rlp_le_rlp`). In Smith's
theorem `J` generates the trivial cofibrations.

## References

* T. Beke, *Sheafifiable homotopy model categories*, 2000, Definition 1.5, Theorem 1.7, Lemma 1.9
  and Proposition 1.15.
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
      ∀ sq : CategoryTheory.Arrow.mk i ⟶ CategoryTheory.Arrow.mk f,
        ∃ (X' Y' : C) (f' : X' ⟶ Y') (_ : W₀ f')
          (a : CategoryTheory.Arrow.mk i ⟶ CategoryTheory.Arrow.mk f')
          (b : CategoryTheory.Arrow.mk f' ⟶ CategoryTheory.Arrow.mk f), a ≫ b = sq

/-- `W` satisfies the solution-set condition at `I` exactly when, for each map `i` of `I`, there
is a small subset `W₀` of `W` through which every commutative square from `i` to a map of `W`
factors. -/
theorem solutionSetConditionAt_iff {W I : MorphismProperty C} :
    SolutionSetConditionAt.{w} W I ↔
      ∀ ⦃A B : C⦄ (i : A ⟶ B), I i → ∃ W₀ : MorphismProperty C, W₀.IsSmall.{w} ∧ W₀ ≤ W ∧
        ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f →
          ∀ sq : CategoryTheory.Arrow.mk i ⟶ CategoryTheory.Arrow.mk f,
            ∃ (X' Y' : C) (f' : X' ⟶ Y') (_ : W₀ f')
              (a : CategoryTheory.Arrow.mk i ⟶ CategoryTheory.Arrow.mk f')
              (b : CategoryTheory.Arrow.mk f' ⟶ CategoryTheory.Arrow.mk f), a ≫ b = sq :=
  Iff.rfl

/-- If `W` satisfies the solution-set condition at `I`, then it satisfies it at every class `I'`
contained in `I`. -/
lemma SolutionSetConditionAt.anti {W I I' : MorphismProperty C}
    (h : SolutionSetConditionAt.{w} W I) (hI : I' ≤ I) : SolutionSetConditionAt.{w} W I' :=
  fun _ _ i hi ↦ h i (hI _ hi)

/-- A small class of maps satisfies the solution-set condition at every class `I`. -/
theorem solutionSetConditionAt_of_isSmall (W I : MorphismProperty C) [W.IsSmall.{w}] :
    SolutionSetConditionAt.{w} W I :=
  -- the class itself is a solution set
  fun _ _ _ _ ↦ ⟨W, inferInstance, le_rfl, fun X Y f hf sq ↦
    ⟨X, Y, f, hf, sq, 𝟙 _, Category.comp_id _⟩⟩

open Limits in
/-- Let `I.rlp ≤ W`, let `i` be a map of `I` and let `f` be a map of `W`. Every commutative square
from `i` to `f` extends to a factorization `f = j ≫ q` with `j` in `W` and in `I.rlp.llp`, and a map
`l` from the target of `i` to the middle object: factor the map from the pushout of `i` to the
target of `f`. -/
private lemma exists_comp_eq_of_commSq (W I : MorphismProperty C) [I.HasPushouts]
    [HasFactorization I.rlp.llp I.rlp] [W.HasOfPostcompProperty W] (hI : I.rlp ≤ W)
    {A B X Y : C} {u : A ⟶ X} {i : A ⟶ B} {f : X ⟶ Y} {v : B ⟶ Y} (sq : CommSq u i f v)
    (hi : I i) (hf : W f) :
    ∃ (Z : C) (j : X ⟶ Z) (q : Z ⟶ Y) (l : B ⟶ Z),
      (I.rlp.llp ⊓ W) j ∧ j ≫ q = f ∧ u ≫ j = i ≫ l ∧ l ≫ q = v := by
  have : HasPushout i u := HasPushouts.hasPushout u hi
  let d := factorizationData I.rlp.llp I.rlp (pushout.desc v f sq.w.symm)
  have hj : (pushout.inr i u ≫ d.i) ≫ d.p = f := by
    rw [Category.assoc, d.fac, pushout.inr_desc]
  refine ⟨d.Z, pushout.inr i u ≫ d.i, d.p, pushout.inl i u ≫ d.i, ⟨?_, ?_⟩, hj, ?_, ?_⟩
  · exact I.rlp.llp.comp_mem _ _
      (IsStableUnderCobaseChange.of_isPushout (IsPushout.of_hasPushout i u).flip
        (I.le_llp_rlp _ hi)) d.hi
  · exact W.of_postcomp _ d.p (hI _ d.hp) (hj.symm ▸ hf)
  · rw [← Category.assoc, ← pushout.condition, Category.assoc]
  · rw [Category.assoc, d.fac, pushout.inl_desc]

/-- **Beke's lemma.** Let `I` be a small class of maps with `I.rlp ≤ W`, such that every map factors
as a map of `I.rlp.llp` followed by one of `I.rlp`, and suppose that `f` belongs to `W` whenever
`f ≫ g` and `g` do. If `W` satisfies the solution-set condition at `I`, then there is a small class
`J` of maps which belong to `W` and to `I.rlp.llp`, such that every map of `W` with the right
lifting property against `J` has it against `I`. -/
theorem SolutionSetConditionAt.exists_isSmall_inf_rlp_le_rlp {W I : MorphismProperty C}
    [LocallySmall.{w} C] [I.IsSmall.{w}] [I.HasPushouts] [HasFactorization I.rlp.llp I.rlp]
    [W.HasOfPostcompProperty W] (h : SolutionSetConditionAt.{w} W I) (hI : I.rlp ≤ W) :
    ∃ J : MorphismProperty C, J.IsSmall.{w} ∧ J ≤ I.rlp.llp ⊓ W ∧ W ⊓ J.rlp ≤ I.rlp := by
  -- `Arrow C` is by definition a comma category.
  have : LocallySmall.{w} (Arrow C) := inferInstanceAs (LocallySmall.{w} (Comma (𝟭 C) (𝟭 C)))
  choose W₀ hsmall hle hfac using fun i : I.toSet ↦ h i.val.hom i.property
  -- One map of `J` for each square from a map of `I` to a map of its solution set.
  let T := Σ (i : I.toSet) (f : (W₀ i).toSet), i.val ⟶ f.val
  choose Z j q l hj hq hu hv using fun s : T ↦
    exists_comp_eq_of_commSq W I hI ⟨s.2.2.w⟩ s.1.property (hle s.1 _ s.2.1.property)
  refine ⟨ofHoms j, inferInstance, (ofHoms_le_iff _ _).2 hj, ?_⟩
  rintro X Y p ⟨hpW, hpJ⟩ A B i hi
  refine ⟨fun {f g} sq ↦ ?_⟩
  obtain ⟨X', Y', f', hf', a, b, hab⟩ :=
    hfac ⟨CategoryTheory.Arrow.mk i, hi⟩ p hpW (CategoryTheory.Arrow.homMk' f g sq.w)
  let s : T := ⟨⟨CategoryTheory.Arrow.mk i, hi⟩, ⟨CategoryTheory.Arrow.mk f', hf'⟩, a⟩
  have := hpJ (j s) (.mk s)
  have sq' : CommSq b.left (j s) p (q s ≫ b.right) :=
    ⟨b.w.trans ((congrArg (· ≫ b.right) (hq s)).symm.trans (Category.assoc _ _ _))⟩
  refine ⟨⟨⟨l s ≫ sq'.lift, ?_, ?_⟩⟩⟩
  · rw [← Category.assoc]
    refine (congrArg (· ≫ sq'.lift) (hu s)).symm.trans ?_
    rw [Category.assoc, sq'.fac_left]
    exact congrArg CommaMorphism.left hab
  · rw [Category.assoc, sq'.fac_right, ← Category.assoc, hv s]
    exact congrArg CommaMorphism.right hab

/-- Let `W` be a class of maps such that the arrow category of `C` and its full subcategory on the
maps of `W` are accessible, and such that the inclusion of this subcategory is an accessible
functor. Then `W` satisfies the solution-set condition at every class `I`. -/
theorem solutionSetConditionAt_of_isAccessible (W I : MorphismProperty C)
    [IsAccessibleCategory.{w} W.objectPropertyArrow.FullSubcategory]
    [IsAccessibleCategory.{w} (Arrow C)] [W.objectPropertyArrow.ι.IsAccessible.{w}] :
    SolutionSetConditionAt.{w} W I := by
  intro A B i _
  obtain ⟨ι, X, s, hs⟩ := SolutionSetCondition.of_isCardinalAccessible.{w}
    W.objectPropertyArrow.ι (CategoryTheory.Arrow.mk i)
  refine ⟨ofHoms (fun j ↦ (X j).obj.hom), inferInstance,
    (ofHoms_le_iff _ _).2 (fun j ↦ (W.objectPropertyArrow_iff _).1 (X j).property), ?_⟩
  intro X' Y' f hf sq
  let x : W.objectPropertyArrow.FullSubcategory :=
    ⟨CategoryTheory.Arrow.mk f, (W.objectPropertyArrow_iff _).2 hf⟩
  obtain ⟨j, g, h⟩ := hs x sq
  let f' := (X j).obj.hom
  let hX : (X j).obj = CategoryTheory.Arrow.mk f' := (CategoryTheory.Arrow.mk_eq _).symm
  let a := s j ≫ eqToHom hX
  let b := eqToHom hX.symm ≫ g.hom
  refine ⟨_, _, f', .mk j, a, b, ?_⟩
  simp only [ObjectProperty.ι_map, ObjectProperty.ι_obj, x] at g h
  simpa only [a, b, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp] using h

end CategoryTheory.MorphismProperty
