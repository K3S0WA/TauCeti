/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.LocallySmall
public import TauCeti.AlgebraicTopology.ModelCategory.Recognition
import all TauCeti.AlgebraicTopology.ModelCategory.SolutionSetCondition  -- for eliminating `SolutionSetConditionAt`
public import TauCeti.CategoryTheory.Presentable.SmallObjectArgument
public import TauCeti.CategoryTheory.SmallObject.WeakFactorizationSystem

/-!
# Smith's recognition theorem

This file contains an alternate decomposition of Beke's proof.  The small dense set of
weak cofibrations is used directly to compare right-lifting classes.  The ordinary retract
argument then gives the reverse comparison of left-lifting classes, so no modified small
object argument is needed.

## References

* T. Beke, *Sheafifiable homotopy model categories*, 2000, Theorem 1.7 and Lemma 1.9.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra

universe w v u

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]

/-- `J` is dense between `I` and `W` when every square from a map in `I` to a map in `W`
factors through a map in `J`. -/
def IsDenseBetween (J I W : MorphismProperty C) : Prop :=
  ∀ ⦃A B : C⦄ (i : A ⟶ B), I i →
    ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f →
      ∀ sq : Arrow.mk i ⟶ Arrow.mk f,
        ∃ (P Q : C) (j : P ⟶ Q), J j ∧
          ∃ (a : Arrow.mk i ⟶ Arrow.mk j) (b : Arrow.mk j ⟶ Arrow.mk f), a ≫ b = sq

/-- Density between `I` and `W` directly identifies the `I`-injective maps among the
`J`-injective weak equivalences. -/
lemma inf_rlp_le_rlp_of_isDenseBetween {W I J : MorphismProperty C}
    (h : IsDenseBetween J I W) : W ⊓ J.rlp ≤ I.rlp := by
  intro X Y p hp A B i hi
  rw [Arrow.hasLiftingProperty_iff]
  intro sq
  obtain ⟨P, Q, j, hj, a, b, hab⟩ := h i hi p hp.1 sq
  have hjp : HasLiftingProperty j p := hp.2 j hj
  obtain ⟨l⟩ := (Arrow.hasLiftingProperty_iff j p).1 hjp b
  exact ⟨{
    l := a.right ≫ l.l
    fac_left := by
      rw [← Category.assoc, ← a.w, Category.assoc, l.fac_left, ← Arrow.comp_left, hab]
    fac_right := by rw [Category.assoc, l.fac_right, ← Arrow.comp_right, hab] }⟩

section SmithConstruction

/-- A chosen solution set at each member of `I`. -/
private noncomputable def smithSolutionSet (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) (i : I.toSet) : MorphismProperty C :=
  (hW i.val.hom i.property).choose

private instance smithSolutionSet_isSmall (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) (i : I.toSet) :
    (smithSolutionSet W I hW i).IsSmall.{w} :=
  (hW i.val.hom i.property).choose_spec.1

private lemma smithSolutionSet_le (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) (i : I.toSet) : smithSolutionSet W I hW i ≤ W :=
  (hW i.val.hom i.property).choose_spec.2.1

private lemma smithSolutionSet_factors (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) (i : I.toSet) {X Y : C} (f : X ⟶ Y)
    (hf : W f) (sq : Arrow.mk i.val.hom ⟶ Arrow.mk f) :
    ∃ (X' Y' : C) (f' : X' ⟶ Y') (_ : smithSolutionSet W I hW i f')
      (a : Arrow.mk i.val.hom ⟶ Arrow.mk f')
      (b : Arrow.mk f' ⟶ Arrow.mk f), a ≫ b = sq :=
  (hW i.val.hom i.property).choose_spec.2.2 f hf sq

/-- The small type indexing all squares from `I` to their chosen solution sets. -/
private noncomputable def SmithIndex (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) : Type (max u v) :=
  Σ (i : I.toSet) (f : (smithSolutionSet W I hW i).toSet),
    Arrow.mk i.val.hom ⟶ Arrow.mk f.val.hom

private instance smithIndex_small (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) [LocallySmall.{w} C] :
    Small.{w} (SmithIndex W I hW) := by
  unfold SmithIndex
  infer_instance

/-- The map supplied by Beke's pushout-and-factorization construction, together with the
characterizations used below. -/
private structure BekeInterpolationData (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) (s : SmithIndex W I hW) where
  Q : C
  j : s.2.1.val.left ⟶ Q
  q : Q ⟶ s.2.1.val.right
  hi : I.rlp.llp j
  hp : I.rlp q
  fac : j ≫ q = s.2.1.val.hom
  l : s.1.val.right ⟶ Q
  hl : s.2.2.left ≫ j = s.1.val.hom ≫ l
  lq : l ≫ q = s.2.2.right

/-- Beke's construction: push out `i` along the left side of the square, factor the
resulting corner map by the ordinary small object argument, and compose with the pushout
coprojection. -/
private noncomputable def bekeInterpolationData (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) [HasFiniteColimits C]
    [HasSmallObjectArgument.{w} I] (s : SmithIndex W I hW) :
    BekeInterpolationData W I hW s := by
  let c := pushout.desc s.2.2.right s.2.1.val.hom s.2.2.w.symm
  let d := factorizationData I.rlp.llp I.rlp c
  exact {
    Q := d.Z
    j := pushout.inr s.1.val.hom s.2.2.left ≫ d.i
    q := d.p
    hi := (I.rlp.llp).comp_mem _ _
      (IsStableUnderCobaseChange.of_isPushout
        (IsPushout.of_hasPushout s.1.val.hom s.2.2.left).flip
        (I.le_llp_rlp _ s.1.property)) d.hi
    hp := d.hp
    fac := by
      dsimp
      rw [Category.assoc, d.fac]
      exact pushout.inr_desc _ _ _
    l := pushout.inl s.1.val.hom s.2.2.left ≫ d.i
    hl := by simp only [← Category.assoc, pushout.condition]
    lq := by
      dsimp
      rw [Category.assoc, d.fac]
      exact pushout.inl_desc _ _ _ }

end SmithConstruction

end CategoryTheory.MorphismProperty
