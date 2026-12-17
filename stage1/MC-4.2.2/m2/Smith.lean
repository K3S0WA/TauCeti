/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.LocallySmall
public import TauCeti.AlgebraicTopology.ModelCategory.Recognition
public import TauCeti.AlgebraicTopology.ModelCategory.SolutionSetCondition
import all TauCeti.AlgebraicTopology.ModelCategory.SolutionSetCondition  -- for eliminating `SolutionSetConditionAt`
public import TauCeti.CategoryTheory.Presentable.LocallyPresentable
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

## Current obstruction

`exists_isSmall_isDenseBetween` is complete.  `exists_smithModelData` additionally assumes
coproduct stability of `I.rlp.llp ⊓ W`.  Deriving that stability from pushout and transfinite
composition stability is still required before asserting Smith's full exact signature.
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

/-- A nonvacuous density example: every square factors through its own left map. -/
example : IsDenseBetween
    (ofHoms (fun f : Arrow (Discrete (Fin 2)) ↦ f.hom)) (⊤ : MorphismProperty (Discrete (Fin 2)))
    (⊤ : MorphismProperty (Discrete (Fin 2))) := by
  intro A B i _ X Y f _ sq
  exact ⟨A, B, i, .mk (Arrow.mk i), 𝟙 _, sq, Category.id_comp _⟩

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
    (hW : SolutionSetConditionAt.{w} W I) [I.IsSmall.{w}] [LocallySmall.{w} C] :
    Small.{w} (SmithIndex W I hW) := by
  let _ : LocallySmall.{w} (Arrow C) :=
    inferInstanceAs (LocallySmall.{w} (Comma (𝟭 C) (𝟭 C)))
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

/-- The square from the original map in `I` to Beke's interpolant. -/
private noncomputable def bekeFirst (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) [HasFiniteColimits C]
    [HasSmallObjectArgument.{w} I] (s : SmithIndex W I hW) :
    Arrow.mk s.1.val.hom ⟶ Arrow.mk (bekeInterpolationData W I hW s).j :=
  Arrow.homMk' s.2.2.left (bekeInterpolationData W I hW s).l
    (bekeInterpolationData W I hW s).hl

/-- The square from Beke's interpolant to any target of the solution-set square. -/
private noncomputable def bekeSecond (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) [HasFiniteColimits C]
    [HasSmallObjectArgument.{w} I] (s : SmithIndex W I hW) {X Y : C} (f : X ⟶ Y)
    (b : Arrow.mk s.2.1.val.hom ⟶ Arrow.mk f) :
    Arrow.mk (bekeInterpolationData W I hW s).j ⟶ Arrow.mk f := by
  let d := bekeInterpolationData W I hW s
  exact Arrow.homMk' b.left (d.q ≫ b.right) (by
    rw [← Category.assoc, d.fac]
    exact b.w)

/-- The two squares produced by Beke's construction interpolate the original solution-set
square. -/
private lemma bekeFirst_comp_bekeSecond (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) [HasFiniteColimits C]
    [HasSmallObjectArgument.{w} I] (s : SmithIndex W I hW) {X Y : C} (f : X ⟶ Y)
    (b : Arrow.mk s.2.1.val.hom ⟶ Arrow.mk f) :
    bekeFirst W I hW s ≫ bekeSecond W I hW s f b = s.2.2 ≫ b := by
  let d := bekeInterpolationData W I hW s
  apply Arrow.hom_ext
  · rfl
  · simp only [bekeFirst, bekeSecond, Arrow.comp_right, Arrow.homMk'_right]
    rw [← Category.assoc, d.lq]

private lemma bekeInterpolationData_mem (W I : MorphismProperty C)
    (hW : SolutionSetConditionAt.{w} W I) [HasFiniteColimits C]
    [HasSmallObjectArgument.{w} I] [W.HasTwoOutOfThreeProperty]
    (hI : I.rlp ≤ W) (s : SmithIndex W I hW) :
    (I.rlp.llp ⊓ W) (bekeInterpolationData W I hW s).j := by
  let d := bekeInterpolationData W I hW s
  refine ⟨d.hi, ?_⟩
  apply W.of_postcomp d.j d.q (hI _ d.hp)
  rw [d.fac]
  exact smithSolutionSet_le W I hW _ _ s.2.1.property

/-- Beke's Lemma 1.9: the solution-set condition supplies a small family of weak
cofibrations which is dense between `I` and `W`. -/
theorem exists_isSmall_isDenseBetween [IsLocallyPresentable.{w} C]
    (W I : MorphismProperty C) [I.IsSmall.{w}] [W.HasTwoOutOfThreeProperty]
    (hI : I.rlp ≤ W) (hW : SolutionSetConditionAt.{w} W I) :
    ∃ J : MorphismProperty C, J.IsSmall.{w} ∧
      J ≤ I.rlp.llp ⊓ W ∧ IsDenseBetween J I W := by
  let _ : HasSmallObjectArgument.{w} I := hasSmallObjectArgument_of_isLocallyPresentable I
  refine ⟨ofHoms (fun s : SmithIndex W I hW ↦ (bekeInterpolationData W I hW s).j),
    inferInstance, ?_, ?_⟩
  · rintro A B j ⟨s⟩
    exact bekeInterpolationData_mem W I hW hI s
  · intro A B i hi X Y f hf sq
    let ii : I.toSet := ⟨Arrow.mk i, hi⟩
    obtain ⟨P, Q, g, hg, a, b, hab⟩ := smithSolutionSet_factors W I hW ii f hf sq
    let s : SmithIndex W I hW := ⟨ii, ⟨Arrow.mk g, hg⟩, a⟩
    refine ⟨_, _, (bekeInterpolationData W I hW s).j, .mk s,
      bekeFirst W I hW s, bekeSecond W I hW s f b, ?_⟩
    exact (bekeFirst_comp_bekeSecond W I hW s f b).trans hab

end SmithConstruction

/-- The lifting closure of a small class is contained in any class which is closed under
retracts, pushouts, coproducts, and transfinite compositions. -/
lemma llp_rlp_le_of_le_of_isStable (J K : MorphismProperty C)
    [HasSmallObjectArgument.{w} J] [K.IsStableUnderRetracts]
    [K.IsStableUnderCobaseChange] [IsStableUnderCoproducts.{w} K]
    [K.IsStableUnderTransfiniteComposition.{w}] (h : J ≤ K) : J.rlp.llp ≤ K := by
  rw [J.llp_rlp_of_hasSmallObjectArgument, retracts_le_iff,
    transfiniteCompositions_le_iff, pushouts_le_iff, coproducts_le_iff]
  exact h

/-- Data produced by Smith's construction.  The fibration formula is retained here so that
both public forms of the recognition theorem can be obtained without rebuilding the model
structure.  Compared with Smith's theorem, this intermediate result explicitly assumes the
still-unproved coproduct-stability proposition; that assumption must be eliminated from the
final recognition theorem. -/
theorem exists_smithModelData [IsLocallyPresentable.{w} C]
    (W I J : MorphismProperty C) [I.IsSmall.{w}] [J.IsSmall.{w}]
    [W.HasTwoOutOfThreeProperty] [W.IsStableUnderRetracts]
    [IsStableUnderCobaseChange (I.rlp.llp ⊓ W)]
    [IsStableUnderCoproducts.{w} (I.rlp.llp ⊓ W)]
    [(I.rlp.llp ⊓ W).IsStableUnderTransfiniteComposition.{w}]
    (hI : I.rlp ≤ W) (hJ : J ≤ I.rlp.llp ⊓ W) (hd : IsDenseBetween J I W) :
    ∃ M : ModelCategory C,
      @weakEquivalences _ _ M.categoryWithWeakEquivalences = W ∧
      @cofibrations _ _ M.categoryWithCofibrations = I.rlp.llp ∧
      @fibrations _ _ M.categoryWithFibrations = J.rlp ∧
      J.rlp.llp = I.rlp.llp ⊓ W := by
  let _ : HasSmallObjectArgument.{w} I := hasSmallObjectArgument_of_isLocallyPresentable I
  let _ : HasSmallObjectArgument.{w} J := hasSmallObjectArgument_of_isLocallyPresentable J
  have hJsat : J.rlp.llp ≤ I.rlp.llp ⊓ W := llp_rlp_le_of_le_of_isStable J _ hJ
  have hIrlp : I.rlp ≤ J.rlp := by
    have h := antitone_rlp (hJ.trans inf_le_left)
    simpa only [rlp_llp_rlp] using (h : I.rlp.llp.rlp ≤ J.rlp)
  have hI' : I.rlp ≤ W ⊓ J.rlp := fun _ _ _ hp ↦ ⟨hI _ hp, hIrlp _ hp⟩
  have hd' : W ⊓ J.rlp ≤ I.rlp := inf_rlp_le_rlp_of_isDenseBetween hd
  have hJsat' : J.rlp.llp ≤ W ⊓ I.rlp.llp := by simpa only [inf_comm] using hJsat
  have hrev : W ⊓ I.rlp.llp ≤ J.rlp.llp :=
    inf_llp_le_llp_of_inf_rlp_le_rlp W I J hJsat' hd'
  have heq : J.rlp.llp = I.rlp.llp ⊓ W :=
    le_antisymm hJsat ((inf_comm I.rlp.llp W).le.trans hrev)
  obtain ⟨M, hW, hC, hF, _⟩ := exists_modelCategory_of_generators W I J hJsat' hI' (.inr hd')
  exact ⟨M, hW, hC, hF, heq⟩

end CategoryTheory.MorphismProperty

