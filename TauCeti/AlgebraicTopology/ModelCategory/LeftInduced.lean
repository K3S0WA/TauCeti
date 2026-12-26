/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import TauCeti.CategoryTheory.MorphismProperty.Lifted

/-!
# Left-induced model structures

Let `M` be a model category and `V : K ⥤ M` a left adjoint, where `K` has finite limits and
colimits. Pull back weak equivalences and cofibrations along `V`, and define fibrations by right
lifting against the pullbacks of trivial cofibrations. If the two left-lifted pairs have
factorizations, these classes form a model structure exactly when every map with the right lifting
property against pulled-back cofibrations is sent by `V` to a weak equivalence.

The main construction is `HomotopicalAlgebra.ModelCategory.leftInduced`. Its five class
computations are provided separately, and `HomotopicalAlgebra.exists_leftInduced_iff` is the
existence criterion. No presentability or accessibility hypothesis is needed.

## References

* K. Hess, M. Kędziorek, E. Riehl and B. Shipley, *A necessary and sufficient condition for
  induced model structures*, Proposition 2.1.4.
* R. Garner, M. Kędziorek and E. Riehl, *Lifting accessible model structures*, Proposition 2.3.
-/

public section

open CategoryTheory Limits MorphismProperty

universe vK vM uK uM

namespace HomotopicalAlgebra

variable {M : Type uM} [Category.{vM} M] [ModelCategory M]
  {K : Type uK} [Category.{vK} K]

/-- A weak cofibration for the left-induced classes is the pullback of a trivial cofibration.
Factor it through the left-lifted cofibration/trivial-fibration system. Acyclicity makes the second
factor weak, two out of three makes the first factor weak, and the retract argument concludes. -/
private lemma mem_leftInduced_trivialCofibrations (V : K ⥤ M)
    [HasFactorization ((cofibrations M).inverseImage V)
      ((cofibrations M).inverseImage V).rlp]
    (h : ((cofibrations M).inverseImage V).rlp ≤ (weakEquivalences M).inverseImage V)
    {A B : K} (f : A ⟶ B) (hf : (cofibrations M).inverseImage V f)
    (hw : (weakEquivalences M).inverseImage V f) :
    (trivialCofibrations M).inverseImage V f := by
  let q := factorizationData ((cofibrations M).inverseImage V)
    ((cofibrations M).inverseImage V).rlp f
  have hpW : (weakEquivalences M).inverseImage V q.p := h _ q.hp
  have hfW : (weakEquivalences M).inverseImage V (q.i ≫ q.p) := by
    rwa [q.fac]
  have hiW : (weakEquivalences M).inverseImage V q.i :=
    (weakEquivalences M).inverseImage V |>.of_postcomp _ _ hpW hfW
  have hi : (trivialCofibrations M).inverseImage V q.i := ⟨q.hi, hiW⟩
  have hf' : ((cofibrations M).inverseImage V).rlp.llp f :=
    ((cofibrations M).inverseImage V).le_llp_rlp _ hf
  have := hf' _ q.hp
  exact of_retract (RetractArrow.ofLeftLiftingProperty q.fac) hi

/-- A weak fibration for the left-induced classes has the right lifting property against
pulled-back cofibrations. The same factorization and retract argument applies, using the already
proved weakness of the first factor. -/
private lemma mem_leftInduced_trivialFibrations (V : K ⥤ M)
    [HasFactorization ((cofibrations M).inverseImage V)
      ((cofibrations M).inverseImage V).rlp]
    (h : ((cofibrations M).inverseImage V).rlp ≤ (weakEquivalences M).inverseImage V)
    {A B : K} (f : A ⟶ B) (hf : ((trivialCofibrations M).inverseImage V).rlp f)
    (hw : (weakEquivalences M).inverseImage V f) :
    ((cofibrations M).inverseImage V).rlp f := by
  let q := factorizationData ((cofibrations M).inverseImage V)
    ((cofibrations M).inverseImage V).rlp f
  have hpW : (weakEquivalences M).inverseImage V q.p := h _ q.hp
  have hfW : (weakEquivalences M).inverseImage V (q.i ≫ q.p) := by
    rwa [q.fac]
  have hiW : (weakEquivalences M).inverseImage V q.i :=
    (weakEquivalences M).inverseImage V |>.of_postcomp _ _ hpW hfW
  have hi : (trivialCofibrations M).inverseImage V q.i := ⟨q.hi, hiW⟩
  have := hf _ hi
  exact of_retract (RetractArrow.ofRightLiftingProperty q.fac) q.hp

/-- The intersection of the pulled-back cofibrations and weak equivalences is the pullback of
the trivial cofibrations. This is the first class equality needed for `ModelCategory.mk'`. -/
lemma trivialCofibrations_leftInduced_aux (V : K ⥤ M)
    [HasFactorization ((cofibrations M).inverseImage V)
      ((cofibrations M).inverseImage V).rlp]
    (h : ((cofibrations M).inverseImage V).rlp ≤ (weakEquivalences M).inverseImage V) :
    (cofibrations M).inverseImage V ⊓ (weakEquivalences M).inverseImage V =
      (trivialCofibrations M).inverseImage V := by
  apply le_antisymm
  · intro A B f hf
    exact mem_leftInduced_trivialCofibrations V h f hf.1 hf.2
  · intro A B f hf
    exact ⟨hf.1, hf.2⟩

/-- The intersection of the induced fibrations and weak equivalences is the right lifting class
of the pulled-back cofibrations. This is the second class equality needed for the model
structure constructor. -/
lemma trivialFibrations_leftInduced_aux (V : K ⥤ M)
    [HasFactorization ((cofibrations M).inverseImage V)
      ((cofibrations M).inverseImage V).rlp]
    (h : ((cofibrations M).inverseImage V).rlp ≤ (weakEquivalences M).inverseImage V) :
    ((trivialCofibrations M).inverseImage V).rlp ⊓ (weakEquivalences M).inverseImage V =
      ((cofibrations M).inverseImage V).rlp := by
  apply le_antisymm
  · intro A B f hf
    exact mem_leftInduced_trivialFibrations V h f hf.1 hf.2
  · have hle : (trivialCofibrations M).inverseImage V ≤ (cofibrations M).inverseImage V :=
      fun _ _ _ hf ↦ hf.1
    intro A B f hf
    exact ⟨antitone_rlp hle _ hf, h _ hf⟩

namespace ModelCategory

variable [HasFiniteLimits K] [HasFiniteColimits K] (V : K ⥤ M) [V.IsLeftAdjoint]
  [HasFactorization ((cofibrations M).inverseImage V)
    ((cofibrations M).inverseImage V).rlp]
  [HasFactorization ((trivialCofibrations M).inverseImage V)
    ((trivialCofibrations M).inverseImage V).rlp]

/-- The left-induced model structure. Weak equivalences and cofibrations are created by the left
adjoint `V`; fibrations are the right lifting class of the inverse image of trivial cofibrations.
The two factorization hypotheses are exactly those consumed by
`isWeakFactorizationSystem_leftLifted` for the two systems of `M`. Acyclicity says that the right
lifting class of the inverse image of cofibrations is contained in the inverse image of weak
equivalences. -/
@[expose, instance_reducible]
def leftInduced
    (h : ((cofibrations M).inverseImage V).rlp ≤ (weakEquivalences M).inverseImage V) :
    ModelCategory K :=
  let _ : CategoryWithWeakEquivalences K := ⟨(weakEquivalences M).inverseImage V⟩
  let _ : CategoryWithCofibrations K := ⟨(cofibrations M).inverseImage V⟩
  let _ : CategoryWithFibrations K := ⟨((trivialCofibrations M).inverseImage V).rlp⟩
  have : (weakEquivalences K).HasTwoOutOfThreeProperty :=
    inferInstanceAs (((weakEquivalences M).inverseImage V).HasTwoOutOfThreeProperty)
  have htc : trivialCofibrations K = (trivialCofibrations M).inverseImage V :=
    trivialCofibrations_leftInduced_aux V h
  have htf : trivialFibrations K = ((cofibrations M).inverseImage V).rlp :=
    trivialFibrations_leftInduced_aux V h
  have : IsWeakFactorizationSystem (cofibrations K) (trivialFibrations K) := by
    rw [show cofibrations K = (cofibrations M).inverseImage V from rfl, htf]
    exact isWeakFactorizationSystem_leftLifted (cofibrations M) (trivialFibrations M) V
  have : IsWeakFactorizationSystem (trivialCofibrations K) (fibrations K) := by
    rw [htc, show fibrations K = ((trivialCofibrations M).inverseImage V).rlp from rfl]
    exact isWeakFactorizationSystem_leftLifted (trivialCofibrations M) (fibrations M) V
  .mk' K

/-- Weak equivalences of the left-induced structure are created by `V`. -/
lemma weakEquivalences_leftInduced
    (h : ((cofibrations M).inverseImage V).rlp ≤ (weakEquivalences M).inverseImage V) :
    @weakEquivalences K _ (leftInduced V h).categoryWithWeakEquivalences =
      (weakEquivalences M).inverseImage V := rfl

/-- Cofibrations of the left-induced structure are created by `V`. -/
lemma cofibrations_leftInduced
    (h : ((cofibrations M).inverseImage V).rlp ≤ (weakEquivalences M).inverseImage V) :
    @cofibrations K _ (leftInduced V h).categoryWithCofibrations =
      (cofibrations M).inverseImage V := rfl

/-- Fibrations of the left-induced structure lift against maps sent to trivial cofibrations. -/
lemma fibrations_leftInduced
    (h : ((cofibrations M).inverseImage V).rlp ≤ (weakEquivalences M).inverseImage V) :
    @fibrations K _ (leftInduced V h).categoryWithFibrations =
      ((trivialCofibrations M).inverseImage V).rlp := rfl

/-- Trivial cofibrations of the left-induced structure are created by `V`. -/
lemma trivialCofibrations_leftInduced
    (h : ((cofibrations M).inverseImage V).rlp ≤ (weakEquivalences M).inverseImage V) :
    @trivialCofibrations K _ (leftInduced V h).categoryWithCofibrations
        (leftInduced V h).categoryWithWeakEquivalences =
      (trivialCofibrations M).inverseImage V :=
  trivialCofibrations_leftInduced_aux V h

/-- Trivial fibrations of the left-induced structure lift against maps sent to cofibrations. -/
lemma trivialFibrations_leftInduced
    (h : ((cofibrations M).inverseImage V).rlp ≤ (weakEquivalences M).inverseImage V) :
    @trivialFibrations K _ (leftInduced V h).categoryWithFibrations
        (leftInduced V h).categoryWithWeakEquivalences =
      ((cofibrations M).inverseImage V).rlp :=
  trivialFibrations_leftInduced_aux V h

end ModelCategory

variable [HasFiniteLimits K] [HasFiniteColimits K] (V : K ⥤ M) [V.IsLeftAdjoint]
  [HasFactorization ((cofibrations M).inverseImage V)
    ((cofibrations M).inverseImage V).rlp]
  [HasFactorization ((trivialCofibrations M).inverseImage V)
    ((trivialCofibrations M).inverseImage V).rlp]

/-- A left-induced model structure exists exactly when every map with the right lifting property
against maps sent by `V` to cofibrations is sent by `V` to a weak equivalence. The factorization
hypotheses are for the two left-lifted weak factorization systems; no presentability is assumed. -/
theorem exists_leftInduced_iff :
    (∃ MK : ModelCategory K,
      @weakEquivalences K _ MK.categoryWithWeakEquivalences =
          (weakEquivalences M).inverseImage V ∧
        @cofibrations K _ MK.categoryWithCofibrations = (cofibrations M).inverseImage V ∧
        @fibrations K _ MK.categoryWithFibrations =
          ((trivialCofibrations M).inverseImage V).rlp ∧
        @trivialCofibrations K _ MK.categoryWithCofibrations
            MK.categoryWithWeakEquivalences = (trivialCofibrations M).inverseImage V ∧
        @trivialFibrations K _ MK.categoryWithFibrations
            MK.categoryWithWeakEquivalences = ((cofibrations M).inverseImage V).rlp) ↔
      ((cofibrations M).inverseImage V).rlp ≤ (weakEquivalences M).inverseImage V := by
  constructor
  · rintro ⟨MK, hW, _hC, _hF, _hTC, hTF⟩
    rw [← hW, ← hTF]
    exact trivialFibrations_sub_weakEquivalences K
  · intro h
    let MK := ModelCategory.leftInduced V h
    refine ⟨MK, ?_, ?_, ?_, ?_, ?_⟩
    · exact ModelCategory.weakEquivalences_leftInduced V h
    · exact ModelCategory.cofibrations_leftInduced V h
    · exact ModelCategory.fibrations_leftInduced V h
    · exact ModelCategory.trivialCofibrations_leftInduced V h
    · exact ModelCategory.trivialFibrations_leftInduced V h

end HomotopicalAlgebra
