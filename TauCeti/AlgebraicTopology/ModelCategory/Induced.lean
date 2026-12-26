/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import TauCeti.CategoryTheory.MorphismProperty.RightLifted

/-!
# Induced model structures

A right adjoint `U : C ⥤ M` to a model category induces candidate weak equivalences and
fibrations on `C` by inverse image. Its candidate cofibrations and trivial cofibrations are the
left lifting classes of the inverse images of the trivial fibrations and fibrations of `M`.
When the two right-lifted factorization systems exist, these classes form a model structure
exactly when every map in the second left lifting class is a weak equivalence.

## Main results

* `HomotopicalAlgebra.ModelCategory.rightInduced`: the right-induced model structure.
* `HomotopicalAlgebra.exists_rightInduced_iff`: existence and the exact acyclicity criterion.

## References

* K. S. Brown, Abstract homotopy theory and generalized sheaf cohomology.
* HKRS, Prop. 2.1.4; GKR, Prop. 2.3.
-/

public section

namespace HomotopicalAlgebra

open CategoryTheory Limits MorphismProperty

universe v v' u u'

variable {M : Type u} [Category.{v} M] [ModelCategory M]
variable {C : Type u'} [Category.{v'} C]

section RightInduced

variable (U : C ⥤ M)

/-- The retract argument for the right-induced trivial cofibrations. If every map with the left
lifting property against inverse-image fibrations is an inverse-image weak equivalence, then the
weak cofibrations are precisely that left lifting class. -/
lemma rightInduced_trivialCofibrations_eq
    [HasFactorization ((fibrations M).inverseImage U).llp ((fibrations M).inverseImage U)]
    (h : ((fibrations M).inverseImage U).llp ≤ (weakEquivalences M).inverseImage U) :
    ((trivialFibrations M).inverseImage U).llp ⊓ (weakEquivalences M).inverseImage U =
      ((fibrations M).inverseImage U).llp := by
  apply le_antisymm
  · intro X Y f hf
    let d := factorizationData ((fibrations M).inverseImage U).llp
      ((fibrations M).inverseImage U) f
    have hiW : (weakEquivalences M).inverseImage U d.i := h _ d.hi
    have hfW : (weakEquivalences M).inverseImage U (d.i ≫ d.p) := by
      rw [d.fac]
      exact hf.2
    have hpW : (weakEquivalences M).inverseImage U d.p :=
      (weakEquivalences M).inverseImage U |>.of_precomp _ _ hiW hfW
    have hpTF : (trivialFibrations M).inverseImage U d.p := ⟨d.hp, hpW⟩
    have := hf.1 d.p hpTF
    simpa using of_retract (RetractArrow.ofLeftLiftingProperty d.fac) d.hi
  · intro X Y f hf
    refine ⟨?_, h f hf⟩
    exact antitone_llp (fun _ _ _ hp ↦ hp.1) f hf

namespace ModelCategory

/-- The right-induced model structure. The two factorization hypotheses concern exactly the
right-lifted pairs; no small-object or presentability hypothesis is needed. -/
@[expose, instance_reducible]
def rightInduced [U.IsRightAdjoint] [HasFiniteLimits C] [HasFiniteColimits C]
    [HasFactorization ((trivialFibrations M).inverseImage U).llp
      ((trivialFibrations M).inverseImage U)]
    [HasFactorization ((fibrations M).inverseImage U).llp ((fibrations M).inverseImage U)]
    (h : ((fibrations M).inverseImage U).llp ≤ (weakEquivalences M).inverseImage U) :
    ModelCategory C :=
  let _ : CategoryWithWeakEquivalences C := ⟨(weakEquivalences M).inverseImage U⟩
  let _ : CategoryWithCofibrations C := ⟨((trivialFibrations M).inverseImage U).llp⟩
  let _ : CategoryWithFibrations C := ⟨(fibrations M).inverseImage U⟩
  have : (weakEquivalences C).HasTwoOutOfThreeProperty :=
    inferInstanceAs ((weakEquivalences M).inverseImage U).HasTwoOutOfThreeProperty
  have hTF : trivialFibrations C = (trivialFibrations M).inverseImage U :=
    (inverseImage_inf U (fibrations M) (weakEquivalences M)).symm
  have : IsWeakFactorizationSystem (cofibrations C) (trivialFibrations C) := by
    rw [hTF]
    exact isWeakFactorizationSystem_rightLifted (cofibrations M) (trivialFibrations M) U
  have hTC : trivialCofibrations C = ((fibrations M).inverseImage U).llp :=
    rightInduced_trivialCofibrations_eq U h
  have : IsWeakFactorizationSystem (trivialCofibrations C) (fibrations C) := by
    rw [hTC]
    exact isWeakFactorizationSystem_rightLifted (trivialCofibrations M) (fibrations M) U
  .mk' C

end ModelCategory

/-- A right-induced model structure exists exactly when every map with the left lifting property
against the inverse-image fibrations is an inverse-image weak equivalence. The existential
specifies all five distinguished morphism classes. -/
theorem exists_rightInduced_iff [U.IsRightAdjoint] [HasFiniteLimits C] [HasFiniteColimits C]
    [HasFactorization ((trivialFibrations M).inverseImage U).llp
      ((trivialFibrations M).inverseImage U)]
    [HasFactorization ((fibrations M).inverseImage U).llp ((fibrations M).inverseImage U)] :
    (∃ MC : ModelCategory C,
      @weakEquivalences _ _ MC.categoryWithWeakEquivalences =
          (weakEquivalences M).inverseImage U ∧
        @fibrations _ _ MC.categoryWithFibrations = (fibrations M).inverseImage U ∧
        @cofibrations _ _ MC.categoryWithCofibrations =
          ((trivialFibrations M).inverseImage U).llp ∧
        @trivialCofibrations _ _ MC.categoryWithCofibrations MC.categoryWithWeakEquivalences =
          ((fibrations M).inverseImage U).llp ∧
        @trivialFibrations _ _ MC.categoryWithFibrations MC.categoryWithWeakEquivalences =
          (trivialFibrations M).inverseImage U) ↔
      ((fibrations M).inverseImage U).llp ≤ (weakEquivalences M).inverseImage U := by
  constructor
  · rintro ⟨MC, hW, _hF, _hC, hTC, _hTF⟩
    rw [← hW, ← hTC]
    exact trivialCofibrations_sub_weakEquivalences C
  · intro h
    let MC := ModelCategory.rightInduced U h
    refine ⟨MC, rfl, rfl, rfl, ?_, ?_⟩
    · exact rightInduced_trivialCofibrations_eq U h
    · exact (inverseImage_inf U (fibrations M) (weakEquivalences M)).symm

end RightInduced

end HomotopicalAlgebra
