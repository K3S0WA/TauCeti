/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Inserter.AccessibleLimits
public import TauCeti.CategoryTheory.Inserter.Algebra
public import TauCeti.CategoryTheory.Presentable.AlgebraEquifiers
public import TauCeti.CategoryTheory.Presentable.JointEquifierAccessible
public import Mathlib.CategoryTheory.Presentable.Adjunction
public import Mathlib.CategoryTheory.Presentable.Type
public import Mathlib.CategoryTheory.Monad.Limits
public import TauCeti.CategoryTheory.Presentable.LocallyPresentable

import Mathlib.CategoryTheory.Presentable.Uniformization
/-!
# Accessible categories of coalgebras

This file proves AccessibleLimits §5.2.1. Under the `(κ, lam)` hypotheses, coalgebras for an
endofunctor, a copointed endofunctor, and a comonad form `κ`-accessible categories with colimits
of `lam`-chains. In each case presentability is detected exactly by the forgetful functor, which
also preserves `κ`-filtered colimits and colimits of `lam`-chains.

The endofunctor case is the inserter of the identity and the endofunctor. The copointed case is
its counit equifier, and the comonad case is the joint equifier of the counit and coassociativity
pairs. Accessibility and presentability are transported through the explicit equivalences from
`AlgebraEquifiers`. Chain colimits are transported separately; they are not inferred from
accessibility. No preservation of presentable objects by the endofunctor is assumed.

The final section gives named non-vacuity checks for the identity structures on `Type` at
`(ℵ₁, ℵ₀)`.
-/

@[expose] public section

namespace CategoryTheory

open Limits

universe w v u

variable {K : Type u} [Category.{v} K]

namespace Endofunctor.Coalgebra

variable (T : K ⥤ K)

/-- **AccessibleLimits §5.2.1**: coalgebras for an accessible endofunctor form an accessible
category under the roadmap's `(κ, lam)` hypotheses. -/
theorem isCardinalAccessibleCategory (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory K κ] [T.IsCardinalAccessible κ]
    [HasColimitsOfShape lam.ord.ToType K] [PreservesColimitsOfShape lam.ord.ToType T] :
    IsCardinalAccessibleCategory (Coalgebra T) κ := by
  let _ : IsCardinalAccessibleCategory (Inserter (𝟭 K) T) κ :=
    Inserter.Accessible.isCardinalAccessibleCategory_inserter κ lam hlam₀ hlamκ
  exact (inserterEquivalence T).symm.isCardinalAccessibleCategory κ

/-- A coalgebra for an endofunctor is presentable exactly when its underlying object is. -/
theorem isCardinalPresentable_iff (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (X : Coalgebra T)
    [IsCardinalAccessibleCategory K κ] [T.IsCardinalAccessible κ]
    [HasColimitsOfShape lam.ord.ToType K] [PreservesColimitsOfShape lam.ord.ToType T] :
    IsCardinalPresentable X κ ↔ IsCardinalPresentable ((forget T).obj X) κ := by
  let _ : (toInserter T).IsEquivalence := (inserterEquivalence T).isEquivalence_functor
  calc
    IsCardinalPresentable X κ ↔ IsCardinalPresentable ((toInserter T).obj X) κ :=
      (isCardinalPresentable_iff_of_isEquivalence X κ (toInserter T)).symm
    _ ↔ IsCardinalPresentable ((toInserter T).obj X).obj κ :=
      Inserter.Accessible.isCardinalPresentable_inserter_iff κ lam hlam₀ hlamκ _
    _ ↔ IsCardinalPresentable ((forget T).obj X) κ := Iff.rfl

/-- Coalgebras for an endofunctor have every chain colimit that their base category has. -/
instance hasColimitsOfShape_ord (lam : Cardinal.{w}) [HasColimitsOfShape lam.ord.ToType K] :
    HasColimitsOfShape lam.ord.ToType (Coalgebra T) := by
  let _ : (toInserter T).IsEquivalence := (inserterEquivalence T).isEquivalence_functor
  exact Adjunction.hasColimitsOfShape_of_equivalence (toInserter T)

/-- The forgetful functor from endofunctor coalgebras preserves filtered colimits. -/
instance forget_isCardinalAccessible (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory K κ] : (forget T).IsCardinalAccessible κ := by
  let _ : (toInserter T).IsEquivalence := (inserterEquivalence T).isEquivalence_functor
  rw [← toInserter_comp_proj T]
  infer_instance

/-- The forgetful functor from endofunctor coalgebras preserves every chain colimit existing in
the base category. -/
instance forget_preservesColimitsOfShape_ord (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType K] :
    PreservesColimitsOfShape lam.ord.ToType (forget T) := by
  let _ : (toInserter T).IsEquivalence := (inserterEquivalence T).isEquivalence_functor
  rw [← toInserter_comp_proj T]
  infer_instance

end Endofunctor.Coalgebra

namespace CopointedEndofunctor.Coalgebra

variable (L : K ⥤ K) (ε : L ⟶ 𝟭 K)

/-- The counit-equifier model of copointed-endofunctor coalgebras is accessible. -/
theorem isCardinalAccessibleCategory_counitEquifier (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory K κ] [L.IsCardinalAccessible κ]
    [HasColimitsOfShape lam.ord.ToType K] [PreservesColimitsOfShape lam.ord.ToType L] :
    IsCardinalAccessibleCategory (counitEquifier L ε).FullSubcategory κ := by
  let _ : IsCardinalAccessibleCategory (Inserter (𝟭 K) L) κ :=
    Inserter.Accessible.isCardinalAccessibleCategory_inserter κ lam hlam₀ hlamκ
  let _ : (Inserter.proj (𝟭 K) L).PreservesCardinalPresentable κ :=
    Inserter.Accessible.proj_preservesCardinalPresentable κ lam hlam₀ hlamκ
  exact EquifierAccessible.isCardinalAccessibleCategory_equifier κ lam hlam₀ hlamκ _ _

/-- **AccessibleLimits §5.2.1**: copointed-endofunctor coalgebras form an accessible category. -/
theorem isCardinalAccessibleCategory (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory K κ] [L.IsCardinalAccessible κ]
    [HasColimitsOfShape lam.ord.ToType K] [PreservesColimitsOfShape lam.ord.ToType L] :
    IsCardinalAccessibleCategory (Coalgebra L ε) κ := by
  let _ := isCardinalAccessibleCategory_counitEquifier L ε κ lam hlam₀ hlamκ
  exact (counitEquifierEquivalence L ε).symm.isCardinalAccessibleCategory κ

/-- Presentability in the counit-equifier model is detected in the base category. -/
theorem isCardinalPresentable_counitEquifier_iff (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    (X : (counitEquifier L ε).FullSubcategory)
    [IsCardinalAccessibleCategory K κ] [L.IsCardinalAccessible κ]
    [HasColimitsOfShape lam.ord.ToType K] [PreservesColimitsOfShape lam.ord.ToType L] :
    IsCardinalPresentable X κ ↔ IsCardinalPresentable X.obj.obj κ := by
  let _ : IsCardinalAccessibleCategory (Inserter (𝟭 K) L) κ :=
    Inserter.Accessible.isCardinalAccessibleCategory_inserter κ lam hlam₀ hlamκ
  let _ : (Inserter.proj (𝟭 K) L).PreservesCardinalPresentable κ :=
    Inserter.Accessible.proj_preservesCardinalPresentable κ lam hlam₀ hlamκ
  calc
    IsCardinalPresentable X κ ↔ IsCardinalPresentable X.obj κ :=
      EquifierAccessible.isCardinalPresentable_equifier_iff κ lam hlam₀ hlamκ _ _ X
    _ ↔ IsCardinalPresentable X.obj.obj κ :=
      Inserter.Accessible.isCardinalPresentable_inserter_iff κ lam hlam₀ hlamκ X.obj

/-- A copointed-endofunctor coalgebra is presentable exactly when its underlying object is. -/
theorem isCardinalPresentable_iff (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (X : Coalgebra L ε)
    [IsCardinalAccessibleCategory K κ] [L.IsCardinalAccessible κ]
    [HasColimitsOfShape lam.ord.ToType K] [PreservesColimitsOfShape lam.ord.ToType L] :
    IsCardinalPresentable X κ ↔ IsCardinalPresentable ((forget L ε).obj X) κ := by
  let _ : (toCounitEquifier L ε).IsEquivalence :=
    (counitEquifierEquivalence L ε).isEquivalence_functor
  calc
    IsCardinalPresentable X κ ↔ IsCardinalPresentable ((toCounitEquifier L ε).obj X) κ :=
      (isCardinalPresentable_iff_of_isEquivalence X κ (toCounitEquifier L ε)).symm
    _ ↔ IsCardinalPresentable ((forget L ε).obj X) κ :=
      isCardinalPresentable_counitEquifier_iff L ε κ lam hlam₀ hlamκ _

/-- Copointed-endofunctor coalgebras have every chain colimit that their base category has. -/
instance hasColimitsOfShape_ord (lam : Cardinal.{w}) [HasColimitsOfShape lam.ord.ToType K] :
    HasColimitsOfShape lam.ord.ToType (Coalgebra L ε) := by
  let _ : (toCounitEquifier L ε).IsEquivalence :=
    (counitEquifierEquivalence L ε).isEquivalence_functor
  let _ : HasColimitsOfShape lam.ord.ToType (counitEquifier L ε).FullSubcategory := by
    rw [counitEquifier]
    infer_instance
  exact Adjunction.hasColimitsOfShape_of_equivalence (toCounitEquifier L ε)

/-- The forgetful functor from copointed-endofunctor coalgebras preserves filtered colimits. -/
instance forget_isCardinalAccessible (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory K κ] : (forget L ε).IsCardinalAccessible κ := by
  let _ : (toCounitEquifier L ε).IsEquivalence :=
    (counitEquifierEquivalence L ε).isEquivalence_functor
  rw [← toCounitEquifier_comp_forget L ε]
  refine ⟨fun J _ _ => ?_⟩
  have := HasCardinalFilteredColimits.hasColimitsOfShape K κ J
  have := (Inserter.proj (𝟭 K) L).preservesColimitsOfShape_of_isCardinalAccessible κ J
  let _ : PreservesColimitsOfShape J (counitEquifier L ε).ι := by
    rw [counitEquifier]
    infer_instance
  infer_instance

/-- The forgetful functor from copointed-endofunctor coalgebras preserves chain colimits. -/
instance forget_preservesColimitsOfShape_ord (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType K] :
    PreservesColimitsOfShape lam.ord.ToType (forget L ε) := by
  let _ : (toCounitEquifier L ε).IsEquivalence :=
    (counitEquifierEquivalence L ε).isEquivalence_functor
  let _ : PreservesColimitsOfShape lam.ord.ToType (counitEquifier L ε).ι := by
    rw [counitEquifier]
    infer_instance
  rw [← toCounitEquifier_comp_forget L ε]
  infer_instance

end CopointedEndofunctor.Coalgebra

namespace Comonad

variable (T : Comonad K)

/-- The joint-equifier model of comonad coalgebras is accessible. -/
theorem isCardinalAccessibleCategory_coalgebraEquifier
    (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory K κ] [(T : K ⥤ K).IsCardinalAccessible κ]
    [HasColimitsOfShape lam.ord.ToType K]
    [PreservesColimitsOfShape lam.ord.ToType (T : K ⥤ K)] :
    IsCardinalAccessibleCategory (coalgebraEquifier T).FullSubcategory κ := by
  let _ : IsCardinalAccessibleCategory (Inserter (𝟭 K) (T : K ⥤ K)) κ :=
    Inserter.Accessible.isCardinalAccessibleCategory_inserter κ lam hlam₀ hlamκ
  let _ : (Inserter.proj (𝟭 K) (T : K ⥤ K)).PreservesCardinalPresentable κ :=
    Inserter.Accessible.proj_preservesCardinalPresentable κ lam hlam₀ hlamκ
  let _ : ∀ b, (coalgebraSource T b).IsCardinalAccessible κ := fun b => by
    cases b <;> exact Inserter.Accessible.proj_isCardinalAccessible κ
  let _ : ∀ b, (coalgebraSource T b).PreservesCardinalPresentable κ := fun b => by
    cases b <;> exact Inserter.Accessible.proj_preservesCardinalPresentable κ lam hlam₀ hlamκ
  let _ : ∀ b, (coalgebraTarget T b).IsCardinalAccessible κ := fun b => by
    cases b
    · exact Inserter.Accessible.proj_isCardinalAccessible κ
    · change (Inserter.proj (𝟭 K) (T : K ⥤ K) ⋙ (T : K ⥤ K) ⋙
        (T : K ⥤ K)).IsCardinalAccessible κ
      infer_instance
  let _ : ∀ b, PreservesColimitsOfShape lam.ord.ToType (coalgebraSource T b) := fun b => by
    cases b <;> change PreservesColimitsOfShape lam.ord.ToType
      (Inserter.proj (𝟭 K) (T : K ⥤ K)) <;> infer_instance
  let _ : ∀ b, PreservesColimitsOfShape lam.ord.ToType (coalgebraTarget T b) := fun b => by
    cases b
    · change PreservesColimitsOfShape lam.ord.ToType
        (Inserter.proj (𝟭 K) (T : K ⥤ K))
      infer_instance
    · change PreservesColimitsOfShape lam.ord.ToType
        (Inserter.proj (𝟭 K) (T : K ⥤ K) ⋙ (T : K ⥤ K) ⋙ (T : K ⥤ K))
      infer_instance
  exact JointEquifierAccessible.isCardinalAccessibleCategory_jointEquifier
    κ lam hlam₀ hlamκ (hasCardinalLT_of_finite _ _ (hlam₀.trans hlamκ.le)) _ _

/-- **AccessibleLimits §5.2.1**: Eilenberg–Moore coalgebras for a comonad form an accessible
category. -/
theorem isCardinalAccessibleCategory (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory K κ] [(T : K ⥤ K).IsCardinalAccessible κ]
    [HasColimitsOfShape lam.ord.ToType K]
    [PreservesColimitsOfShape lam.ord.ToType (T : K ⥤ K)] :
    IsCardinalAccessibleCategory T.Coalgebra κ := by
  let _ := isCardinalAccessibleCategory_coalgebraEquifier T κ lam hlam₀ hlamκ
  exact (coalgebraEquifierEquivalence T).symm.isCardinalAccessibleCategory κ

/-- Presentability in the comonad joint-equifier model is detected in the base category. -/
theorem isCardinalPresentable_coalgebraEquifier_iff
    (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    (X : (coalgebraEquifier T).FullSubcategory)
    [IsCardinalAccessibleCategory K κ] [(T : K ⥤ K).IsCardinalAccessible κ]
    [HasColimitsOfShape lam.ord.ToType K]
    [PreservesColimitsOfShape lam.ord.ToType (T : K ⥤ K)] :
    IsCardinalPresentable X κ ↔ IsCardinalPresentable X.obj.obj κ := by
  let _ : IsCardinalAccessibleCategory (Inserter (𝟭 K) (T : K ⥤ K)) κ :=
    Inserter.Accessible.isCardinalAccessibleCategory_inserter κ lam hlam₀ hlamκ
  let _ : (Inserter.proj (𝟭 K) (T : K ⥤ K)).PreservesCardinalPresentable κ :=
    Inserter.Accessible.proj_preservesCardinalPresentable κ lam hlam₀ hlamκ
  let _ : ∀ b, (coalgebraSource T b).IsCardinalAccessible κ := fun b => by
    cases b <;> exact Inserter.Accessible.proj_isCardinalAccessible κ
  let _ : ∀ b, (coalgebraSource T b).PreservesCardinalPresentable κ := fun b => by
    cases b <;> exact Inserter.Accessible.proj_preservesCardinalPresentable κ lam hlam₀ hlamκ
  let _ : ∀ b, (coalgebraTarget T b).IsCardinalAccessible κ := fun b => by
    cases b
    · exact Inserter.Accessible.proj_isCardinalAccessible κ
    · change (Inserter.proj (𝟭 K) (T : K ⥤ K) ⋙ (T : K ⥤ K) ⋙
        (T : K ⥤ K)).IsCardinalAccessible κ
      infer_instance
  let _ : ∀ b, PreservesColimitsOfShape lam.ord.ToType (coalgebraSource T b) := fun b => by
    cases b <;> change PreservesColimitsOfShape lam.ord.ToType
      (Inserter.proj (𝟭 K) (T : K ⥤ K)) <;> infer_instance
  let _ : ∀ b, PreservesColimitsOfShape lam.ord.ToType (coalgebraTarget T b) := fun b => by
    cases b
    · change PreservesColimitsOfShape lam.ord.ToType
        (Inserter.proj (𝟭 K) (T : K ⥤ K))
      infer_instance
    · change PreservesColimitsOfShape lam.ord.ToType
        (Inserter.proj (𝟭 K) (T : K ⥤ K) ⋙ (T : K ⥤ K) ⋙ (T : K ⥤ K))
      infer_instance
  calc
    IsCardinalPresentable X κ ↔ IsCardinalPresentable X.obj κ :=
      JointEquifierAccessible.isCardinalPresentable_jointEquifier_iff
        κ lam hlam₀ hlamκ (hasCardinalLT_of_finite _ _ (hlam₀.trans hlamκ.le)) _ _ X
    _ ↔ IsCardinalPresentable X.obj.obj κ :=
      Inserter.Accessible.isCardinalPresentable_inserter_iff κ lam hlam₀ hlamκ X.obj

/-- A comonad coalgebra is presentable exactly when its underlying object is. -/
theorem isCardinalPresentable_iff (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (X : T.Coalgebra)
    [IsCardinalAccessibleCategory K κ] [(T : K ⥤ K).IsCardinalAccessible κ]
    [HasColimitsOfShape lam.ord.ToType K]
    [PreservesColimitsOfShape lam.ord.ToType (T : K ⥤ K)] :
    IsCardinalPresentable X κ ↔ IsCardinalPresentable (T.forget.obj X) κ := by
  let _ : (toCoalgebraEquifier T).IsEquivalence :=
    (coalgebraEquifierEquivalence T).isEquivalence_functor
  calc
    IsCardinalPresentable X κ ↔ IsCardinalPresentable ((toCoalgebraEquifier T).obj X) κ :=
      (isCardinalPresentable_iff_of_isEquivalence X κ (toCoalgebraEquifier T)).symm
    _ ↔ IsCardinalPresentable (T.forget.obj X) κ :=
      isCardinalPresentable_coalgebraEquifier_iff T κ lam hlam₀ hlamκ _

/-- Comonad coalgebras have every chain colimit that their base category has. -/
instance hasColimitsOfShape_ord (lam : Cardinal.{w}) [HasColimitsOfShape lam.ord.ToType K] :
    HasColimitsOfShape lam.ord.ToType T.Coalgebra := by
  let _ : (toCoalgebraEquifier T).IsEquivalence :=
    (coalgebraEquifierEquivalence T).isEquivalence_functor
  let _ : ∀ b, PreservesColimitsOfShape lam.ord.ToType (coalgebraSource T b) := fun b => by
    cases b <;> change PreservesColimitsOfShape lam.ord.ToType
      (Inserter.proj (𝟭 K) (T : K ⥤ K)) <;> infer_instance
  let _ : HasColimitsOfShape lam.ord.ToType (coalgebraEquifier T).FullSubcategory := by
    rw [coalgebraEquifier]
    infer_instance
  exact Adjunction.hasColimitsOfShape_of_equivalence (toCoalgebraEquifier T)

/-- The forgetful functor from comonad coalgebras preserves filtered colimits. -/
instance forget_isCardinalAccessible (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory K κ] : T.forget.IsCardinalAccessible κ := by
  let _ : (toCoalgebraEquifier T).IsEquivalence :=
    (coalgebraEquifierEquivalence T).isEquivalence_functor
  rw [← toCoalgebraEquifier_comp_forget T]
  refine ⟨fun J _ _ => ?_⟩
  have := HasCardinalFilteredColimits.hasColimitsOfShape K κ J
  have := (Inserter.proj (𝟭 K) (T : K ⥤ K)).preservesColimitsOfShape_of_isCardinalAccessible κ J
  let _ : ∀ b, PreservesColimitsOfShape J (coalgebraSource T b) := fun b => by
    cases b <;> change PreservesColimitsOfShape J (Inserter.proj (𝟭 K) (T : K ⥤ K)) <;>
      exact this
  let _ : PreservesColimitsOfShape J (coalgebraEquifier T).ι := by
    rw [coalgebraEquifier]
    infer_instance
  infer_instance

/-- The forgetful functor from comonad coalgebras preserves chain colimits. -/
instance forget_preservesColimitsOfShape_ord (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType K] :
    PreservesColimitsOfShape lam.ord.ToType T.forget := by
  let _ : (toCoalgebraEquifier T).IsEquivalence :=
    (coalgebraEquifierEquivalence T).isEquivalence_functor
  let _ : ∀ b, PreservesColimitsOfShape lam.ord.ToType (coalgebraSource T b) := fun b => by
    cases b <;> change PreservesColimitsOfShape lam.ord.ToType
      (Inserter.proj (𝟭 K) (T : K ⥤ K)) <;> infer_instance
  let _ : PreservesColimitsOfShape lam.ord.ToType (coalgebraEquifier T).ι := by
    rw [coalgebraEquifier]
    infer_instance
  rw [← toCoalgebraEquifier_comp_forget T]
  infer_instance

end Comonad

section Nonvacuity

attribute [local instance] TauCeti.fact_isRegular_aleph_one

/-- The identity endofunctor on `Type` gives a non-vacuous `(ℵ₁, ℵ₀)` instance of all three main
conclusions: accessibility, chain colimits, and exact presentability. -/
theorem type_identity_endofunctor_coalgebra_nonvacuity :
    IsCardinalAccessibleCategory (Endofunctor.Coalgebra (𝟭 (Type))) (Cardinal.aleph.{0} 1) ∧
      HasColimitsOfShape (Cardinal.aleph0.{0}).ord.ToType
        (Endofunctor.Coalgebra (𝟭 (Type))) ∧
      IsCardinalPresentable
        ({ V := PUnit.{1}, str := 𝟙 PUnit.{1} } : Endofunctor.Coalgebra (𝟭 (Type)))
        (Cardinal.aleph.{0} 1) ∧
      (Endofunctor.Coalgebra.forget (𝟭 (Type))).IsCardinalAccessible (Cardinal.aleph.{0} 1) ∧
      PreservesColimitsOfShape (Cardinal.aleph0.{0}).ord.ToType
        (Endofunctor.Coalgebra.forget (𝟭 (Type))) := by
  have h₀ : Cardinal.aleph0.{0} ≤ Cardinal.aleph0.{0} := le_rfl
  have hκ : Cardinal.aleph0.{0} < Cardinal.aleph.{0} 1 := Cardinal.aleph0_lt_aleph_one
  refine ⟨Endofunctor.Coalgebra.isCardinalAccessibleCategory _ _ _ h₀ hκ, inferInstance,
    (Endofunctor.Coalgebra.isCardinalPresentable_iff _ _ _ h₀ hκ _).2 ?_, inferInstance,
    inferInstance⟩
  apply (Types.isCardinalPresentable_iff _).2
  change HasCardinalLT PUnit.{1} (Cardinal.aleph.{0} 1)
  exact hasCardinalLT_of_finite _ _ hκ.le

/-- The identity copointed endofunctor on `Type` gives a non-vacuous `(ℵ₁, ℵ₀)` instance. -/
theorem type_identity_copointed_nonvacuity :
    IsCardinalAccessibleCategory
        (CopointedEndofunctor.Coalgebra (𝟭 (Type)) (𝟙 (𝟭 (Type)))) (Cardinal.aleph.{0} 1) ∧
      HasColimitsOfShape (Cardinal.aleph0.{0}).ord.ToType
        (CopointedEndofunctor.Coalgebra (𝟭 (Type)) (𝟙 (𝟭 (Type)))) ∧
      IsCardinalPresentable (CopointedEndofunctor.Coalgebra.identity PUnit.{1})
        (Cardinal.aleph.{0} 1) ∧
      (CopointedEndofunctor.Coalgebra.forget (𝟭 (Type)) (𝟙 (𝟭 (Type)))).IsCardinalAccessible
        (Cardinal.aleph.{0} 1) ∧
      PreservesColimitsOfShape (Cardinal.aleph0.{0}).ord.ToType
        (CopointedEndofunctor.Coalgebra.forget (𝟭 (Type)) (𝟙 (𝟭 (Type)))) := by
  have h₀ : Cardinal.aleph0.{0} ≤ Cardinal.aleph0.{0} := le_rfl
  have hκ : Cardinal.aleph0.{0} < Cardinal.aleph.{0} 1 := Cardinal.aleph0_lt_aleph_one
  refine ⟨CopointedEndofunctor.Coalgebra.isCardinalAccessibleCategory _ _ _ _ h₀ hκ,
    inferInstance,
    (CopointedEndofunctor.Coalgebra.isCardinalPresentable_iff _ _ _ _ h₀ hκ _).2 ?_,
    inferInstance, inferInstance⟩
  apply (Types.isCardinalPresentable_iff _).2
  change HasCardinalLT PUnit.{1} (Cardinal.aleph.{0} 1)
  exact hasCardinalLT_of_finite _ _ hκ.le

/-- The identity comonad on `Type` gives a non-vacuous `(ℵ₁, ℵ₀)` instance. -/
theorem type_identity_comonad_nonvacuity :
    IsCardinalAccessibleCategory (Comonad.id (Type)).Coalgebra (Cardinal.aleph.{0} 1) ∧
      HasColimitsOfShape (Cardinal.aleph0.{0}).ord.ToType (Comonad.id (Type)).Coalgebra ∧
      IsCardinalPresentable
        ({ A := PUnit.{1}, a := 𝟙 PUnit.{1},
           counit := by simp [Comonad.id], coassoc := by simp [Comonad.id] } :
          (Comonad.id (Type)).Coalgebra) (Cardinal.aleph.{0} 1) ∧
      (Comonad.id (Type)).forget.IsCardinalAccessible (Cardinal.aleph.{0} 1) ∧
      PreservesColimitsOfShape (Cardinal.aleph0.{0}).ord.ToType (Comonad.id (Type)).forget := by
  have h₀ : Cardinal.aleph0.{0} ≤ Cardinal.aleph0.{0} := le_rfl
  have hκ : Cardinal.aleph0.{0} < Cardinal.aleph.{0} 1 := Cardinal.aleph0_lt_aleph_one
  let _ : ((Comonad.id (Type) : Comonad (Type)) : (Type) ⥤ (Type)).IsCardinalAccessible
      (Cardinal.aleph.{0} 1) := by
    change (𝟭 (Type)).IsCardinalAccessible (Cardinal.aleph.{0} 1)
    infer_instance
  let _ : PreservesColimitsOfShape (Cardinal.aleph0.{0}).ord.ToType
      ((Comonad.id (Type) : Comonad (Type)) : (Type) ⥤ (Type)) := by
    change PreservesColimitsOfShape (Cardinal.aleph0.{0}).ord.ToType (𝟭 (Type))
    infer_instance
  refine ⟨Comonad.isCardinalAccessibleCategory _ _ _ h₀ hκ, inferInstance,
    (Comonad.isCardinalPresentable_iff _ _ _ h₀ hκ _).2 ?_, inferInstance, inferInstance⟩
  apply (Types.isCardinalPresentable_iff _).2
  change HasCardinalLT PUnit.{1} (Cardinal.aleph.{0} 1)
  exact hasCardinalLT_of_finite _ _ hκ.le

end Nonvacuity

section CardinalFree

namespace Endofunctor.Coalgebra

variable (T : K ⥤ K)

/-- **AccessibleLimits §6.1.1**: coalgebras for an accessible endofunctor form an
accessible category. -/
theorem isAccessibleCategory [IsAccessibleCategory.{w} K]
    [T.IsAccessible.{w}] : IsAccessibleCategory.{w} (Coalgebra T) := by
  obtain ⟨κ₀, _, hK₀, -, hT₀, -⟩ :=
    IsCardinalAccessibleCategory.uniformization_of_small (fun _ : Fin 1 => T)
  let _ : IsCardinalAccessibleCategory K κ₀ := hK₀
  let _ : T.IsCardinalAccessible κ₀ := hT₀ 0
  let _ : HasColimitsOfShape κ₀.ord.ToType K :=
    HasCardinalFilteredColimits.hasColimitsOfShape K κ₀ κ₀.ord.ToType
  let _ : PreservesColimitsOfShape κ₀.ord.ToType T :=
    T.preservesColimitsOfShape_of_isCardinalAccessible κ₀ κ₀.ord.ToType
  obtain ⟨κ, _, hκ₀κ, -⟩ := Cardinal.SharplyLT.exists_of_pair κ₀ κ₀
  let _ : IsCardinalAccessibleCategory K κ := hκ₀κ.isCardinalAccessibleCategory K
  let _ : T.IsCardinalAccessible κ :=
    Functor.isCardinalAccessible_of_le T hκ₀κ.le
  exact ⟨κ, inferInstance, isCardinalAccessibleCategory T κ κ₀
    (Cardinal.IsRegular.aleph0_le (Fact.out : κ₀.IsRegular)) hκ₀κ.lt⟩

end Endofunctor.Coalgebra

namespace Endofunctor.Coalgebra

variable (T : K ⥤ K)

/-- The forgetful functor from coalgebras for an accessible endofunctor is accessible. -/
theorem forget_isAccessible [IsAccessibleCategory.{w} K]
    [T.IsAccessible.{w}] : (forget T).IsAccessible.{w} := by
  obtain ⟨κ₀, _, hK₀, -, hT₀, -⟩ :=
    IsCardinalAccessibleCategory.uniformization_of_small (fun _ : Fin 1 => T)
  let _ : IsCardinalAccessibleCategory K κ₀ := hK₀
  let _ : T.IsCardinalAccessible κ₀ := hT₀ 0
  let _ : HasColimitsOfShape κ₀.ord.ToType K :=
    HasCardinalFilteredColimits.hasColimitsOfShape K κ₀ κ₀.ord.ToType
  let _ : PreservesColimitsOfShape κ₀.ord.ToType T :=
    T.preservesColimitsOfShape_of_isCardinalAccessible κ₀ κ₀.ord.ToType
  obtain ⟨κ, _, hκ₀κ, -⟩ := Cardinal.SharplyLT.exists_of_pair κ₀ κ₀
  let _ : IsCardinalAccessibleCategory K κ := hκ₀κ.isCardinalAccessibleCategory K
  let _ : T.IsCardinalAccessible κ :=
    Functor.isCardinalAccessible_of_le T hκ₀κ.le
  exact Functor.isAccessible_of_isCardinalAccessible (forget T) κ

end Endofunctor.Coalgebra

namespace CopointedEndofunctor.Coalgebra

variable (L : K ⥤ K) (ε : L ⟶ 𝟭 K)

/-- **AccessibleLimits §6.1.1**: coalgebras for an accessible copointed endofunctor form an
accessible category. -/
theorem isAccessibleCategory [IsAccessibleCategory.{w} K]
    [(L).IsAccessible.{w}] : IsAccessibleCategory.{w} (Coalgebra L ε) := by
  obtain ⟨κ₀, _, hK₀, -, hT₀, -⟩ :=
    IsCardinalAccessibleCategory.uniformization_of_small (fun _ : Fin 1 => L)
  let _ : IsCardinalAccessibleCategory K κ₀ := hK₀
  let _ : (L).IsCardinalAccessible κ₀ := hT₀ 0
  let _ : HasColimitsOfShape κ₀.ord.ToType K :=
    HasCardinalFilteredColimits.hasColimitsOfShape K κ₀ κ₀.ord.ToType
  let _ : PreservesColimitsOfShape κ₀.ord.ToType (L) :=
    (L).preservesColimitsOfShape_of_isCardinalAccessible κ₀ κ₀.ord.ToType
  obtain ⟨κ, _, hκ₀κ, -⟩ := Cardinal.SharplyLT.exists_of_pair κ₀ κ₀
  let _ : IsCardinalAccessibleCategory K κ := hκ₀κ.isCardinalAccessibleCategory K
  let _ : (L).IsCardinalAccessible κ :=
    Functor.isCardinalAccessible_of_le (L) hκ₀κ.le
  exact ⟨κ, inferInstance, isCardinalAccessibleCategory L ε κ κ₀
    (Cardinal.IsRegular.aleph0_le (Fact.out : κ₀.IsRegular)) hκ₀κ.lt⟩

end CopointedEndofunctor.Coalgebra

namespace CopointedEndofunctor.Coalgebra

variable (L : K ⥤ K) (ε : L ⟶ 𝟭 K)

/-- The forgetful functor from coalgebras for an accessible copointed endofunctor is accessible. -/
theorem forget_isAccessible [IsAccessibleCategory.{w} K]
    [(L).IsAccessible.{w}] : (forget L ε).IsAccessible.{w} := by
  obtain ⟨κ₀, _, hK₀, -, hT₀, -⟩ :=
    IsCardinalAccessibleCategory.uniformization_of_small (fun _ : Fin 1 => L)
  let _ : IsCardinalAccessibleCategory K κ₀ := hK₀
  let _ : (L).IsCardinalAccessible κ₀ := hT₀ 0
  let _ : HasColimitsOfShape κ₀.ord.ToType K :=
    HasCardinalFilteredColimits.hasColimitsOfShape K κ₀ κ₀.ord.ToType
  let _ : PreservesColimitsOfShape κ₀.ord.ToType (L) :=
    (L).preservesColimitsOfShape_of_isCardinalAccessible κ₀ κ₀.ord.ToType
  obtain ⟨κ, _, hκ₀κ, -⟩ := Cardinal.SharplyLT.exists_of_pair κ₀ κ₀
  let _ : IsCardinalAccessibleCategory K κ := hκ₀κ.isCardinalAccessibleCategory K
  let _ : (L).IsCardinalAccessible κ :=
    Functor.isCardinalAccessible_of_le (L) hκ₀κ.le
  exact Functor.isAccessible_of_isCardinalAccessible (forget L ε) κ

end CopointedEndofunctor.Coalgebra

namespace Comonad

variable (T : Comonad K)

/-- **AccessibleLimits §6.1.1**: Eilenberg–Moore coalgebras for an accessible comonad form an
accessible category. -/
theorem isAccessibleCategory [IsAccessibleCategory.{w} K]
    [(T : K ⥤ K).IsAccessible.{w}] : IsAccessibleCategory.{w} (T.Coalgebra) := by
  obtain ⟨κ₀, _, hK₀, -, hT₀, -⟩ :=
    IsCardinalAccessibleCategory.uniformization_of_small (fun _ : Fin 1 => (T : K ⥤ K))
  let _ : IsCardinalAccessibleCategory K κ₀ := hK₀
  let _ : (T : K ⥤ K).IsCardinalAccessible κ₀ := hT₀ 0
  let _ : HasColimitsOfShape κ₀.ord.ToType K :=
    HasCardinalFilteredColimits.hasColimitsOfShape K κ₀ κ₀.ord.ToType
  let _ : PreservesColimitsOfShape κ₀.ord.ToType (T : K ⥤ K) :=
    (T : K ⥤ K).preservesColimitsOfShape_of_isCardinalAccessible κ₀ κ₀.ord.ToType
  obtain ⟨κ, _, hκ₀κ, -⟩ := Cardinal.SharplyLT.exists_of_pair κ₀ κ₀
  let _ : IsCardinalAccessibleCategory K κ := hκ₀κ.isCardinalAccessibleCategory K
  let _ : (T : K ⥤ K).IsCardinalAccessible κ :=
    Functor.isCardinalAccessible_of_le (T : K ⥤ K) hκ₀κ.le
  exact ⟨κ, inferInstance, isCardinalAccessibleCategory T κ κ₀
    (Cardinal.IsRegular.aleph0_le (Fact.out : κ₀.IsRegular)) hκ₀κ.lt⟩

end Comonad

namespace Comonad

variable (T : Comonad K)

/-- The forgetful functor from Eilenberg–Moore coalgebras for an accessible comonad is
accessible. -/
theorem isLocallyPresentable [IsLocallyPresentable.{w} K]
    [(T : K ⥤ K).IsAccessible.{w}] : IsLocallyPresentable.{w} T.Coalgebra := by
  let _ : IsAccessibleCategory.{w} T.Coalgebra := T.isAccessibleCategory
  let _ : HasColimitsOfSize.{w, w} T.Coalgebra :=
    ⟨fun _ _ => ⟨fun D => Comonad.hasColimit_of_comp_forget_hasColimit D⟩⟩
  obtain ⟨κ, _, hκ⟩ := IsAccessibleCategory.exists_cardinal.{w} T.Coalgebra
  let _ : IsCardinalAccessibleCategory T.Coalgebra κ := hκ
  exact ⟨κ, inferInstance, IsCardinalLocallyPresentable.mk⟩

/-- The forgetful functor from Eilenberg–Moore coalgebras for an accessible comonad is
accessible. -/
theorem forget_isAccessible [IsAccessibleCategory.{w} K]
    [(T : K ⥤ K).IsAccessible.{w}] : (T.forget).IsAccessible.{w} := by
  obtain ⟨κ₀, _, hK₀, -, hT₀, -⟩ :=
    IsCardinalAccessibleCategory.uniformization_of_small (fun _ : Fin 1 => (T : K ⥤ K))
  let _ : IsCardinalAccessibleCategory K κ₀ := hK₀
  let _ : (T : K ⥤ K).IsCardinalAccessible κ₀ := hT₀ 0
  let _ : HasColimitsOfShape κ₀.ord.ToType K :=
    HasCardinalFilteredColimits.hasColimitsOfShape K κ₀ κ₀.ord.ToType
  let _ : PreservesColimitsOfShape κ₀.ord.ToType (T : K ⥤ K) :=
    (T : K ⥤ K).preservesColimitsOfShape_of_isCardinalAccessible κ₀ κ₀.ord.ToType
  obtain ⟨κ, _, hκ₀κ, -⟩ := Cardinal.SharplyLT.exists_of_pair κ₀ κ₀
  let _ : IsCardinalAccessibleCategory K κ := hκ₀κ.isCardinalAccessibleCategory K
  let _ : (T : K ⥤ K).IsCardinalAccessible κ :=
    Functor.isCardinalAccessible_of_le (T : K ⥤ K) hκ₀κ.le
  exact Functor.isAccessible_of_isCardinalAccessible (T.forget) κ

end Comonad

end CardinalFree

end CategoryTheory
