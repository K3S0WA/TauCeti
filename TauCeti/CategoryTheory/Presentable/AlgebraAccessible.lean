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
public import TauCeti.CategoryTheory.Presentable.AccessibleLimits

import Mathlib.CategoryTheory.Presentable.Uniformization
/-!
# Accessible categories of algebras

This file proves AccessibleLimits §5.2.2. Under the `(κ, lam)` hypotheses, algebras for an
endofunctor, a pointed endofunctor, and a monad form `κ`-accessible categories with colimits
of `lam`-chains. In each case presentability is detected exactly by the forgetful functor, which
also preserves `κ`-filtered colimits and colimits of `lam`-chains.

The endofunctor case is the inserter of the endofunctor and the identity. The pointed case is
its unit equifier, and the monad case is the joint equifier of the unit and associativity
pairs. Accessibility and presentability are transported through the explicit equivalences from
`AlgebraEquifiers`. Chain colimits are transported separately; they are not inferred from
accessibility. Preservation of presentable objects by the endofunctor is used both for the
inserter and for the associativity source `U ⋙ T ⋙ T`.

The final section gives named non-vacuity checks for the identity structures on `Type` at
`(ℵ₁, ℵ₀)`.
-/

@[expose] public section

namespace CategoryTheory

open Limits

universe w v u

variable {K : Type u} [Category.{v} K]

namespace Endofunctor.Algebra

variable (T : K ⥤ K)

/-- **AccessibleLimits §5.2.2**: algebras for an accessible endofunctor form an accessible
category under the roadmap's `(κ, lam)` hypotheses. -/
theorem isCardinalAccessibleCategory (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory K κ] [T.IsCardinalAccessible κ]
    [T.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [PreservesColimitsOfShape lam.ord.ToType T] :
    IsCardinalAccessibleCategory (Algebra T) κ := by
  let _ : IsCardinalAccessibleCategory (Inserter T (𝟭 K)) κ :=
    Inserter.Accessible.isCardinalAccessibleCategory_inserter κ lam hlam₀ hlamκ
  exact (inserterEquivalence T).symm.isCardinalAccessibleCategory κ

/-- An algebra for an endofunctor is presentable exactly when its underlying object is. -/
theorem isCardinalPresentable_iff (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (X : Algebra T)
    [IsCardinalAccessibleCategory K κ] [T.IsCardinalAccessible κ]
    [T.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [PreservesColimitsOfShape lam.ord.ToType T] :
    IsCardinalPresentable X κ ↔ IsCardinalPresentable ((forget T).obj X) κ := by
  let _ : (toInserter T).IsEquivalence := (inserterEquivalence T).isEquivalence_functor
  calc
    IsCardinalPresentable X κ ↔ IsCardinalPresentable ((toInserter T).obj X) κ :=
      (isCardinalPresentable_iff_of_isEquivalence X κ (toInserter T)).symm
    _ ↔ IsCardinalPresentable ((toInserter T).obj X).obj κ :=
      Inserter.Accessible.isCardinalPresentable_inserter_iff κ lam hlam₀ hlamκ _
    _ ↔ IsCardinalPresentable ((forget T).obj X) κ := Iff.rfl

/-- Algebras for an endofunctor have every chain colimit that their base category has. -/
instance hasColimitsOfShape_ord (lam : Cardinal.{w}) [HasColimitsOfShape lam.ord.ToType K]
    [PreservesColimitsOfShape lam.ord.ToType T] :
    HasColimitsOfShape lam.ord.ToType (Algebra T) := by
  let _ : (toInserter T).IsEquivalence := (inserterEquivalence T).isEquivalence_functor
  exact Adjunction.hasColimitsOfShape_of_equivalence (toInserter T)

/-- The forgetful functor from endofunctor algebras preserves filtered colimits. -/
instance forget_isCardinalAccessible (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits K κ] [T.IsCardinalAccessible κ] :
    (forget T).IsCardinalAccessible κ := by
  let _ : (toInserter T).IsEquivalence := (inserterEquivalence T).isEquivalence_functor
  rw [← toInserter_comp_proj T]
  infer_instance

/-- The forgetful functor from endofunctor algebras preserves every chain colimit existing in
the base category. -/
instance forget_preservesColimitsOfShape_ord (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType K] [PreservesColimitsOfShape lam.ord.ToType T] :
    PreservesColimitsOfShape lam.ord.ToType (forget T) := by
  let _ : (toInserter T).IsEquivalence := (inserterEquivalence T).isEquivalence_functor
  rw [← toInserter_comp_proj T]
  infer_instance

/-- The canonical comparison between the carrier of a chain colimit and the colimit of carriers.
This is a downstream consumer of forgetful chain-colimit preservation. -/
noncomputable def forgetColimitIso (lam : Cardinal.{w}) [HasColimitsOfShape lam.ord.ToType K]
    [PreservesColimitsOfShape lam.ord.ToType T] (D : lam.ord.ToType ⥤ Algebra T) :
    (forget T).obj (colimit D) ≅ colimit (D ⋙ forget T) :=
  preservesColimitIso (forget T) D

@[simp]
lemma underlying_ι_comp_forgetColimitIso_hom (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType K] [PreservesColimitsOfShape lam.ord.ToType T]
    (D : lam.ord.ToType ⥤ Algebra T) (j : lam.ord.ToType) :
    (colimit.ι D j).f ≫ (forgetColimitIso T lam D).hom = colimit.ι (D ⋙ forget T) j :=
  ι_preservesColimitIso_hom (forget T) D j

end Endofunctor.Algebra

namespace PointedEndofunctor.Algebra

variable (R : K ⥤ K) (η : 𝟭 K ⟶ R)

/-- The unit-equifier model of pointed-endofunctor algebras is accessible. -/
theorem isCardinalAccessibleCategory_unitEquifier (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory K κ] [R.IsCardinalAccessible κ]
    [R.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [PreservesColimitsOfShape lam.ord.ToType R] :
    IsCardinalAccessibleCategory (unitEquifier R η).FullSubcategory κ := by
  let _ : IsCardinalAccessibleCategory (Inserter R (𝟭 K)) κ :=
    Inserter.Accessible.isCardinalAccessibleCategory_inserter κ lam hlam₀ hlamκ
  let _ : (Inserter.proj R (𝟭 K)).PreservesCardinalPresentable κ :=
    Inserter.Accessible.proj_preservesCardinalPresentable κ lam hlam₀ hlamκ
  exact EquifierAccessible.isCardinalAccessibleCategory_equifier κ lam hlam₀ hlamκ _ _

/-- **AccessibleLimits §5.2.2**: pointed-endofunctor algebras form an accessible category. -/
theorem isCardinalAccessibleCategory (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory K κ] [R.IsCardinalAccessible κ]
    [R.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [PreservesColimitsOfShape lam.ord.ToType R] :
    IsCardinalAccessibleCategory (Algebra R η) κ := by
  let _ := isCardinalAccessibleCategory_unitEquifier R η κ lam hlam₀ hlamκ
  exact (unitEquifierEquivalence R η).symm.isCardinalAccessibleCategory κ

/-- Presentability in the unit-equifier model is detected in the base category. -/
theorem isCardinalPresentable_unitEquifier_iff (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    (X : (unitEquifier R η).FullSubcategory)
    [IsCardinalAccessibleCategory K κ] [R.IsCardinalAccessible κ]
    [R.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [PreservesColimitsOfShape lam.ord.ToType R] :
    IsCardinalPresentable X κ ↔ IsCardinalPresentable X.obj.obj κ := by
  let _ : IsCardinalAccessibleCategory (Inserter R (𝟭 K)) κ :=
    Inserter.Accessible.isCardinalAccessibleCategory_inserter κ lam hlam₀ hlamκ
  let _ : (Inserter.proj R (𝟭 K)).PreservesCardinalPresentable κ :=
    Inserter.Accessible.proj_preservesCardinalPresentable κ lam hlam₀ hlamκ
  calc
    IsCardinalPresentable X κ ↔ IsCardinalPresentable X.obj κ :=
      EquifierAccessible.isCardinalPresentable_equifier_iff κ lam hlam₀ hlamκ _ _ X
    _ ↔ IsCardinalPresentable X.obj.obj κ :=
      Inserter.Accessible.isCardinalPresentable_inserter_iff κ lam hlam₀ hlamκ X.obj

/-- A pointed-endofunctor algebra is presentable exactly when its underlying object is. -/
theorem isCardinalPresentable_iff (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (X : Algebra R η)
    [IsCardinalAccessibleCategory K κ] [R.IsCardinalAccessible κ]
    [R.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [PreservesColimitsOfShape lam.ord.ToType R] :
    IsCardinalPresentable X κ ↔ IsCardinalPresentable ((forget R η).obj X) κ := by
  let _ : (toUnitEquifier R η).IsEquivalence :=
    (unitEquifierEquivalence R η).isEquivalence_functor
  calc
    IsCardinalPresentable X κ ↔ IsCardinalPresentable ((toUnitEquifier R η).obj X) κ :=
      (isCardinalPresentable_iff_of_isEquivalence X κ (toUnitEquifier R η)).symm
    _ ↔ IsCardinalPresentable ((forget R η).obj X) κ :=
      isCardinalPresentable_unitEquifier_iff R η κ lam hlam₀ hlamκ _

/-- Pointed-endofunctor algebras have every chain colimit that their base category has. -/
instance hasColimitsOfShape_ord (lam : Cardinal.{w}) [HasColimitsOfShape lam.ord.ToType K]
    [PreservesColimitsOfShape lam.ord.ToType R] :
    HasColimitsOfShape lam.ord.ToType (Algebra R η) := by
  let _ : (toUnitEquifier R η).IsEquivalence :=
    (unitEquifierEquivalence R η).isEquivalence_functor
  let _ : HasColimitsOfShape lam.ord.ToType (unitEquifier R η).FullSubcategory := by
    rw [unitEquifier]
    infer_instance
  exact Adjunction.hasColimitsOfShape_of_equivalence (toUnitEquifier R η)

/-- The forgetful functor from pointed-endofunctor algebras preserves filtered colimits. -/
instance forget_isCardinalAccessible (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits K κ] [R.IsCardinalAccessible κ] :
    (forget R η).IsCardinalAccessible κ := by
  let _ : (toUnitEquifier R η).IsEquivalence :=
    (unitEquifierEquivalence R η).isEquivalence_functor
  rw [← toUnitEquifier_comp_forget R η]
  refine ⟨fun J _ _ => ?_⟩
  have := HasCardinalFilteredColimits.hasColimitsOfShape K κ J
  have := (Inserter.proj R (𝟭 K)).preservesColimitsOfShape_of_isCardinalAccessible κ J
  have := Inserter.Accessible.hasCardinalFilteredColimits_inserter (F := R) (G := 𝟭 K) κ
  have := HasCardinalFilteredColimits.hasColimitsOfShape (Inserter R (𝟭 K)) κ J
  let _ : PreservesColimitsOfShape J (unitEquifier R η).ι := by
    rw [unitEquifier]
    infer_instance
  infer_instance

/-- The forgetful functor from pointed-endofunctor algebras preserves chain colimits. -/
instance forget_preservesColimitsOfShape_ord (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType K] [PreservesColimitsOfShape lam.ord.ToType R] :
    PreservesColimitsOfShape lam.ord.ToType (forget R η) := by
  let _ : (toUnitEquifier R η).IsEquivalence :=
    (unitEquifierEquivalence R η).isEquivalence_functor
  let _ : PreservesColimitsOfShape lam.ord.ToType (unitEquifier R η).ι := by
    rw [unitEquifier]
    infer_instance
  rw [← toUnitEquifier_comp_forget R η]
  infer_instance

end PointedEndofunctor.Algebra

namespace Monad

variable (T : Monad K)

/-- The joint-equifier model of monad algebras is accessible. -/
theorem isCardinalAccessibleCategory_algebraEquifier
    (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory K κ] [(T : K ⥤ K).IsCardinalAccessible κ]
    [(T : K ⥤ K).PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K]
    [PreservesColimitsOfShape lam.ord.ToType (T : K ⥤ K)] :
    IsCardinalAccessibleCategory (algebraEquifier T).FullSubcategory κ := by
  let _ : IsCardinalAccessibleCategory (Inserter (T : K ⥤ K) (𝟭 K)) κ :=
    Inserter.Accessible.isCardinalAccessibleCategory_inserter κ lam hlam₀ hlamκ
  let _ : (Inserter.proj (T : K ⥤ K) (𝟭 K)).PreservesCardinalPresentable κ :=
    Inserter.Accessible.proj_preservesCardinalPresentable κ lam hlam₀ hlamκ
  let _ : ∀ b, (algebraSource T b).IsCardinalAccessible κ := fun b => by
    cases b
    · exact Inserter.Accessible.proj_isCardinalAccessible κ
    · change (Inserter.proj (T : K ⥤ K) (𝟭 K) ⋙ (T : K ⥤ K) ⋙
        (T : K ⥤ K)).IsCardinalAccessible κ
      infer_instance
  let _ : ∀ b, (algebraSource T b).PreservesCardinalPresentable κ := fun b => by
    cases b
    · exact Inserter.Accessible.proj_preservesCardinalPresentable κ lam hlam₀ hlamκ
    · change (Inserter.proj (T : K ⥤ K) (𝟭 K) ⋙ (T : K ⥤ K) ⋙
        (T : K ⥤ K)).PreservesCardinalPresentable κ
      infer_instance
  let _ : ∀ b, (algebraTarget T b).IsCardinalAccessible κ := fun b => by
    cases b <;> exact Inserter.Accessible.proj_isCardinalAccessible κ
  let _ : ∀ b, PreservesColimitsOfShape lam.ord.ToType (algebraSource T b) := fun b => by
    cases b
    · change PreservesColimitsOfShape lam.ord.ToType
        (Inserter.proj (T : K ⥤ K) (𝟭 K))
      infer_instance
    · change PreservesColimitsOfShape lam.ord.ToType
        (Inserter.proj (T : K ⥤ K) (𝟭 K) ⋙ (T : K ⥤ K) ⋙ (T : K ⥤ K))
      infer_instance
  let _ : ∀ b, PreservesColimitsOfShape lam.ord.ToType (algebraTarget T b) := fun b => by
    cases b <;> change PreservesColimitsOfShape lam.ord.ToType
      (Inserter.proj (T : K ⥤ K) (𝟭 K)) <;> infer_instance
  exact JointEquifierAccessible.isCardinalAccessibleCategory_jointEquifier
    κ lam hlam₀ hlamκ (hasCardinalLT_of_finite _ _ (hlam₀.trans hlamκ.le)) _ _

/-- **AccessibleLimits §5.2.2**: Eilenberg–Moore algebras for a monad form an accessible
category. -/
theorem isCardinalAccessibleCategory (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory K κ] [(T : K ⥤ K).IsCardinalAccessible κ]
    [(T : K ⥤ K).PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K]
    [PreservesColimitsOfShape lam.ord.ToType (T : K ⥤ K)] :
    IsCardinalAccessibleCategory T.Algebra κ := by
  let _ := isCardinalAccessibleCategory_algebraEquifier T κ lam hlam₀ hlamκ
  exact (algebraEquifierEquivalence T).symm.isCardinalAccessibleCategory κ

/-- Presentability in the monad joint-equifier model is detected in the base category. -/
theorem isCardinalPresentable_algebraEquifier_iff
    (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    (X : (algebraEquifier T).FullSubcategory)
    [IsCardinalAccessibleCategory K κ] [(T : K ⥤ K).IsCardinalAccessible κ]
    [(T : K ⥤ K).PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K]
    [PreservesColimitsOfShape lam.ord.ToType (T : K ⥤ K)] :
    IsCardinalPresentable X κ ↔ IsCardinalPresentable X.obj.obj κ := by
  let _ : IsCardinalAccessibleCategory (Inserter (T : K ⥤ K) (𝟭 K)) κ :=
    Inserter.Accessible.isCardinalAccessibleCategory_inserter κ lam hlam₀ hlamκ
  let _ : (Inserter.proj (T : K ⥤ K) (𝟭 K)).PreservesCardinalPresentable κ :=
    Inserter.Accessible.proj_preservesCardinalPresentable κ lam hlam₀ hlamκ
  let _ : ∀ b, (algebraSource T b).IsCardinalAccessible κ := fun b => by
    cases b
    · exact Inserter.Accessible.proj_isCardinalAccessible κ
    · change (Inserter.proj (T : K ⥤ K) (𝟭 K) ⋙ (T : K ⥤ K) ⋙
        (T : K ⥤ K)).IsCardinalAccessible κ
      infer_instance
  let _ : ∀ b, (algebraSource T b).PreservesCardinalPresentable κ := fun b => by
    cases b
    · exact Inserter.Accessible.proj_preservesCardinalPresentable κ lam hlam₀ hlamκ
    · change (Inserter.proj (T : K ⥤ K) (𝟭 K) ⋙ (T : K ⥤ K) ⋙
        (T : K ⥤ K)).PreservesCardinalPresentable κ
      infer_instance
  let _ : ∀ b, (algebraTarget T b).IsCardinalAccessible κ := fun b => by
    cases b <;> exact Inserter.Accessible.proj_isCardinalAccessible κ
  let _ : ∀ b, PreservesColimitsOfShape lam.ord.ToType (algebraSource T b) := fun b => by
    cases b
    · change PreservesColimitsOfShape lam.ord.ToType
        (Inserter.proj (T : K ⥤ K) (𝟭 K))
      infer_instance
    · change PreservesColimitsOfShape lam.ord.ToType
        (Inserter.proj (T : K ⥤ K) (𝟭 K) ⋙ (T : K ⥤ K) ⋙ (T : K ⥤ K))
      infer_instance
  let _ : ∀ b, PreservesColimitsOfShape lam.ord.ToType (algebraTarget T b) := fun b => by
    cases b <;> change PreservesColimitsOfShape lam.ord.ToType
      (Inserter.proj (T : K ⥤ K) (𝟭 K)) <;> infer_instance
  calc
    IsCardinalPresentable X κ ↔ IsCardinalPresentable X.obj κ :=
      JointEquifierAccessible.isCardinalPresentable_jointEquifier_iff
        κ lam hlam₀ hlamκ (hasCardinalLT_of_finite _ _ (hlam₀.trans hlamκ.le)) _ _ X
    _ ↔ IsCardinalPresentable X.obj.obj κ :=
      Inserter.Accessible.isCardinalPresentable_inserter_iff κ lam hlam₀ hlamκ X.obj

/-- A monad algebra is presentable exactly when its underlying object is. -/
theorem isCardinalPresentable_iff (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (X : T.Algebra)
    [IsCardinalAccessibleCategory K κ] [(T : K ⥤ K).IsCardinalAccessible κ]
    [(T : K ⥤ K).PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K]
    [PreservesColimitsOfShape lam.ord.ToType (T : K ⥤ K)] :
    IsCardinalPresentable X κ ↔ IsCardinalPresentable (T.forget.obj X) κ := by
  let _ : (toAlgebraEquifier T).IsEquivalence :=
    (algebraEquifierEquivalence T).isEquivalence_functor
  calc
    IsCardinalPresentable X κ ↔ IsCardinalPresentable ((toAlgebraEquifier T).obj X) κ :=
      (isCardinalPresentable_iff_of_isEquivalence X κ (toAlgebraEquifier T)).symm
    _ ↔ IsCardinalPresentable (T.forget.obj X) κ :=
      isCardinalPresentable_algebraEquifier_iff T κ lam hlam₀ hlamκ _

/-- Monad algebras have every chain colimit that their base category has. -/
instance hasColimitsOfShape_ord (lam : Cardinal.{w}) [HasColimitsOfShape lam.ord.ToType K]
    [PreservesColimitsOfShape lam.ord.ToType (T : K ⥤ K)] :
    HasColimitsOfShape lam.ord.ToType T.Algebra := by
  let _ : (toAlgebraEquifier T).IsEquivalence :=
    (algebraEquifierEquivalence T).isEquivalence_functor
  let _ : ∀ b, PreservesColimitsOfShape lam.ord.ToType (algebraSource T b) := fun b => by
    cases b
    · change PreservesColimitsOfShape lam.ord.ToType
        (Inserter.proj (T : K ⥤ K) (𝟭 K))
      infer_instance
    · change PreservesColimitsOfShape lam.ord.ToType
        (Inserter.proj (T : K ⥤ K) (𝟭 K) ⋙ (T : K ⥤ K) ⋙ (T : K ⥤ K))
      infer_instance
  let _ : HasColimitsOfShape lam.ord.ToType (algebraEquifier T).FullSubcategory := by
    rw [algebraEquifier]
    infer_instance
  exact Adjunction.hasColimitsOfShape_of_equivalence (toAlgebraEquifier T)

/-- The forgetful functor from monad algebras preserves filtered colimits. -/
instance forget_isCardinalAccessible (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits K κ] [(T : K ⥤ K).IsCardinalAccessible κ] :
    T.forget.IsCardinalAccessible κ := by
  let _ : (toAlgebraEquifier T).IsEquivalence :=
    (algebraEquifierEquivalence T).isEquivalence_functor
  rw [← toAlgebraEquifier_comp_forget T]
  refine ⟨fun J _ _ => ?_⟩
  have := HasCardinalFilteredColimits.hasColimitsOfShape K κ J
  have hproj :=
    (Inserter.proj (T : K ⥤ K) (𝟭 K)).preservesColimitsOfShape_of_isCardinalAccessible κ J
  have := (T : K ⥤ K).preservesColimitsOfShape_of_isCardinalAccessible κ J
  have := Inserter.Accessible.hasCardinalFilteredColimits_inserter
    (F := (T : K ⥤ K)) (G := 𝟭 K) κ
  have := HasCardinalFilteredColimits.hasColimitsOfShape
    (Inserter (T : K ⥤ K) (𝟭 K)) κ J
  let _ : ∀ b, PreservesColimitsOfShape J (algebraSource T b) := fun b => by
    cases b
    · exact hproj
    · change PreservesColimitsOfShape J
        (Inserter.proj (T : K ⥤ K) (𝟭 K) ⋙ (T : K ⥤ K) ⋙ (T : K ⥤ K))
      infer_instance
  let _ : PreservesColimitsOfShape J (algebraEquifier T).ι := by
    rw [algebraEquifier]
    infer_instance
  infer_instance

/-- The forgetful functor from monad algebras preserves chain colimits. -/
instance forget_preservesColimitsOfShape_ord (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType K]
    [PreservesColimitsOfShape lam.ord.ToType (T : K ⥤ K)] :
    PreservesColimitsOfShape lam.ord.ToType T.forget := by
  let _ : (toAlgebraEquifier T).IsEquivalence :=
    (algebraEquifierEquivalence T).isEquivalence_functor
  let _ : ∀ b, PreservesColimitsOfShape lam.ord.ToType (algebraSource T b) := fun b => by
    cases b
    · change PreservesColimitsOfShape lam.ord.ToType
        (Inserter.proj (T : K ⥤ K) (𝟭 K))
      infer_instance
    · change PreservesColimitsOfShape lam.ord.ToType
        (Inserter.proj (T : K ⥤ K) (𝟭 K) ⋙ (T : K ⥤ K) ⋙ (T : K ⥤ K))
      infer_instance
  let _ : PreservesColimitsOfShape lam.ord.ToType (algebraEquifier T).ι := by
    rw [algebraEquifier]
    infer_instance
  rw [← toAlgebraEquifier_comp_forget T]
  infer_instance

end Monad

section Nonvacuity

attribute [local instance] TauCeti.fact_isRegular_aleph_one

/-- The identity endofunctor on `Type` gives a non-vacuous `(ℵ₁, ℵ₀)` instance of all three main
conclusions: accessibility, chain colimits, and exact presentability. -/
theorem type_identity_endofunctor_algebra_nonvacuity :
    IsCardinalAccessibleCategory (Endofunctor.Algebra (𝟭 (Type))) (Cardinal.aleph.{0} 1) ∧
      HasColimitsOfShape (Cardinal.aleph0.{0}).ord.ToType
        (Endofunctor.Algebra (𝟭 (Type))) ∧
      IsCardinalPresentable
        ({ a := PUnit.{1}, str := 𝟙 PUnit.{1} } : Endofunctor.Algebra (𝟭 (Type)))
        (Cardinal.aleph.{0} 1) ∧
      (Endofunctor.Algebra.forget (𝟭 (Type))).IsCardinalAccessible (Cardinal.aleph.{0} 1) ∧
      PreservesColimitsOfShape (Cardinal.aleph0.{0}).ord.ToType
        (Endofunctor.Algebra.forget (𝟭 (Type))) := by
  have h₀ : Cardinal.aleph0.{0} ≤ Cardinal.aleph0.{0} := le_rfl
  have hκ : Cardinal.aleph0.{0} < Cardinal.aleph.{0} 1 := Cardinal.aleph0_lt_aleph_one
  refine ⟨Endofunctor.Algebra.isCardinalAccessibleCategory _ _ _ h₀ hκ, inferInstance,
    (Endofunctor.Algebra.isCardinalPresentable_iff _ _ _ h₀ hκ _).2 ?_, inferInstance,
    inferInstance⟩
  apply (Types.isCardinalPresentable_iff _).2
  change HasCardinalLT PUnit.{1} (Cardinal.aleph.{0} 1)
  exact hasCardinalLT_of_finite _ _ hκ.le

/-- The identity pointed endofunctor on `Type` gives a non-vacuous `(ℵ₁, ℵ₀)` instance. -/
theorem type_identity_pointed_nonvacuity :
    IsCardinalAccessibleCategory
        (PointedEndofunctor.Algebra (𝟭 (Type)) (𝟙 (𝟭 (Type)))) (Cardinal.aleph.{0} 1) ∧
      HasColimitsOfShape (Cardinal.aleph0.{0}).ord.ToType
        (PointedEndofunctor.Algebra (𝟭 (Type)) (𝟙 (𝟭 (Type)))) ∧
      IsCardinalPresentable (PointedEndofunctor.Algebra.identity PUnit.{1})
        (Cardinal.aleph.{0} 1) ∧
      (PointedEndofunctor.Algebra.forget (𝟭 (Type)) (𝟙 (𝟭 (Type)))).IsCardinalAccessible
        (Cardinal.aleph.{0} 1) ∧
      PreservesColimitsOfShape (Cardinal.aleph0.{0}).ord.ToType
        (PointedEndofunctor.Algebra.forget (𝟭 (Type)) (𝟙 (𝟭 (Type)))) := by
  have h₀ : Cardinal.aleph0.{0} ≤ Cardinal.aleph0.{0} := le_rfl
  have hκ : Cardinal.aleph0.{0} < Cardinal.aleph.{0} 1 := Cardinal.aleph0_lt_aleph_one
  refine ⟨PointedEndofunctor.Algebra.isCardinalAccessibleCategory _ _ _ _ h₀ hκ,
    inferInstance,
    (PointedEndofunctor.Algebra.isCardinalPresentable_iff _ _ _ _ h₀ hκ _).2 ?_,
    inferInstance, inferInstance⟩
  apply (Types.isCardinalPresentable_iff _).2
  change HasCardinalLT PUnit.{1} (Cardinal.aleph.{0} 1)
  exact hasCardinalLT_of_finite _ _ hκ.le

/-- The identity monad on `Type` gives a non-vacuous `(ℵ₁, ℵ₀)` instance. -/
theorem type_identity_monad_nonvacuity :
    IsCardinalAccessibleCategory (Monad.id (Type)).Algebra (Cardinal.aleph.{0} 1) ∧
      HasColimitsOfShape (Cardinal.aleph0.{0}).ord.ToType (Monad.id (Type)).Algebra ∧
      IsCardinalPresentable
        ({ A := PUnit.{1}, a := 𝟙 PUnit.{1},
           unit := by simp [Monad.id], assoc := by simp [Monad.id] } :
          (Monad.id (Type)).Algebra) (Cardinal.aleph.{0} 1) ∧
      (Monad.id (Type)).forget.IsCardinalAccessible (Cardinal.aleph.{0} 1) ∧
      PreservesColimitsOfShape (Cardinal.aleph0.{0}).ord.ToType (Monad.id (Type)).forget := by
  have h₀ : Cardinal.aleph0.{0} ≤ Cardinal.aleph0.{0} := le_rfl
  have hκ : Cardinal.aleph0.{0} < Cardinal.aleph.{0} 1 := Cardinal.aleph0_lt_aleph_one
  let _ : ((Monad.id (Type) : Monad (Type)) : (Type) ⥤ (Type)).IsCardinalAccessible
      (Cardinal.aleph.{0} 1) := by
    change (𝟭 (Type)).IsCardinalAccessible (Cardinal.aleph.{0} 1)
    infer_instance
  let _ : PreservesColimitsOfShape (Cardinal.aleph0.{0}).ord.ToType
      ((Monad.id (Type) : Monad (Type)) : (Type) ⥤ (Type)) := by
    change PreservesColimitsOfShape (Cardinal.aleph0.{0}).ord.ToType (𝟭 (Type))
    infer_instance
  let _ : ((Monad.id (Type) : Monad (Type)) : (Type) ⥤ (Type)).PreservesCardinalPresentable
      (Cardinal.aleph.{0} 1) := by
    change (𝟭 (Type)).PreservesCardinalPresentable (Cardinal.aleph.{0} 1)
    infer_instance
  refine ⟨Monad.isCardinalAccessibleCategory _ _ _ h₀ hκ, inferInstance,
    (Monad.isCardinalPresentable_iff _ _ _ h₀ hκ _).2 ?_, inferInstance, inferInstance⟩
  apply (Types.isCardinalPresentable_iff _).2
  change HasCardinalLT PUnit.{1} (Cardinal.aleph.{0} 1)
  exact hasCardinalLT_of_finite _ _ hκ.le

end Nonvacuity

section CardinalFree

namespace Endofunctor.Algebra

variable (T : K ⥤ K)

/-- **AccessibleLimits §6.1.1**: algebras for an accessible endofunctor form an
accessible category. -/
theorem isAccessibleCategory [IsAccessibleCategory.{w} K]
    [T.IsAccessible.{w}] : IsAccessibleCategory.{w} (Algebra T) := by
  obtain ⟨κ₀, _, hK₀, -, hT₀, hP₀⟩ :=
    IsCardinalAccessibleCategory.uniformization_of_small (fun _ : Fin 1 => T)
  let _ : IsCardinalAccessibleCategory K κ₀ := hK₀
  let _ : T.IsCardinalAccessible κ₀ := hT₀ 0
  let _ : T.PreservesCardinalPresentable κ₀ := hP₀ 0
  let _ : HasColimitsOfShape κ₀.ord.ToType K :=
    HasCardinalFilteredColimits.hasColimitsOfShape K κ₀ κ₀.ord.ToType
  let _ : PreservesColimitsOfShape κ₀.ord.ToType T :=
    T.preservesColimitsOfShape_of_isCardinalAccessible κ₀ κ₀.ord.ToType
  obtain ⟨κ, _, hκ₀κ, -⟩ := Cardinal.SharplyLT.exists_of_pair κ₀ κ₀
  let _ : IsCardinalAccessibleCategory K κ := hκ₀κ.isCardinalAccessibleCategory K
  let _ : T.IsCardinalAccessible κ :=
    Functor.isCardinalAccessible_of_le T hκ₀κ.le
  let _ : T.PreservesCardinalPresentable κ :=
    IsCardinalAccessibleCategory.uniformization_aux T hκ₀κ (fun X hX =>
      isCardinalPresentable_monotone _ hκ₀κ.le _
        (Functor.le_inverseImage_isCardinalPresentable T κ₀ X hX))
  exact ⟨κ, inferInstance, isCardinalAccessibleCategory T κ κ₀
    (Cardinal.IsRegular.aleph0_le (Fact.out : κ₀.IsRegular)) hκ₀κ.lt⟩

end Endofunctor.Algebra

namespace Endofunctor.Algebra

variable (T : K ⥤ K)

/-- The forgetful functor from algebras for an accessible endofunctor is accessible. -/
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

end Endofunctor.Algebra

namespace PointedEndofunctor.Algebra

variable (R : K ⥤ K) (η : 𝟭 K ⟶ R)

/-- **AccessibleLimits §6.1.1**: algebras for an accessible pointed endofunctor form an
accessible category. -/
theorem isAccessibleCategory [IsAccessibleCategory.{w} K]
    [(R).IsAccessible.{w}] : IsAccessibleCategory.{w} (Algebra R η) := by
  obtain ⟨κ₀, _, hK₀, -, hT₀, hP₀⟩ :=
    IsCardinalAccessibleCategory.uniformization_of_small (fun _ : Fin 1 => R)
  let _ : IsCardinalAccessibleCategory K κ₀ := hK₀
  let _ : (R).IsCardinalAccessible κ₀ := hT₀ 0
  let _ : (R).PreservesCardinalPresentable κ₀ := hP₀ 0
  let _ : HasColimitsOfShape κ₀.ord.ToType K :=
    HasCardinalFilteredColimits.hasColimitsOfShape K κ₀ κ₀.ord.ToType
  let _ : PreservesColimitsOfShape κ₀.ord.ToType (R) :=
    (R).preservesColimitsOfShape_of_isCardinalAccessible κ₀ κ₀.ord.ToType
  obtain ⟨κ, _, hκ₀κ, -⟩ := Cardinal.SharplyLT.exists_of_pair κ₀ κ₀
  let _ : IsCardinalAccessibleCategory K κ := hκ₀κ.isCardinalAccessibleCategory K
  let _ : (R).IsCardinalAccessible κ :=
    Functor.isCardinalAccessible_of_le (R) hκ₀κ.le
  let _ : (R).PreservesCardinalPresentable κ :=
    IsCardinalAccessibleCategory.uniformization_aux (R) hκ₀κ (fun X hX =>
      isCardinalPresentable_monotone _ hκ₀κ.le _
        (Functor.le_inverseImage_isCardinalPresentable (R) κ₀ X hX))
  exact ⟨κ, inferInstance, isCardinalAccessibleCategory R η κ κ₀
    (Cardinal.IsRegular.aleph0_le (Fact.out : κ₀.IsRegular)) hκ₀κ.lt⟩

end PointedEndofunctor.Algebra

namespace PointedEndofunctor.Algebra

variable (R : K ⥤ K) (η : 𝟭 K ⟶ R)

/-- The forgetful functor from algebras for an accessible pointed endofunctor is accessible. -/
theorem forget_isAccessible [IsAccessibleCategory.{w} K]
    [(R).IsAccessible.{w}] : (forget R η).IsAccessible.{w} := by
  obtain ⟨κ₀, _, hK₀, -, hT₀, -⟩ :=
    IsCardinalAccessibleCategory.uniformization_of_small (fun _ : Fin 1 => R)
  let _ : IsCardinalAccessibleCategory K κ₀ := hK₀
  let _ : (R).IsCardinalAccessible κ₀ := hT₀ 0
  let _ : HasColimitsOfShape κ₀.ord.ToType K :=
    HasCardinalFilteredColimits.hasColimitsOfShape K κ₀ κ₀.ord.ToType
  let _ : PreservesColimitsOfShape κ₀.ord.ToType (R) :=
    (R).preservesColimitsOfShape_of_isCardinalAccessible κ₀ κ₀.ord.ToType
  obtain ⟨κ, _, hκ₀κ, -⟩ := Cardinal.SharplyLT.exists_of_pair κ₀ κ₀
  let _ : IsCardinalAccessibleCategory K κ := hκ₀κ.isCardinalAccessibleCategory K
  let _ : (R).IsCardinalAccessible κ :=
    Functor.isCardinalAccessible_of_le (R) hκ₀κ.le
  exact Functor.isAccessible_of_isCardinalAccessible (forget R η) κ

end PointedEndofunctor.Algebra

namespace Monad

variable (T : Monad K)

/-- **AccessibleLimits §6.1.1**: Eilenberg–Moore algebras for an accessible monad form an
accessible category. -/
theorem isAccessibleCategory [IsAccessibleCategory.{w} K]
    [(T : K ⥤ K).IsAccessible.{w}] : IsAccessibleCategory.{w} (T.Algebra) := by
  obtain ⟨κ₀, _, hK₀, -, hT₀, hP₀⟩ :=
    IsCardinalAccessibleCategory.uniformization_of_small (fun _ : Fin 1 => (T : K ⥤ K))
  let _ : IsCardinalAccessibleCategory K κ₀ := hK₀
  let _ : (T : K ⥤ K).IsCardinalAccessible κ₀ := hT₀ 0
  let _ : (T : K ⥤ K).PreservesCardinalPresentable κ₀ := hP₀ 0
  let _ : HasColimitsOfShape κ₀.ord.ToType K :=
    HasCardinalFilteredColimits.hasColimitsOfShape K κ₀ κ₀.ord.ToType
  let _ : PreservesColimitsOfShape κ₀.ord.ToType (T : K ⥤ K) :=
    (T : K ⥤ K).preservesColimitsOfShape_of_isCardinalAccessible κ₀ κ₀.ord.ToType
  obtain ⟨κ, _, hκ₀κ, -⟩ := Cardinal.SharplyLT.exists_of_pair κ₀ κ₀
  let _ : IsCardinalAccessibleCategory K κ := hκ₀κ.isCardinalAccessibleCategory K
  let _ : (T : K ⥤ K).IsCardinalAccessible κ :=
    Functor.isCardinalAccessible_of_le (T : K ⥤ K) hκ₀κ.le
  let _ : (T : K ⥤ K).PreservesCardinalPresentable κ :=
    IsCardinalAccessibleCategory.uniformization_aux (T : K ⥤ K) hκ₀κ (fun X hX =>
      isCardinalPresentable_monotone _ hκ₀κ.le _
        (Functor.le_inverseImage_isCardinalPresentable (T : K ⥤ K) κ₀ X hX))
  exact ⟨κ, inferInstance, isCardinalAccessibleCategory T κ κ₀
    (Cardinal.IsRegular.aleph0_le (Fact.out : κ₀.IsRegular)) hκ₀κ.lt⟩

end Monad

namespace Monad

variable (T : Monad K)

/-- Eilenberg–Moore algebras for an accessible monad form a locally presentable category. -/
theorem isLocallyPresentable [IsLocallyPresentable.{w} K]
    [(T : K ⥤ K).IsAccessible.{w}] : IsLocallyPresentable.{w} T.Algebra := by
  let _ : IsAccessibleCategory.{w} T.Algebra := T.isAccessibleCategory
  let _ : HasLimitsOfSize.{w, w} T.Algebra :=
    ⟨fun _ _ => ⟨fun D => Monad.hasLimit_of_comp_forget_hasLimit D⟩⟩
  let _ : HasColimitsOfSize.{w, w} T.Algebra :=
    IsAccessibleCategory.hasColimitsOfSize T.Algebra
  obtain ⟨κ, _, hκ⟩ := IsAccessibleCategory.exists_cardinal.{w} T.Algebra
  let _ : IsCardinalAccessibleCategory T.Algebra κ := hκ
  exact ⟨κ, inferInstance, IsCardinalLocallyPresentable.mk⟩

/-- The forgetful functor from Eilenberg–Moore algebras for an accessible monad is accessible. -/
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

end Monad

end CardinalFree

end CategoryTheory
