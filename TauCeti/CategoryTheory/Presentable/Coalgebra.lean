/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Presentable.AlgebraEquifiers
public import TauCeti.CategoryTheory.Inserter.AccessibleLimits
public import TauCeti.CategoryTheory.Inserter.Algebra
public import TauCeti.CategoryTheory.Presentable.JointEquifierAccessible
public import Mathlib.CategoryTheory.Monad.Limits

/-!
# Accessible categories of coalgebras

This file proves AccessibleLimits §5.2.1 for endofunctors, copointed endofunctors and comonads.
The models are inserters followed by ordinary or packed ordinary equifiers. Accessibility and
exact presentability are transported to the standard coalgebra categories along the explicit
equivalences which commute strictly with the forgetful functors.
-/

@[expose] public section

namespace CategoryTheory

open Limits

universe w v u

variable {K : Type u} [Category.{v} K]

namespace Endofunctor.Coalgebra

variable (T : K ⥤ K)

/-- Every object carries the identity coalgebra for the identity endofunctor. -/
def identity (X : K) : Coalgebra (𝟭 K) where
  V := X
  str := 𝟙 X

@[simp]
lemma identity_V (X : K) : (identity X).V = X :=
  rfl

@[simp]
lemma identity_str (X : K) : (identity X).str = 𝟙 X :=
  rfl

/-- Endofunctor coalgebras have the chain colimits preserved by the endofunctor. -/
instance hasColimitsOfShape_coalgebra (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType K] [PreservesColimitsOfShape lam.ord.ToType T] :
    HasColimitsOfShape lam.ord.ToType (Coalgebra T) := by
  let _ : (toInserter T).IsEquivalence := (inserterEquivalence T).isEquivalence_functor
  exact Adjunction.hasColimitsOfShape_of_equivalence (toInserter T)

/-- **AccessibleLimits §5.2.1**: endofunctor coalgebras form a `κ`-accessible category. -/
theorem isCardinalAccessibleCategory_coalgebra (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory K κ] [T.IsCardinalAccessible κ]
    [HasColimitsOfShape lam.ord.ToType K] [PreservesColimitsOfShape lam.ord.ToType T] :
    IsCardinalAccessibleCategory (Coalgebra T) κ := by
  let _ : IsCardinalAccessibleCategory (Inserter (𝟭 K) T) κ :=
    Inserter.Accessible.isCardinalAccessibleCategory_inserter κ lam hlam₀ hlamκ
  exact (inserterEquivalence T).symm.isCardinalAccessibleCategory κ

/-- An endofunctor coalgebra is `κ`-presentable exactly when its underlying object is. -/
theorem isCardinalPresentable_coalgebra_iff (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (X : Coalgebra T)
    [IsCardinalAccessibleCategory K κ] [T.IsCardinalAccessible κ]
    [HasColimitsOfShape lam.ord.ToType K] [PreservesColimitsOfShape lam.ord.ToType T] :
    IsCardinalPresentable X κ ↔ IsCardinalPresentable X.V κ := by
  let _ : (toInserter T).IsEquivalence := (inserterEquivalence T).isEquivalence_functor
  exact (isCardinalPresentable_iff_of_isEquivalence X κ (toInserter T)).symm.trans
    (Inserter.Accessible.isCardinalPresentable_inserter_iff
      κ lam hlam₀ hlamκ ((toInserter T).obj X))

/-- The endofunctor-coalgebra forgetful functor preserves `κ`-filtered colimits. -/
instance forget_isCardinalAccessible (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits K κ] [T.IsCardinalAccessible κ] :
    (forget T).IsCardinalAccessible κ := by
  let _ : (toInserter T).IsEquivalence := (inserterEquivalence T).isEquivalence_functor
  rw [← toInserter_comp_proj]
  infer_instance

/-- The endofunctor-coalgebra forgetful functor preserves the required chain colimits. -/
instance forget_preservesColimitsOfShape_ord (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType K] [PreservesColimitsOfShape lam.ord.ToType T] :
    PreservesColimitsOfShape lam.ord.ToType (forget T) := by
  let _ : (toInserter T).IsEquivalence := (inserterEquivalence T).isEquivalence_functor
  rw [← toInserter_comp_proj]
  infer_instance

/-- The canonical comparison of an underlying object of a chain colimit with the underlying
colimit. This is a downstream consumer of forgetful chain-colimit preservation. -/
noncomputable def forgetColimitIso (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType K] [PreservesColimitsOfShape lam.ord.ToType T]
    (D : lam.ord.ToType ⥤ Coalgebra T) :
    (forget T).obj (colimit D) ≅ colimit (D ⋙ forget T) :=
  preservesColimitIso (forget T) D

@[simp]
lemma forget_map_ι_comp_forgetColimitIso_hom (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType K] [PreservesColimitsOfShape lam.ord.ToType T]
    (D : lam.ord.ToType ⥤ Coalgebra T) (j : lam.ord.ToType) :
    (forget T).map (colimit.ι D j) ≫ (forgetColimitIso T lam D).hom =
      colimit.ι (D ⋙ forget T) j :=
  ι_preservesColimitIso_hom (forget T) D j

section Nonvacuity

attribute [local instance] TauCeti.fact_isRegular_aleph_one

/-- The identity endofunctor on `Type` gives a concrete witness at `(ℵ₁, ℵ₀)`. -/
theorem type_identity_nonvacuity :
    IsCardinalAccessibleCategory (Coalgebra (𝟭 Type)) (Cardinal.aleph.{0} 1) ∧
      IsCardinalPresentable (identity PUnit.{1}) (Cardinal.aleph.{0} 1) := by
  refine ⟨isCardinalAccessibleCategory_coalgebra (𝟭 Type) _ _ le_rfl
    Cardinal.aleph0_lt_aleph_one, ?_⟩
  apply (isCardinalPresentable_coalgebra_iff (𝟭 Type) _ _ le_rfl
    Cardinal.aleph0_lt_aleph_one (identity PUnit.{1})).2
  apply (Types.isCardinalPresentable_iff _).2
  change HasCardinalLT PUnit.{1} _
  exact (TauCeti.hasCardinalLT_aleph_one_iff _).2 inferInstance

end Nonvacuity

end Endofunctor.Coalgebra

namespace CopointedEndofunctor.Coalgebra

variable (L : K ⥤ K) (ε : L ⟶ 𝟭 K)

/-- Copointed-endofunctor coalgebras have the chain colimits preserved by the endofunctor. -/
instance hasColimitsOfShape_coalgebra (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType K] [PreservesColimitsOfShape lam.ord.ToType L] :
    HasColimitsOfShape lam.ord.ToType (CopointedEndofunctor.Coalgebra L ε) := by
  let _ : (toCounitEquifier L ε).IsEquivalence :=
    (counitEquifierEquivalence L ε).isEquivalence_functor
  let _ : PreservesColimitsOfShape lam.ord.ToType (counitEquifier L ε).ι :=
    EquifierAccessible.equifier_ι_preservesColimitsOfShape_ord lam _ _
  let _ : HasColimitsOfShape lam.ord.ToType (counitEquifier L ε).FullSubcategory := by
    change HasColimitsOfShape lam.ord.ToType
      (equifier (counitEnd L ε) (𝟙 _)).FullSubcategory
    infer_instance
  exact Adjunction.hasColimitsOfShape_of_equivalence (toCounitEquifier L ε)

/-- **AccessibleLimits §5.2.1**: copointed-endofunctor coalgebras are `κ`-accessible. -/
theorem isCardinalAccessibleCategory_coalgebra (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory K κ] [L.IsCardinalAccessible κ]
    [HasColimitsOfShape lam.ord.ToType K] [PreservesColimitsOfShape lam.ord.ToType L] :
    IsCardinalAccessibleCategory (CopointedEndofunctor.Coalgebra L ε) κ := by
  let _ : IsCardinalAccessibleCategory (Inserter (𝟭 K) L) κ :=
    Inserter.Accessible.isCardinalAccessibleCategory_inserter κ lam hlam₀ hlamκ
  let _ : (Inserter.proj (𝟭 K) L).PreservesCardinalPresentable κ :=
    Inserter.Accessible.proj_preservesCardinalPresentable κ lam hlam₀ hlamκ
  let _ : IsCardinalAccessibleCategory (counitEquifier L ε).FullSubcategory κ :=
    EquifierAccessible.isCardinalAccessibleCategory_equifier κ lam hlam₀ hlamκ _ _
  exact (counitEquifierEquivalence L ε).symm.isCardinalAccessibleCategory κ

/-- A copointed-endofunctor coalgebra is presentable exactly when its underlying object is. -/
theorem isCardinalPresentable_coalgebra_iff (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    (X : CopointedEndofunctor.Coalgebra L ε) [IsCardinalAccessibleCategory K κ]
    [L.IsCardinalAccessible κ] [HasColimitsOfShape lam.ord.ToType K]
    [PreservesColimitsOfShape lam.ord.ToType L] :
    IsCardinalPresentable X κ ↔ IsCardinalPresentable X.obj κ := by
  let _ : (toCounitEquifier L ε).IsEquivalence :=
    (counitEquifierEquivalence L ε).isEquivalence_functor
  let _ : IsCardinalAccessibleCategory (Inserter (𝟭 K) L) κ :=
    Inserter.Accessible.isCardinalAccessibleCategory_inserter κ lam hlam₀ hlamκ
  let _ : (Inserter.proj (𝟭 K) L).PreservesCardinalPresentable κ :=
    Inserter.Accessible.proj_preservesCardinalPresentable κ lam hlam₀ hlamκ
  exact (isCardinalPresentable_iff_of_isEquivalence X κ (toCounitEquifier L ε)).symm.trans
    ((EquifierAccessible.isCardinalPresentable_equifier_iff
      κ lam hlam₀ hlamκ _ _ ((toCounitEquifier L ε).obj X)).trans
        (Inserter.Accessible.isCardinalPresentable_inserter_iff
          κ lam hlam₀ hlamκ ((toCounitEquifier L ε).obj X).obj))

/-- The copointed-coalgebra forgetful functor preserves `κ`-filtered colimits. -/
instance forget_isCardinalAccessible (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits K κ] [L.IsCardinalAccessible κ] :
    (forget L ε).IsCardinalAccessible κ := by
  let _ : (toCounitEquifier L ε).IsEquivalence :=
    (counitEquifierEquivalence L ε).isEquivalence_functor
  let _ : (counitEquifier L ε).ι.IsCardinalAccessible κ := by
    refine ⟨fun J _ _ => ?_⟩
    change PreservesColimitsOfShape J (equifier (counitEnd L ε) (𝟙 _)).ι
    have := HasCardinalFilteredColimits.hasColimitsOfShape K κ J
    have := Inserter.Accessible.hasCardinalFilteredColimits_inserter (F := 𝟭 K) (G := L) κ
    have := HasCardinalFilteredColimits.hasColimitsOfShape (Inserter (𝟭 K) L) κ J
    infer_instance
  rw [← toCounitEquifier_comp_forget]
  infer_instance

/-- The copointed-coalgebra forgetful functor preserves the required chain colimits. -/
instance forget_preservesColimitsOfShape_ord (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType K] [PreservesColimitsOfShape lam.ord.ToType L] :
    PreservesColimitsOfShape lam.ord.ToType (forget L ε) := by
  let _ : (toCounitEquifier L ε).IsEquivalence :=
    (counitEquifierEquivalence L ε).isEquivalence_functor
  let _ : PreservesColimitsOfShape lam.ord.ToType (counitEquifier L ε).ι :=
    EquifierAccessible.equifier_ι_preservesColimitsOfShape_ord lam _ _
  rw [← toCounitEquifier_comp_forget]
  infer_instance

section Nonvacuity

attribute [local instance] TauCeti.fact_isRegular_aleph_one

/-- The identity copointed endofunctor on `Type` gives a concrete witness at `(ℵ₁, ℵ₀)`. -/
theorem type_identity_nonvacuity :
    IsCardinalAccessibleCategory (CopointedEndofunctor.Coalgebra (𝟭 Type) (𝟙 (𝟭 Type)))
        (Cardinal.aleph.{0} 1) ∧
      IsCardinalPresentable (identity PUnit.{1}) (Cardinal.aleph.{0} 1) := by
  refine ⟨isCardinalAccessibleCategory_coalgebra (𝟭 Type) (𝟙 (𝟭 Type)) _ _ le_rfl
    Cardinal.aleph0_lt_aleph_one, ?_⟩
  apply (isCardinalPresentable_coalgebra_iff (𝟭 Type) (𝟙 (𝟭 Type)) _ _ le_rfl
    Cardinal.aleph0_lt_aleph_one (identity PUnit.{1})).2
  apply (Types.isCardinalPresentable_iff _).2
  change HasCardinalLT PUnit.{1} _
  exact (TauCeti.hasCardinalLT_aleph_one_iff _).2 inferInstance

end Nonvacuity

end CopointedEndofunctor.Coalgebra

namespace Comonad.Coalgebra

variable (T : Comonad K)

/-- Every object carries the identity coalgebra for the identity comonad. -/
def identity (X : K) : (Comonad.id K).Coalgebra where
  A := X
  a := 𝟙 X
  counit := by simp [Comonad.id]
  coassoc := by simp [Comonad.id]

@[simp]
lemma identity_A (X : K) : (identity X).A = X :=
  rfl

@[simp]
lemma identity_a (X : K) : (identity X).a = 𝟙 X :=
  rfl

/-- Comonad coalgebras have every chain colimit existing in the base category. -/
instance hasColimitsOfShape_coalgebra (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType K] : HasColimitsOfShape lam.ord.ToType T.Coalgebra :=
  ⟨fun D => Comonad.hasColimit_of_comp_forget_hasColimit D⟩

/-- **AccessibleLimits §5.2.1**: Eilenberg–Moore coalgebras form a `κ`-accessible category. -/
theorem isCardinalAccessibleCategory_coalgebra (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory K κ] [(T : K ⥤ K).IsCardinalAccessible κ]
    [HasColimitsOfShape lam.ord.ToType K] [PreservesColimitsOfShape lam.ord.ToType (T : K ⥤ K)] :
    IsCardinalAccessibleCategory T.Coalgebra κ := by
  let _ : IsCardinalAccessibleCategory (Inserter (𝟭 K) (T : K ⥤ K)) κ :=
    Inserter.Accessible.isCardinalAccessibleCategory_inserter κ lam hlam₀ hlamκ
  let _ : (Inserter.proj (𝟭 K) (T : K ⥤ K)).PreservesCardinalPresentable κ :=
    Inserter.Accessible.proj_preservesCardinalPresentable κ lam hlam₀ hlamκ
  let _ : ∀ b, (Comonad.coalgebraSource T b).IsCardinalAccessible κ := fun b => by
    cases b <;> dsimp [Comonad.coalgebraSource] <;> infer_instance
  let _ : ∀ b, (Comonad.coalgebraTarget T b).IsCardinalAccessible κ := fun b => by
    cases b <;> dsimp [Comonad.coalgebraTarget] <;> infer_instance
  let _ : ∀ b, (Comonad.coalgebraSource T b).PreservesCardinalPresentable κ := fun b => by
    cases b <;> dsimp [Comonad.coalgebraSource] <;> infer_instance
  let _ : ∀ b, PreservesColimitsOfShape lam.ord.ToType (Comonad.coalgebraSource T b) :=
    fun b => by cases b <;> dsimp [Comonad.coalgebraSource] <;> infer_instance
  let _ : ∀ b, PreservesColimitsOfShape lam.ord.ToType (Comonad.coalgebraTarget T b) :=
    fun b => by cases b <;> dsimp [Comonad.coalgebraTarget] <;> infer_instance
  let _ : IsCardinalAccessibleCategory (Comonad.coalgebraEquifier T).FullSubcategory κ :=
    JointEquifierAccessible.isCardinalAccessibleCategory_jointEquifier κ lam hlam₀ hlamκ
      (hasCardinalLT_of_finite _ _ (hlam₀.trans hlamκ.le)) _ _
  exact (coalgebraEquifierEquivalence T).symm.isCardinalAccessibleCategory κ

/-- A comonad coalgebra is `κ`-presentable exactly when its underlying object is. -/
theorem isCardinalPresentable_coalgebra_iff (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (X : T.Coalgebra)
    [IsCardinalAccessibleCategory K κ] [(T : K ⥤ K).IsCardinalAccessible κ]
    [HasColimitsOfShape lam.ord.ToType K] [PreservesColimitsOfShape lam.ord.ToType (T : K ⥤ K)] :
    IsCardinalPresentable X κ ↔ IsCardinalPresentable X.A κ := by
  let _ : (toCoalgebraEquifier T).IsEquivalence :=
    (coalgebraEquifierEquivalence T).isEquivalence_functor
  let _ : IsCardinalAccessibleCategory (Inserter (𝟭 K) (T : K ⥤ K)) κ :=
    Inserter.Accessible.isCardinalAccessibleCategory_inserter κ lam hlam₀ hlamκ
  let _ : (Inserter.proj (𝟭 K) (T : K ⥤ K)).PreservesCardinalPresentable κ :=
    Inserter.Accessible.proj_preservesCardinalPresentable κ lam hlam₀ hlamκ
  let _ : ∀ b, (Comonad.coalgebraSource T b).IsCardinalAccessible κ := fun b => by
    cases b <;> dsimp [Comonad.coalgebraSource] <;> infer_instance
  let _ : ∀ b, (Comonad.coalgebraTarget T b).IsCardinalAccessible κ := fun b => by
    cases b <;> dsimp [Comonad.coalgebraTarget] <;> infer_instance
  let _ : ∀ b, (Comonad.coalgebraSource T b).PreservesCardinalPresentable κ := fun b => by
    cases b <;> dsimp [Comonad.coalgebraSource] <;> infer_instance
  let _ : ∀ b, PreservesColimitsOfShape lam.ord.ToType (Comonad.coalgebraSource T b) :=
    fun b => by cases b <;> dsimp [Comonad.coalgebraSource] <;> infer_instance
  let _ : ∀ b, PreservesColimitsOfShape lam.ord.ToType (Comonad.coalgebraTarget T b) :=
    fun b => by cases b <;> dsimp [Comonad.coalgebraTarget] <;> infer_instance
  exact (isCardinalPresentable_iff_of_isEquivalence X κ (toCoalgebraEquifier T)).symm.trans
    ((JointEquifierAccessible.isCardinalPresentable_jointEquifier_iff κ lam hlam₀ hlamκ
      (hasCardinalLT_of_finite _ _ (hlam₀.trans hlamκ.le)) _ _
        ((toCoalgebraEquifier T).obj X)).trans
      (Inserter.Accessible.isCardinalPresentable_inserter_iff
        κ lam hlam₀ hlamκ ((toCoalgebraEquifier T).obj X).obj))

/-- The comonad-coalgebra forgetful functor preserves `κ`-filtered colimits. -/
instance forget_isCardinalAccessible (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits K κ] : T.forget.IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    have := HasCardinalFilteredColimits.hasColimitsOfShape K κ J
    infer_instance

/-- The comonad-coalgebra forgetful functor preserves every chain colimit existing in the base. -/
instance forget_preservesColimitsOfShape_ord (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType K] : PreservesColimitsOfShape lam.ord.ToType T.forget := by
  infer_instance

section Nonvacuity

attribute [local instance] TauCeti.fact_isRegular_aleph_one

/-- The identity comonad on `Type` gives a concrete witness at `(ℵ₁, ℵ₀)`. -/
theorem type_identity_nonvacuity :
    IsCardinalAccessibleCategory (Comonad.id Type).Coalgebra (Cardinal.aleph.{0} 1) ∧
      IsCardinalPresentable (identity PUnit.{1}) (Cardinal.aleph.{0} 1) := by
  let _ : ((Comonad.id Type : Comonad Type) : Type ⥤ Type).IsCardinalAccessible
      (Cardinal.aleph.{0} 1) := by
    change (𝟭 Type).IsCardinalAccessible _
    infer_instance
  let _ : PreservesColimitsOfShape Cardinal.aleph0.{0}.ord.ToType
      ((Comonad.id Type : Comonad Type) : Type ⥤ Type) := by
    change PreservesColimitsOfShape _ (𝟭 Type)
    infer_instance
  refine ⟨isCardinalAccessibleCategory_coalgebra (Comonad.id Type) _ _ le_rfl
    Cardinal.aleph0_lt_aleph_one, ?_⟩
  apply (isCardinalPresentable_coalgebra_iff (Comonad.id Type) _ _ le_rfl
    Cardinal.aleph0_lt_aleph_one (identity PUnit.{1})).2
  apply (Types.isCardinalPresentable_iff _).2
  change HasCardinalLT PUnit.{1} _
  exact (TauCeti.hasCardinalLT_aleph_one_iff _).2 inferInstance

end Nonvacuity

end Comonad.Coalgebra

end CategoryTheory
