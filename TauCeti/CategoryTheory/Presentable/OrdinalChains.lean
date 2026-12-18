/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.Type

/-!
# Chain colimits and accessible functors

Every accessible category has colimits indexed by its accessibility cardinal. Accessible functors
also preserve filtered colimits for every larger regular cardinal. The source and target of an
accessible functor require no separate accessibility assumptions.
-/

public section

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

open Limits

/-- Let `λ` and `κ` be regular cardinals with `λ ≤ κ`. Every `λ`-accessible category
has colimits of chains indexed by `λ.ord.ToType`. Independently, every `λ`-accessible
functor preserves colimits over essentially small `κ`-filtered categories, and preserves
colimits of `λ`-indexed chains. -/
theorem hasColimitsOfShape_ord_toType_and_preservesColimitsOfShape
    (lam kap : Cardinal.{w}) [Fact lam.IsRegular] [Fact kap.IsRegular]
    (hlk : lam ≤ kap) :
    (∀ (C : Type u₁) [Category.{v₁} C] [IsCardinalAccessibleCategory C lam],
      HasColimitsOfShape lam.ord.ToType C) ∧
    (∀ {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D)
      [F.IsCardinalAccessible lam],
      (∀ (J : Type u₃) [Category.{v₃} J] [EssentiallySmall.{w} J]
        [IsCardinalFiltered J kap], PreservesColimitsOfShape J F) ∧
      PreservesColimitsOfShape lam.ord.ToType F) := by
  constructor
  · intro C _ _
    exact HasCardinalFilteredColimits.hasColimitsOfShape C lam lam.ord.ToType
  · intro C _ D _ F _
    have := Functor.isCardinalAccessible_of_le F hlk
    refine ⟨?_, F.preservesColimitsOfShape_of_isCardinalAccessible lam lam.ord.ToType⟩
    intro J _ _ _
    exact F.preservesColimitsOfShape_of_isCardinalAccessible_of_essentiallySmall kap J

/-- Both clauses apply to types and the identity functor, for arbitrary regular `lam ≤ kap`. -/
example (lam kap : Cardinal.{w}) [Fact lam.IsRegular] [Fact kap.IsRegular]
    (hlk : lam ≤ kap) :
    HasColimitsOfShape lam.ord.ToType (Type w) ∧
      (∀ (J : Type u₃) [Category.{v₃} J] [EssentiallySmall.{w} J]
        [IsCardinalFiltered J kap], PreservesColimitsOfShape J (𝟭 (Type w))) ∧
      PreservesColimitsOfShape lam.ord.ToType (𝟭 (Type w)) := by
  obtain ⟨hC, hF⟩ := hasColimitsOfShape_ord_toType_and_preservesColimitsOfShape lam kap hlk
  exact ⟨hC (Type w), hF (𝟭 (Type w))⟩

end CategoryTheory
