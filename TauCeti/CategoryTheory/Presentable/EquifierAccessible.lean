/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.ObjectProperty.CardinalInd
public import TauCeti.CategoryTheory.Presentable.EquifierPresentable

import TauCeti.CategoryTheory.Presentable.OrdinalChains
import Mathlib.CategoryTheory.Presentable.Uniformization
/-!
# Accessibility of equifiers

For a regular `κ` and an arbitrary infinite `lam < κ`, an equifier of natural transformations
between `κ`-accessible functors is `κ`-accessible when the source functor preserves
`κ`-presentable objects. Its `κ`-presentable objects are detected in the ambient category, and
its inclusion preserves `κ`-filtered colimits and colimits of `lam`-chains.

The proof identifies the equifier with the `κ`-filtered colimit closure of its ambiently
`κ`-presentable objects. One inclusion is the closure theorem for equifiers; the other is the
presentable factorization theorem. The generic `cardinalInd` API then gives accessibility and
the characterization of presentable objects.

## Main results

* `CategoryTheory.EquifierAccessible.equifier_eq_cardinalInd`: the generating-property
  identification.
* `CategoryTheory.EquifierAccessible.isCardinalAccessibleCategory_equifier`: accessibility.
* `CategoryTheory.EquifierAccessible.isCardinalPresentable_equifier_iff`: presentability in the
  equifier is equivalent to presentability in the ambient category.
* `CategoryTheory.EquifierAccessible.equifier_ι_isCardinalAccessible` and
  `CategoryTheory.EquifierAccessible.equifier_ι_preservesColimitsOfShape_ord`: preservation by
  the inclusion.

Only the source functor is assumed to preserve `κ`-presentable objects.

## References

* L. Positselski, *Notes on limits of accessible categories*, Theorem 3.1, p. 7.
-/

public section

namespace CategoryTheory.EquifierAccessible

open CategoryTheory Limits

universe w v₁ v₂ u₁ u₂

variable {K : Type u₁} {L : Type u₂} [Category.{v₁} K] [Category.{v₂} L]
  {F G : K ⥤ L}

private lemma closedUnderCardinalFilteredColimits (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (φ ψ : F ⟶ G) [F.IsCardinalAccessible κ] :
    (equifier φ ψ).IsClosedUnderCardinalFilteredColimits κ where
  isCardinalClosedUnderColimitsOfShape' J _ _ := by
    have := F.preservesColimitsOfShape_of_isCardinalAccessible κ J
    infer_instance

/-- The inclusion of an equifier preserves `κ`-filtered colimits when its source functor is
`κ`-accessible. -/
instance equifier_ι_isCardinalAccessible (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory K κ] (φ ψ : F ⟶ G) [F.IsCardinalAccessible κ] :
    (equifier φ ψ).ι.IsCardinalAccessible κ := by
  let _ := closedUnderCardinalFilteredColimits κ φ ψ
  infer_instance

/-- The inclusion of an equifier preserves colimits of `lam`-chains preserved by the source
functor. -/
instance equifier_ι_preservesColimitsOfShape_ord (lam : Cardinal.{w}) (φ ψ : F ⟶ G)
    [HasColimitsOfShape lam.ord.ToType K] [PreservesColimitsOfShape lam.ord.ToType F] :
    PreservesColimitsOfShape lam.ord.ToType (equifier φ ψ).ι := by
  infer_instance

/-- An equifier is the `κ`-filtered colimit closure of its objects that are `κ`-presentable in
the ambient category. This is the generating-property form of AccessibleLimits §1.2.4. -/
theorem equifier_eq_cardinalInd (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (φ ψ : F ⟶ G)
    [IsCardinalAccessibleCategory K κ] [IsCardinalAccessibleCategory L κ]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
    [F.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [HasColimitsOfShape lam.ord.ToType L]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    equifier φ ψ = ((equifier φ ψ) ⊓ isCardinalPresentable K κ).cardinalInd κ := by
  let _ := closedUnderCardinalFilteredColimits κ φ ψ
  apply le_antisymm
  · intro X hX
    apply (ObjectProperty.cardinalInd_iff_exists inf_le_right).2
    intro Z g _
    obtain ⟨Y, hY, hYe, u, v, huv⟩ :=
      EquifierPresentable.exists_presentable_factorization
        κ φ ψ lam hlam₀ hlamκ Z X g hX
    exact ⟨Y, u, v, huv.symm, hYe, hY⟩
  · exact ObjectProperty.cardinalInd_le_iff.2 inf_le_left

/-- Under the `(κ, lam)` hypotheses, an equifier is `κ`-accessible if its source functor
preserves `κ`-presentable objects. -/
theorem isCardinalAccessibleCategory_equifier (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (φ ψ : F ⟶ G)
    [IsCardinalAccessibleCategory K κ] [IsCardinalAccessibleCategory L κ]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
    [F.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [HasColimitsOfShape lam.ord.ToType L]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    IsCardinalAccessibleCategory (equifier φ ψ).FullSubcategory κ := by
  rw [equifier_eq_cardinalInd κ lam hlam₀ hlamκ φ ψ]
  exact ObjectProperty.isCardinalAccessibleCategory_cardinalInd inf_le_right

/-- Presentability in an equifier is equivalent to presentability of the underlying object in
the ambient category. -/
theorem isCardinalPresentable_equifier_iff (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (φ ψ : F ⟶ G)
    [IsCardinalAccessibleCategory K κ] [IsCardinalAccessibleCategory L κ]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
    [F.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [HasColimitsOfShape lam.ord.ToType L]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G]
    (X : (equifier φ ψ).FullSubcategory) :
    IsCardinalPresentable X κ ↔ IsCardinalPresentable X.obj κ := by
  -- Revert `X` so the full-subcategory binder and all its uses are rewritten together.
  revert X
  rw [equifier_eq_cardinalInd κ lam hlam₀ hlamκ φ ψ]
  intro X
  exact ObjectProperty.isCardinalPresentable_cardinalInd_iff inf_le_right X

/-- **AccessibleLimits §6.1.1**: the equifier of accessible natural transformations is
accessible, with no cardinal parameters in its conclusion. -/
theorem isAccessibleCategory_equifier (φ ψ : F ⟶ G)
    [IsAccessibleCategory.{w} K] [IsAccessibleCategory.{w} L]
    [F.IsAccessible.{w}] [G.IsAccessible.{w}] :
    IsAccessibleCategory.{w} (equifier φ ψ).FullSubcategory := by
  let H : Bool → K ⥤ L := fun b => if b then G else F
  let _ : ∀ b, (H b).IsAccessible.{w} := fun b => by
    cases b
    · change F.IsAccessible.{w}
      infer_instance
    · change G.IsAccessible.{w}
      infer_instance
  obtain ⟨κ₀, _, hK₀, hL₀, hF₀, hP₀⟩ :=
    IsCardinalAccessibleCategory.uniformization_of_small H
  let _ : IsCardinalAccessibleCategory K κ₀ := hK₀
  let _ : IsCardinalAccessibleCategory L κ₀ := hL₀
  let _ : F.IsCardinalAccessible κ₀ := hF₀ false
  let _ : G.IsCardinalAccessible κ₀ := hF₀ true
  let _ : F.PreservesCardinalPresentable κ₀ := hP₀ false
  let _ : HasColimitsOfShape κ₀.ord.ToType K :=
    (hasColimitsOfShape_ord_toType_and_preservesColimitsOfShape.{w, v₁, v₂, w, u₁, u₂, w}
      κ₀ κ₀ le_rfl).1 K
  let _ : HasColimitsOfShape κ₀.ord.ToType L :=
    (hasColimitsOfShape_ord_toType_and_preservesColimitsOfShape.{w, v₂, v₁, w, u₂, u₁, w}
      κ₀ κ₀ le_rfl).1 L
  let _ : PreservesColimitsOfShape κ₀.ord.ToType F :=
    ((hasColimitsOfShape_ord_toType_and_preservesColimitsOfShape.{w, v₁, v₂, w, u₁, u₂, w}
      κ₀ κ₀ le_rfl).2 F).2
  let _ : PreservesColimitsOfShape κ₀.ord.ToType G :=
    ((hasColimitsOfShape_ord_toType_and_preservesColimitsOfShape.{w, v₁, v₂, w, u₁, u₂, w}
      κ₀ κ₀ le_rfl).2 G).2
  obtain ⟨κ, _, hκ₀κ, -⟩ := Cardinal.SharplyLT.exists_of_pair κ₀ κ₀
  let _ : IsCardinalAccessibleCategory K κ := hκ₀κ.isCardinalAccessibleCategory K
  let _ : IsCardinalAccessibleCategory L κ := hκ₀κ.isCardinalAccessibleCategory L
  let _ : F.IsCardinalAccessible κ := Functor.isCardinalAccessible_of_le F hκ₀κ.le
  let _ : G.IsCardinalAccessible κ := Functor.isCardinalAccessible_of_le G hκ₀κ.le
  let _ : F.PreservesCardinalPresentable κ :=
    IsCardinalAccessibleCategory.uniformization_aux F hκ₀κ (fun X hX =>
      isCardinalPresentable_monotone _ hκ₀κ.le _
        (Functor.le_inverseImage_isCardinalPresentable F κ₀ X hX))
  exact ⟨κ, inferInstance, isCardinalAccessibleCategory_equifier κ κ₀
    (Cardinal.IsRegular.aleph0_le (Fact.out : κ₀.IsRegular)) hκ₀κ.lt φ ψ⟩

/-- The inclusion of an equifier of accessible natural transformations is accessible. -/
theorem equifier_ι_isAccessible (φ ψ : F ⟶ G)
    [IsAccessibleCategory.{w} K] [IsAccessibleCategory.{w} L]
    [F.IsAccessible.{w}] [G.IsAccessible.{w}] :
    (equifier φ ψ).ι.IsAccessible.{w} := by
  let H : Bool → K ⥤ L := fun b => if b then G else F
  let _ : ∀ b, (H b).IsAccessible.{w} := fun b => by
    cases b
    · change F.IsAccessible.{w}
      infer_instance
    · change G.IsAccessible.{w}
      infer_instance
  obtain ⟨κ₀, _, hK₀, hL₀, hF₀, -⟩ :=
    IsCardinalAccessibleCategory.uniformization_of_small H
  let _ : IsCardinalAccessibleCategory K κ₀ := hK₀
  let _ : IsCardinalAccessibleCategory L κ₀ := hL₀
  let _ : F.IsCardinalAccessible κ₀ := hF₀ false
  let _ : G.IsCardinalAccessible κ₀ := hF₀ true
  let _ : HasColimitsOfShape κ₀.ord.ToType K :=
    (hasColimitsOfShape_ord_toType_and_preservesColimitsOfShape.{w, v₁, v₂, w, u₁, u₂, w}
      κ₀ κ₀ le_rfl).1 K
  let _ : HasColimitsOfShape κ₀.ord.ToType L :=
    (hasColimitsOfShape_ord_toType_and_preservesColimitsOfShape.{w, v₂, v₁, w, u₂, u₁, w}
      κ₀ κ₀ le_rfl).1 L
  let _ : PreservesColimitsOfShape κ₀.ord.ToType F :=
    ((hasColimitsOfShape_ord_toType_and_preservesColimitsOfShape.{w, v₁, v₂, w, u₁, u₂, w}
      κ₀ κ₀ le_rfl).2 F).2
  let _ : PreservesColimitsOfShape κ₀.ord.ToType G :=
    ((hasColimitsOfShape_ord_toType_and_preservesColimitsOfShape.{w, v₁, v₂, w, u₁, u₂, w}
      κ₀ κ₀ le_rfl).2 G).2
  obtain ⟨κ, _, hκ₀κ, -⟩ := Cardinal.SharplyLT.exists_of_pair κ₀ κ₀
  let _ : IsCardinalAccessibleCategory K κ := hκ₀κ.isCardinalAccessibleCategory K
  let _ : IsCardinalAccessibleCategory L κ := hκ₀κ.isCardinalAccessibleCategory L
  let _ : F.IsCardinalAccessible κ := Functor.isCardinalAccessible_of_le F hκ₀κ.le
  let _ : G.IsCardinalAccessible κ := Functor.isCardinalAccessible_of_le G hκ₀κ.le
  exact Functor.isAccessible_of_isCardinalAccessible (equifier φ ψ).ι κ

end CategoryTheory.EquifierAccessible
