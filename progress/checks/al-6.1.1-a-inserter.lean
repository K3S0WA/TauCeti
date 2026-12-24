/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Inserter.Accessible
public import Mathlib.CategoryTheory.Inserter.Limits
public import Mathlib.CategoryTheory.Presentable.Dense
public import Mathlib.CategoryTheory.Presentable.Retracts

import TauCeti.CategoryTheory.Presentable.OrdinalChains
import Mathlib.CategoryTheory.Presentable.Uniformization
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small

/-!
# Accessible limits of inserters

Under the `(κ, lam)` hypotheses of AccessibleLimits §2.1.4, an inserter of two
`κ`-accessible functors is `κ`-accessible when the source functor preserves
`κ`-presentable objects. Its projection detects `κ`-presentability and preserves
`κ`-filtered colimits and the required ordinal-chain colimits.

The proof uses the final projection from the accepted pentagon construction to
reflect the canonical dense presentation of the underlying object.

The chain-colimit hypothesis on `L` is retained as part of the roadmap's standing
`(κ, lam)` hypotheses, although the direct presentation does not use it.
-/

@[expose] public section

namespace CategoryTheory.Inserter.Accessible

open Limits

universe w v₁ v₂ u₁ u₂

variable {K : Type u₁} {L : Type u₂} [Category.{v₁} K] [Category.{v₂} L]
  {F G : K ⥤ L}

/-- The inserter projection is faithful, so local smallness descends from `K`. -/
instance locallySmall_inserter [LocallySmall.{w} K] : LocallySmall.{w} (Inserter F G) :=
  locallySmall_of_faithful (Inserter.proj F G)

/-- Inserters over a small object property form a small property, using the structure
maps as part of the indexing type. -/
instance small_inverseImage_proj (P : ObjectProperty K) [ObjectProperty.Small.{w} P]
    [LocallySmall.{w} L] :
    ObjectProperty.Small.{w} (P.inverseImage (Inserter.proj F G)) :=
  small_of_surjective
    (α := Σ X : Subtype P, F.obj X.val ⟶ G.obj X.val)
    (f := fun ⟨X, f⟩ ↦ ⟨Inserter.mk (obj := X.val) f, X.property⟩)
    (fun E ↦ ⟨⟨⟨E.val.obj, E.property⟩, E.val.hom⟩, rfl⟩)

/-- Essential smallness of inserters follows by transporting structure maps along
isomorphisms of their underlying objects. -/
instance essentiallySmall_inverseImage_proj (P : ObjectProperty K)
    [ObjectProperty.EssentiallySmall.{w} P]
    [LocallySmall.{w} L] :
    ObjectProperty.EssentiallySmall.{w} (P.inverseImage (Inserter.proj F G)) := by
  obtain ⟨Q, _, -, hQ'⟩ := ObjectProperty.EssentiallySmall.exists_small_le.{w} P
  refine ⟨Q.inverseImage (Inserter.proj F G), inferInstance, fun E hE ↦ ?_⟩
  obtain ⟨X, hX, ⟨e⟩⟩ := hQ' E.obj hE
  exact ⟨Inserter.mk (obj := X) (F.map e.inv ≫ E.hom ≫ G.map e.hom),
    hX, ⟨Inserter.mkIso e⟩⟩

/-- The canonical presentable-underlying diagram is dense at every inserter. -/
theorem isDenseAt_presentableUnderlying (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (E : Inserter F G)
    [IsCardinalAccessibleCategory K κ] [IsCardinalAccessibleCategory L κ]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [_hchainL : HasColimitsOfShape lam.ord.ToType L]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι.isDenseAt E := by
  have hlam : HasCardinalLT lam.ord.ToType κ := by
    rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_toType, Cardinal.card_ord]
    exact hlamκ
  let _ : Nonempty lam.ord.ToType := Cardinal.nonempty_ord_toType
    (ne_of_gt (Cardinal.aleph0_pos.trans_le hlam₀))
  let _ : OrderBot lam.ord.ToType := WellFoundedLT.toOrderBot _
  let _ : NoMaxOrder lam.ord.ToType := Cardinal.noMaxOrder hlam₀
  let _ : IsCardinalFiltered (CostructuredArrow
      ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι E) κ :=
    isCardinalFiltered_costructuredArrow κ lam.ord.ToType hlam E
  let _ : (presentableProjection κ E).Final :=
    final_presentableProjection κ lam.ord.ToType hlam E
  have : HasColimitsOfShape (CostructuredArrow
      ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι E) K :=
    HasCardinalFilteredColimits.hasColimitsOfShape K κ _
  have : PreservesColimitsOfShape (CostructuredArrow
      ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι E) F :=
    F.preservesColimitsOfShape_of_isCardinalAccessible_of_essentiallySmall κ _
  exact ⟨isColimitOfReflects (Inserter.proj F G)
    ((Functor.Final.isColimitWhiskerEquiv (presentableProjection κ E) _).symm
      ((isCardinalPresentable K κ).ι.denseAt E.obj))⟩

/-- Presentable-underlying inserters form a `κ`-filtered generator. -/
theorem isCardinalFilteredGenerator_presentableUnderlying
    (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory K κ] [IsCardinalAccessibleCategory L κ]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [_hchainL : HasColimitsOfShape lam.ord.ToType L]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    ((isCardinalPresentable K κ).inverseImage
      (Inserter.proj F G)).IsCardinalFilteredGenerator κ := by
  have hlam : HasCardinalLT lam.ord.ToType κ := by
    rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_toType, Cardinal.card_ord]
    exact hlamκ
  let _ : Nonempty lam.ord.ToType := Cardinal.nonempty_ord_toType
    (ne_of_gt (Cardinal.aleph0_pos.trans_le hlam₀))
  let _ : OrderBot lam.ord.ToType := WellFoundedLT.toOrderBot _
  let _ : NoMaxOrder lam.ord.ToType := Cardinal.noMaxOrder hlam₀
  refine ObjectProperty.IsCardinalFilteredGenerator.mk' (fun X hX ↦ ?_) (fun E ↦ ?_)
  · change IsCardinalPresentable X κ
    change IsCardinalPresentable X.obj κ at hX
    let _ := hX
    infer_instance
  · let _ : IsCardinalFiltered (CostructuredArrow
        ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι E) κ :=
      isCardinalFiltered_costructuredArrow κ lam.ord.ToType hlam E
    let _ : ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι.IsDense :=
      ⟨fun E ↦ isDenseAt_presentableUnderlying (F := F) (G := G)
        κ lam hlam₀ hlamκ E⟩
    exact ⟨_, inferInstance, inferInstance, inferInstance,
      ⟨_, _, ((isCardinalPresentable K κ).inverseImage
        (Inserter.proj F G)).ι.denseAt E⟩, fun j ↦ j.left.property⟩

/-- `κ`-filtered colimits of inserters are computed on underlying objects. -/
instance hasCardinalFilteredColimits_inserter (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits K κ] [F.IsCardinalAccessible κ] :
    HasCardinalFilteredColimits (Inserter F G) κ where
  hasColimitsOfShape' J _ _ := by
    have := HasCardinalFilteredColimits.hasColimitsOfShape K κ J
    have := F.preservesColimitsOfShape_of_isCardinalAccessible κ J
    infer_instance

/-- The inserter projection is `κ`-accessible. -/
instance proj_isCardinalAccessible (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits K κ] [F.IsCardinalAccessible κ] :
    (Inserter.proj F G).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    have := HasCardinalFilteredColimits.hasColimitsOfShape K κ J
    have := F.preservesColimitsOfShape_of_isCardinalAccessible κ J
    infer_instance

/-- The inserter projection preserves the required ordinal-chain colimits. -/
instance proj_preservesColimitsOfShape_ord (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType K] [PreservesColimitsOfShape lam.ord.ToType F] :
    PreservesColimitsOfShape lam.ord.ToType (Inserter.proj F G) := by
  infer_instance

/-- The inserter projection is conservative. -/
theorem proj_conservative : (Inserter.proj F G).ReflectsIsomorphisms := by
  infer_instance

/-- Presentability in the inserter is the retract closure of presentable-underlying objects. -/
theorem isCardinalPresentable_eq_retractClosure (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory K κ] [IsCardinalAccessibleCategory L κ]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [_hchainL : HasColimitsOfShape lam.ord.ToType L]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    isCardinalPresentable (Inserter F G) κ =
      ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).retractClosure :=
  (isCardinalFilteredGenerator_presentableUnderlying
    κ lam hlam₀ hlamκ).isPresentable_eq_retractClosure

/-- Under the `(κ, lam)` hypotheses, the inserter is `κ`-accessible. -/
theorem isCardinalAccessibleCategory_inserter (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory K κ] [IsCardinalAccessibleCategory L κ]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [_hchainL : HasColimitsOfShape lam.ord.ToType L]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    IsCardinalAccessibleCategory (Inserter F G) κ where
  exists_generator := ⟨_, inferInstance,
    isCardinalFilteredGenerator_presentableUnderlying κ lam hlam₀ hlamκ⟩

/-- The presentable-underlying property is exactly presentability in the inserter. -/
theorem presentableUnderlying_eq_isCardinalPresentable
    (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory K κ] [IsCardinalAccessibleCategory L κ]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [_hchainL : HasColimitsOfShape lam.ord.ToType L]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    (isCardinalPresentable K κ).inverseImage (Inserter.proj F G) =
      isCardinalPresentable (Inserter F G) κ := by
  rw [isCardinalPresentable_eq_retractClosure κ lam hlam₀ hlamκ,
    ObjectProperty.retractClosure_eq_self]

/-- An inserter is `κ`-presentable exactly when its underlying object is. -/
theorem isCardinalPresentable_inserter_iff (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (X : Inserter F G)
    [IsCardinalAccessibleCategory K κ] [IsCardinalAccessibleCategory L κ]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [_hchainL : HasColimitsOfShape lam.ord.ToType L]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    IsCardinalPresentable X κ ↔ IsCardinalPresentable X.obj κ := by
  change isCardinalPresentable (Inserter F G) κ X ↔
    (isCardinalPresentable K κ).inverseImage (Inserter.proj F G) X
  rw [presentableUnderlying_eq_isCardinalPresentable κ lam hlam₀ hlamκ]

/-- The projection preserves `κ`-presentable objects. -/
theorem proj_preservesCardinalPresentable (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory K κ] [IsCardinalAccessibleCategory L κ]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [_hchainL : HasColimitsOfShape lam.ord.ToType L]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    (Inserter.proj F G).PreservesCardinalPresentable κ where
  le_inverseImage_isCardinalPresentable X hX :=
    (isCardinalPresentable_inserter_iff κ lam hlam₀ hlamκ X).mp hX

/-- The projection reflects `κ`-presentable objects. -/
theorem isCardinalPresentable_of_proj (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (X : Inserter F G)
    [IsCardinalAccessibleCategory K κ] [IsCardinalAccessibleCategory L κ]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [_hchainL : HasColimitsOfShape lam.ord.ToType L]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G]
    [IsCardinalPresentable X.obj κ] : IsCardinalPresentable X κ :=
  (isCardinalPresentable_inserter_iff κ lam hlam₀ hlamκ X).mpr inferInstance

/-- **AccessibleLimits §6.1.1**: the inserter of accessible functors between accessible
categories is accessible, with no cardinal parameters in its conclusion. -/
theorem isAccessibleCategory_inserter
    [IsAccessibleCategory.{w} K] [IsAccessibleCategory.{w} L]
    [F.IsAccessible.{w}] [G.IsAccessible.{w}] :
    IsAccessibleCategory.{w} (Inserter F G) := by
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
  exact ⟨κ, inferInstance, isCardinalAccessibleCategory_inserter κ κ₀
    (Cardinal.IsRegular.aleph0_le (Fact.out : κ₀.IsRegular)) hκ₀κ.lt⟩

/-- The projection of an inserter of accessible functors is accessible. -/
theorem proj_isAccessible
    [IsAccessibleCategory.{w} K] [IsAccessibleCategory.{w} L]
    [F.IsAccessible.{w}] [G.IsAccessible.{w}] :
    (Inserter.proj F G).IsAccessible.{w} := by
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
  exact Functor.isAccessible_of_isCardinalAccessible (Inserter.proj F G) κ

end CategoryTheory.Inserter.Accessible
