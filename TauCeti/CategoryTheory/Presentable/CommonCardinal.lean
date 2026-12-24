/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Presentable.OrdinalChains
public import Mathlib.CategoryTheory.Presentable.Uniformization

/-!
# Common cardinals for finite accessible data

Uniformization and sharp inequality provide a common pair of regular cardinals for a small
family of accessible functors. At the smaller cardinal, all source and target categories have
ordinal-chain colimits and all functors preserve them. At the larger cardinal, all categories
are accessible and all functors are accessible and preserve presentable objects.
-/

@[expose] public section

namespace CategoryTheory

open Limits

universe w vC vD uC uD

private lemma hasChainColimits (C : Type uC) [Category.{vC} C]
    (lam kap : Cardinal.{w}) [Fact lam.IsRegular] [Fact kap.IsRegular]
    [IsCardinalAccessibleCategory C lam] (h : lam ≤ kap) :
    HasColimitsOfShape lam.ord.ToType C :=
  (hasColimitsOfShape_ord_toType_and_preservesColimitsOfShape.{w, vC, vC, vC, uC, uC, uC}
    lam kap h).1 C

private lemma preservesChainColimits {C : Type uC} {D : Type uD}
    [Category.{vC} C] [Category.{vD} D] (F : C ⥤ D)
    (lam kap : Cardinal.{w}) [Fact lam.IsRegular] [Fact kap.IsRegular]
    [F.IsCardinalAccessible lam] (h : lam ≤ kap) :
    PreservesColimitsOfShape lam.ord.ToType F :=
  (hasColimitsOfShape_ord_toType_and_preservesColimitsOfShape.{w, vC, vD, vC, uC, uD, uC}
    lam kap h).2 F |>.2

namespace Functor

variable {C D : Type*} [Category* C] [Category* D]

/-- Preservation of presentable objects lifts along a sharp inequality of regular cardinals. -/
lemma preservesCardinalPresentable_of_sharplyLT
    (F : C ⥤ D) {lam kap : Cardinal.{w}} [Fact lam.IsRegular] [Fact kap.IsRegular]
    [IsCardinalAccessibleCategory C lam] [IsCardinalAccessibleCategory D lam]
    [F.IsCardinalAccessible lam] [F.PreservesCardinalPresentable lam]
    (h : lam.SharplyLT kap) : F.PreservesCardinalPresentable kap :=
  IsCardinalAccessibleCategory.uniformization_aux F h (fun X hX =>
    isCardinalPresentable_monotone _ h.le _
      (Functor.le_inverseImage_isCardinalPresentable F lam X hX))

end Functor

namespace IsCardinalAccessibleCategory

variable {C D : Type*} [Category* C] [Category* D]

/-- Raise uniformized accessible data to a regular cardinal sharply above a chosen cardinal. -/
lemma exists_sharply_above {ι : Type*} (F : ι → C ⥤ D)
    (lam : Cardinal.{w}) [Fact lam.IsRegular]
    [IsCardinalAccessibleCategory C lam] [IsCardinalAccessibleCategory D lam]
    [∀ i, (F i).IsCardinalAccessible lam] [∀ i, (F i).PreservesCardinalPresentable lam] :
    ∃ (kap : Cardinal.{w}) (_ : Fact kap.IsRegular), lam.SharplyLT kap ∧
      IsCardinalAccessibleCategory C kap ∧ IsCardinalAccessibleCategory D kap ∧
      (∀ i, (F i).IsCardinalAccessible kap) ∧
      (∀ i, (F i).PreservesCardinalPresentable kap) ∧
      HasColimitsOfShape lam.ord.ToType C ∧ HasColimitsOfShape lam.ord.ToType D ∧
      ∀ i, PreservesColimitsOfShape lam.ord.ToType (F i) := by
  obtain ⟨kap, hkap, h, -⟩ := Cardinal.SharplyLT.exists_of_pair lam lam
  let _ : Fact kap.IsRegular := hkap
  have hchainC : HasColimitsOfShape lam.ord.ToType C := hasChainColimits C lam kap h.le
  have hchainD : HasColimitsOfShape lam.ord.ToType D := hasChainColimits D lam kap h.le
  have hpres (i : ι) : PreservesColimitsOfShape lam.ord.ToType (F i) :=
    preservesChainColimits (F i) lam kap h.le
  exact ⟨kap, hkap, h, h.isCardinalAccessibleCategory C,
    h.isCardinalAccessibleCategory D,
    fun i => Functor.isCardinalAccessible_of_le (F i) h.le,
    fun i => Functor.preservesCardinalPresentable_of_sharplyLT (F i) h,
    hchainC, hchainD, hpres⟩

/-- Uniformize a small family and choose a sharply larger regular cardinal and chain data. -/
lemma exists_common_cardinal_of_small {ι : Type*} [Small.{w} ι] (F : ι → C ⥤ D)
    [IsAccessibleCategory.{w} C] [IsAccessibleCategory.{w} D]
    [∀ i, Functor.IsAccessible.{w} (F i)] :
    ∃ (lam kap : Cardinal.{w}) (_ : Fact lam.IsRegular) (_ : Fact kap.IsRegular),
      lam.SharplyLT kap ∧ IsCardinalAccessibleCategory C kap ∧
      IsCardinalAccessibleCategory D kap ∧ (∀ i, (F i).IsCardinalAccessible kap) ∧
      (∀ i, (F i).PreservesCardinalPresentable kap) ∧
      HasColimitsOfShape lam.ord.ToType C ∧ HasColimitsOfShape lam.ord.ToType D ∧
      ∀ i, PreservesColimitsOfShape lam.ord.ToType (F i) := by
  obtain ⟨lam, hlam, hC, hD, hF, hP⟩ := uniformization_of_small F
  let _ : Fact lam.IsRegular := hlam
  let _ : IsCardinalAccessibleCategory C lam := hC
  let _ : IsCardinalAccessibleCategory D lam := hD
  let _ : ∀ i, (F i).IsCardinalAccessible lam := hF
  let _ : ∀ i, (F i).PreservesCardinalPresentable lam := hP
  obtain ⟨kap, hkap, h, hC', hD', hF', hP', hchainC, hchainD, hchainF⟩ :=
    exists_sharply_above F lam
  exact ⟨lam, kap, hlam, hkap, h, hC', hD', hF', hP', hchainC, hchainD, hchainF⟩

private abbrev boolPair (F G : C ⥤ D) : Bool → C ⥤ D
  | false => F
  | true => G

private instance boolPair_isAccessible (F G : C ⥤ D)
    [Functor.IsAccessible.{w} F] [Functor.IsAccessible.{w} G] :
    ∀ i, Functor.IsAccessible.{w} (boolPair F G i)
  | false => by change Functor.IsAccessible.{w} F; infer_instance
  | true => by change Functor.IsAccessible.{w} G; infer_instance

/-- Common cardinals and chain data for two accessible functors with the same source and target. -/
lemma exists_common_cardinal_pair (F G : C ⥤ D)
    [IsAccessibleCategory.{w} C] [IsAccessibleCategory.{w} D]
    [Functor.IsAccessible.{w} F] [Functor.IsAccessible.{w} G] :
    ∃ (lam kap : Cardinal.{w}) (_ : Fact lam.IsRegular) (_ : Fact kap.IsRegular),
      lam.SharplyLT kap ∧ IsCardinalAccessibleCategory C kap ∧
      IsCardinalAccessibleCategory D kap ∧ F.IsCardinalAccessible kap ∧
      G.IsCardinalAccessible kap ∧ F.PreservesCardinalPresentable kap ∧
      G.PreservesCardinalPresentable kap ∧ HasColimitsOfShape lam.ord.ToType C ∧
      HasColimitsOfShape lam.ord.ToType D ∧ PreservesColimitsOfShape lam.ord.ToType F ∧
      PreservesColimitsOfShape lam.ord.ToType G := by
  obtain ⟨lam, kap, hlam, hkap, h, hC, hD, hF, hP, hchainC, hchainD, hchain⟩ :=
    exists_common_cardinal_of_small.{w} (boolPair F G)
  exact ⟨lam, kap, hlam, hkap, h, hC, hD, hF false, hF true, hP false, hP true,
    hchainC, hchainD, hchain false, hchain true⟩

/-- Common cardinals and chain data for one accessible functor. -/
lemma exists_common_cardinal (F : C ⥤ D)
    [IsAccessibleCategory.{w} C] [IsAccessibleCategory.{w} D]
    [Functor.IsAccessible.{w} F] :
    ∃ (lam kap : Cardinal.{w}) (_ : Fact lam.IsRegular) (_ : Fact kap.IsRegular),
      lam.SharplyLT kap ∧ IsCardinalAccessibleCategory C kap ∧
      IsCardinalAccessibleCategory D kap ∧ F.IsCardinalAccessible kap ∧
      F.PreservesCardinalPresentable kap ∧ HasColimitsOfShape lam.ord.ToType C ∧
      HasColimitsOfShape lam.ord.ToType D ∧ PreservesColimitsOfShape lam.ord.ToType F := by
  obtain ⟨lam, kap, hlam, hkap, h, hC, hD, hF, -, hP, -, hchainC, hchainD,
    hchainF, -⟩ := exists_common_cardinal_pair F F
  exact ⟨lam, kap, hlam, hkap, h, hC, hD, hF, hP, hchainC, hchainD, hchainF⟩

/-- Common cardinals and chain data for the two functors in an accessible cospan. -/
lemma exists_common_cardinal_cospan
    {A B E : Type*} [Category* A] [Category* B] [Category* E]
    (F : A ⥤ B) (G : E ⥤ B) [IsAccessibleCategory.{w} A]
    [IsAccessibleCategory.{w} B] [IsAccessibleCategory.{w} E]
    [Functor.IsAccessible.{w} F] [Functor.IsAccessible.{w} G] :
    ∃ (lam kap : Cardinal.{w}) (_ : Fact lam.IsRegular) (_ : Fact kap.IsRegular),
      lam.SharplyLT kap ∧ IsCardinalAccessibleCategory A kap ∧
      IsCardinalAccessibleCategory B kap ∧ IsCardinalAccessibleCategory E kap ∧
      F.IsCardinalAccessible kap ∧ G.IsCardinalAccessible kap ∧
      F.PreservesCardinalPresentable kap ∧ G.PreservesCardinalPresentable kap ∧
      HasColimitsOfShape lam.ord.ToType A ∧ HasColimitsOfShape lam.ord.ToType B ∧
      HasColimitsOfShape lam.ord.ToType E ∧ PreservesColimitsOfShape lam.ord.ToType F ∧
      PreservesColimitsOfShape lam.ord.ToType G := by
  obtain ⟨lam, hlam, hA, hB, hE, -, hF, hG, hFP, hGP⟩ := uniformization_pair F G
  let _ : Fact lam.IsRegular := hlam
  let _ : IsCardinalAccessibleCategory A lam := hA
  let _ : IsCardinalAccessibleCategory B lam := hB
  let _ : IsCardinalAccessibleCategory E lam := hE
  let _ : F.IsCardinalAccessible lam := hF
  let _ : G.IsCardinalAccessible lam := hG
  let _ : F.PreservesCardinalPresentable lam := hFP
  let _ : G.PreservesCardinalPresentable lam := hGP
  obtain ⟨kap, hkap, h, -⟩ := Cardinal.SharplyLT.exists_of_pair lam lam
  let _ : Fact kap.IsRegular := hkap
  have hchainA : HasColimitsOfShape lam.ord.ToType A := hasChainColimits A lam kap h.le
  have hchainB : HasColimitsOfShape lam.ord.ToType B := hasChainColimits B lam kap h.le
  have hchainE : HasColimitsOfShape lam.ord.ToType E := hasChainColimits E lam kap h.le
  have hpresF : PreservesColimitsOfShape lam.ord.ToType F :=
    preservesChainColimits F lam kap h.le
  have hpresG : PreservesColimitsOfShape lam.ord.ToType G :=
    preservesChainColimits G lam kap h.le
  exact ⟨lam, kap, hlam, hkap, h, h.isCardinalAccessibleCategory A,
    h.isCardinalAccessibleCategory B, h.isCardinalAccessibleCategory E,
    Functor.isCardinalAccessible_of_le F h.le, Functor.isCardinalAccessible_of_le G h.le,
    Functor.preservesCardinalPresentable_of_sharplyLT F h,
    Functor.preservesCardinalPresentable_of_sharplyLT G h,
    hchainA, hchainB, hchainE, hpresF, hpresG⟩

end IsCardinalAccessibleCategory

end CategoryTheory
