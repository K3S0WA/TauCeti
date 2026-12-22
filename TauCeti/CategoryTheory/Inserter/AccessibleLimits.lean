/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Inserter.Accessible
public import TauCeti.CategoryTheory.ObjectProperty.CardinalInd
public import TauCeti.CategoryTheory.Presentable.FullyFaithful
public import Mathlib.CategoryTheory.Inserter.Limits
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Comma.LocallySmall

import Mathlib.CategoryTheory.Presentable.Adjunction

/-!
# Accessibility of inserters

For a regular `κ` and an arbitrary infinite `lam < κ`, an inserter of `κ`-accessible
functors is `κ`-accessible when the source functor preserves `κ`-presentable objects.
Presentability is detected by the underlying object. The projection preserves `κ`-filtered
colimits and colimits of `lam`-chains, is conservative, and preserves and reflects
`κ`-presentable objects.

The proof identifies the whole inserter with the `κ`-filtered colimit closure of its
presentable-underlying objects. Finality of the projection between the canonical diagrams
transports the dense presentation of the underlying object, and reflection by the inserter
projection lifts it to the inserter. The generic `cardinalInd` generator and retract
characterizations then give accessibility and the forward presentability direction.
Smallness of the generators uses smallness of the hom types of inserter structures over a
small family of underlying presentables.

Only the source functor is assumed to preserve `κ`-presentable objects.

## Main results

* `CategoryTheory.Inserter.AccessibleLimits.top_eq_cardinalInd`: the generating-property
  identification.
* `CategoryTheory.Inserter.AccessibleLimits.isCardinalAccessibleCategory_inserter`:
  accessibility.
* `CategoryTheory.Inserter.AccessibleLimits.isCardinalPresentable_inserter_iff`:
  presentability in the inserter is equivalent to presentability of the underlying object.
* `CategoryTheory.Inserter.AccessibleLimits.proj_isCardinalAccessible` and
  `CategoryTheory.Inserter.AccessibleLimits.proj_preservesColimitsOfShape_ord`: preservation
  by the projection.

## References

* L. Positselski, *Notes on limits of accessible categories*, Theorem 4.1, p. 9.
-/

public section

namespace CategoryTheory.Inserter.AccessibleLimits

open CategoryTheory Limits

universe w

variable {K L : Type*} [Category* K] [Category* L] {F G : K ⥤ L}

private lemma essentiallySmall_presentableUnderlying (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory K κ] [IsCardinalAccessibleCategory L κ] :
    ObjectProperty.EssentiallySmall.{w}
      ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)) := by
  let _ : LocallySmall.{w} (Inserter F G) :=
    locallySmall_of_faithful (Inserter.proj F G)
  obtain ⟨ι, X, hX⟩ := ObjectProperty.EssentiallySmall.exists_eq_isoClosure_ofObj
    (isCardinalPresentable K κ)
  let Y : (Σ i, Shrink.{w} (F.obj (X i) ⟶ G.obj (X i))) → Inserter F G :=
    fun x ↦ { obj := X x.1, hom := (equivShrink _).symm x.2 }
  refine ⟨ObjectProperty.ofObj Y, inferInstance, fun E hE ↦ ?_⟩
  change isCardinalPresentable K κ E.obj at hE
  rw [hX] at hE
  obtain ⟨Z, hZ, ⟨e⟩⟩ := hE
  rw [ObjectProperty.ofObj_iff] at hZ
  obtain ⟨i, rfl⟩ := hZ
  let σ : F.obj (X i) ⟶ G.obj (X i) := F.map e.inv ≫ E.hom ≫ G.map e.hom
  let j : Σ i, Shrink.{w} (F.obj (X i) ⟶ G.obj (X i)) := ⟨i, equivShrink _ σ⟩
  simp only [ObjectProperty.prop_isoClosure_iff, ObjectProperty.ofObj_iff]
  refine ⟨Y j, ⟨j, rfl⟩, ⟨Inserter.mkIso e (E' := Y j) ?_⟩⟩
  dsimp [Y, j]
  simp [σ]

private lemma isDenseAt_presentableUnderlying (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory K κ] [IsCardinalAccessibleCategory L κ]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
    [F.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [HasColimitsOfShape lam.ord.ToType L]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G]
    (E : Inserter F G) :
    ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι.isDenseAt E := by
  have hlam : HasCardinalLT lam.ord.ToType κ := by
    rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_toType, Cardinal.card_ord]
    exact hlamκ
  let _ : Nonempty lam.ord.ToType := Cardinal.nonempty_ord_toType
    (ne_of_gt (Cardinal.aleph0_pos.trans_le hlam₀))
  let _ : OrderBot lam.ord.ToType := WellFoundedLT.toOrderBot _
  let _ : NoMaxOrder lam.ord.ToType := Cardinal.noMaxOrder hlam₀
  let _ : LocallySmall.{w} (Inserter F G) :=
    locallySmall_of_faithful (Inserter.proj F G)
  let _ : ObjectProperty.EssentiallySmall.{w}
      ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)) :=
    essentiallySmall_presentableUnderlying κ
  let _ : IsCardinalFiltered (CostructuredArrow
      ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι E) κ :=
    Accessible.isCardinalFiltered_costructuredArrow κ lam.ord.ToType hlam E
  let _ : (Accessible.presentableProjection κ E).Final :=
    Accessible.final_presentableProjection κ lam.ord.ToType hlam E
  let _ : HasColimitsOfShape (CostructuredArrow
      ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι E) K :=
    HasCardinalFilteredColimits.hasColimitsOfShape K κ _
  let _ : PreservesColimitsOfShape (CostructuredArrow
      ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι E) F :=
    F.preservesColimitsOfShape_of_isCardinalAccessible_of_essentiallySmall κ _
  exact ⟨isColimitOfReflects (Inserter.proj F G)
    ((Functor.Final.isColimitWhiskerEquiv (Accessible.presentableProjection κ E) _).symm
      ((isCardinalPresentable K κ).ι.denseAt E.obj))⟩

private lemma presentableUnderlying_le (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory K κ] [F.IsCardinalAccessible κ]
    [G.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ] :
    (isCardinalPresentable K κ).inverseImage (Inserter.proj F G) ≤
      isCardinalPresentable (Inserter F G) κ := by
  intro X hX
  change IsCardinalPresentable X.obj κ at hX
  let _ := hX
  infer_instance

/-- The whole inserter is the `κ`-filtered colimit closure of its presentable-underlying
objects, under the `(κ, lam)` hypotheses. This is the generating-property form of
AccessibleLimits §2.1.4. -/
theorem top_eq_cardinalInd (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory K κ] [IsCardinalAccessibleCategory L κ]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
    [F.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [HasColimitsOfShape lam.ord.ToType L]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    (⊤ : ObjectProperty (Inserter F G)) =
      ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).cardinalInd κ := by
  apply le_antisymm _ le_top
  intro E _
  have hlam : HasCardinalLT lam.ord.ToType κ := by
    rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_toType, Cardinal.card_ord]
    exact hlamκ
  let _ : Nonempty lam.ord.ToType := Cardinal.nonempty_ord_toType
    (ne_of_gt (Cardinal.aleph0_pos.trans_le hlam₀))
  let _ : OrderBot lam.ord.ToType := WellFoundedLT.toOrderBot _
  let _ : NoMaxOrder lam.ord.ToType := Cardinal.noMaxOrder hlam₀
  let _ : LocallySmall.{w} (Inserter F G) :=
    locallySmall_of_faithful (Inserter.proj F G)
  let _ : ObjectProperty.EssentiallySmall.{w}
      ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)) :=
    essentiallySmall_presentableUnderlying κ
  let _ : IsCardinalFiltered (CostructuredArrow
      ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι E) κ :=
    Accessible.isCardinalFiltered_costructuredArrow κ lam.ord.ToType hlam E
  obtain ⟨hc⟩ := isDenseAt_presentableUnderlying κ lam hlam₀ hlamκ E
  exact ObjectProperty.cardinalInd.of_essentiallySmall_index
    ⟨_, _, hc⟩ (fun j ↦ j.left.property)

/-- An inserter has `κ`-filtered colimits when its underlying category has them and its
source functor preserves them. -/
instance hasCardinalFilteredColimits_inserter (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory K κ] [F.IsCardinalAccessible κ] :
    HasCardinalFilteredColimits (Inserter F G) κ where
  hasColimitsOfShape' J _ _ := by
    have := HasCardinalFilteredColimits.hasColimitsOfShape K κ J
    have := F.preservesColimitsOfShape_of_isCardinalAccessible κ J
    infer_instance

/-- Under the `(κ, lam)` hypotheses, an inserter is `κ`-accessible if its source functor
preserves `κ`-presentable objects. No presentability hypothesis is made on the target
functor. -/
theorem isCardinalAccessibleCategory_inserter (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory K κ] [IsCardinalAccessibleCategory L κ]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
    [F.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [HasColimitsOfShape lam.ord.ToType L]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    IsCardinalAccessibleCategory (Inserter F G) κ := by
  let P := (isCardinalPresentable K κ).inverseImage (Inserter.proj F G)
  let Q := P.cardinalInd κ
  have hP : P ≤ isCardinalPresentable (Inserter F G) κ := presentableUnderlying_le κ
  have hQ : Q = ⊤ := (top_eq_cardinalInd κ lam hlam₀ hlamκ).symm
  let _ : LocallySmall.{w} (Inserter F G) :=
    locallySmall_of_faithful (Inserter.proj F G)
  let _ : ObjectProperty.EssentiallySmall.{w} P := essentiallySmall_presentableUnderlying κ
  let _ : (⊤ : ObjectProperty (Inserter F G)).IsClosedUnderCardinalFilteredColimits κ :=
    ⟨fun J _ _ ↦ inferInstance⟩
  let _ : Q.ι.IsCardinalAccessible κ := by rw [hQ]; infer_instance
  let _ : ObjectProperty.EssentiallySmall.{w} (P.inverseImage Q.ι) :=
    .of_le (Q := (ObjectProperty.ιOfLE (P.le_cardinalInd κ)).essImage)
      fun X hX ↦ ⟨⟨X.obj, hX⟩, ⟨Iso.refl _⟩⟩
  have hg : (P.inverseImage Q.ι).IsCardinalFilteredGenerator κ :=
    ObjectProperty.isCardinalFilteredGenerator_inverseImage_ι hP
      (P.le_cardinalInd κ) le_rfl
  have hg' : HasCardinalFilteredGenerator Q.FullSubcategory κ :=
    hg.hasCardinalFilteredGenerator
  have hc : HasCardinalFilteredColimits Q.FullSubcategory κ := by
    rw [hQ]
    infer_instance
  let _ := hg'
  let _ := hc
  have h : IsCardinalAccessibleCategory Q.FullSubcategory κ := {}
  rw [hQ] at h
  let _ := h
  exact (ObjectProperty.topEquivalence (Inserter F G)).isCardinalAccessibleCategory κ

/-- Presentability in an inserter is equivalent to presentability of its underlying object,
under the `(κ, lam)` hypotheses. The forward direction is the generic `cardinalInd` retract
characterization mapped through the projection; the reverse is Mathlib's public instance. -/
theorem isCardinalPresentable_inserter_iff (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory K κ] [IsCardinalAccessibleCategory L κ]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
    [F.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [HasColimitsOfShape lam.ord.ToType L]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G]
    (X : Inserter F G) :
    IsCardinalPresentable X κ ↔ IsCardinalPresentable X.obj κ := by
  let P := (isCardinalPresentable K κ).inverseImage (Inserter.proj F G)
  have hP : P ≤ isCardinalPresentable (Inserter F G) κ := presentableUnderlying_le κ
  let _ : IsCardinalAccessibleCategory (Inserter F G) κ :=
    isCardinalAccessibleCategory_inserter κ lam hlam₀ hlamκ
  let _ : (P.cardinalInd κ).IsClosedUnderCardinalFilteredColimits κ :=
    ObjectProperty.isClosedUnderCardinalFilteredColimits_cardinalInd hP
  constructor
  · intro hX
    have hmem : P.cardinalInd κ X := by
      rw [← top_eq_cardinalInd κ lam hlam₀ hlamκ]
      trivial
    let Y : (P.cardinalInd κ).FullSubcategory := ⟨X, hmem⟩
    have hY : IsCardinalPresentable Y κ :=
      (P.cardinalInd κ).fullyFaithfulι.isCardinalPresentable_of_obj hX
    obtain ⟨Z, hZ, ⟨r⟩⟩ :=
      (ObjectProperty.isCardinalPresentable_cardinalInd_iff_retractClosure hP Y).mp hY
    change IsCardinalPresentable Z.obj κ at hZ
    let _ : IsCardinalPresentable ((Inserter.proj F G).obj Z) κ := hZ
    exact (r.map (Inserter.proj F G)).isCardinalPresentable κ
  · intro hX
    let _ := hX
    infer_instance

/-- The inserter projection preserves `κ`-filtered colimits when the underlying category
has them and the source functor preserves them. -/
instance proj_isCardinalAccessible (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory K κ] [F.IsCardinalAccessible κ] :
    (Inserter.proj F G).IsCardinalAccessible κ := by
  constructor
  intro J _ _
  have := HasCardinalFilteredColimits.hasColimitsOfShape K κ J
  have := F.preservesColimitsOfShape_of_isCardinalAccessible κ J
  infer_instance

/-- The inserter projection preserves colimits of `lam`-chains when the underlying category
has them and the source functor preserves them. -/
instance proj_preservesColimitsOfShape_ord (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType K] [PreservesColimitsOfShape lam.ord.ToType F] :
    PreservesColimitsOfShape lam.ord.ToType (Inserter.proj F G) := by
  infer_instance

/-- The inserter projection is conservative; in Mathlib this is the typeclass
`Functor.ReflectsIsomorphisms`. -/
theorem proj_conservative : (Inserter.proj F G).ReflectsIsomorphisms := by
  infer_instance

/-- Under the `(κ, lam)` hypotheses, the inserter projection preserves `κ`-presentable
objects. -/
theorem proj_preservesCardinalPresentable (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory K κ] [IsCardinalAccessibleCategory L κ]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
    [F.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [HasColimitsOfShape lam.ord.ToType L]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    (Inserter.proj F G).PreservesCardinalPresentable κ where
  le_inverseImage_isCardinalPresentable X hX :=
    (isCardinalPresentable_inserter_iff κ lam hlam₀ hlamκ X).mp hX

/-- Under the `(κ, lam)` hypotheses, the inserter projection reflects `κ`-presentable
objects. -/
theorem isCardinalPresentable_of_proj_obj (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory K κ] [IsCardinalAccessibleCategory L κ]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
    [F.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [HasColimitsOfShape lam.ord.ToType L]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G]
    (X : Inserter F G) [IsCardinalPresentable ((Inserter.proj F G).obj X) κ] :
    IsCardinalPresentable X κ :=
  (isCardinalPresentable_inserter_iff κ lam hlam₀ hlamκ X).mpr (by
    simpa only [Inserter.proj_obj] using
      (inferInstance : IsCardinalPresentable ((Inserter.proj F G).obj X) κ))

end CategoryTheory.Inserter.AccessibleLimits
