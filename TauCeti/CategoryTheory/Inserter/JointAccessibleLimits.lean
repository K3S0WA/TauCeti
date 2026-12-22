/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Inserter.AccessibleLimits
public import TauCeti.CategoryTheory.ObjectProperty.CardinalInd
public import TauCeti.CategoryTheory.Presentable.FullyFaithful
public import TauCeti.CategoryTheory.Presentable.Pi

import Mathlib.CategoryTheory.Presentable.Adjunction

/-!
# Accessible limits of joint inserters

For a regular `κ` and an arbitrary infinite `lam < κ`, let `K` and `L` be `κ`-accessible
categories with colimits of `lam`-chains. The joint inserter of fewer than `κ` pairs of
`κ`-accessible functors which preserve these chains is `κ`-accessible when every source functor
preserves `κ`-presentable objects. Its projection detects `κ`-presentability, preserves
`κ`-filtered colimits and colimits of `lam`-chains, is conservative, and preserves and reflects
`κ`-presentable objects.

The family is packed with `Functor.pi'`. Finality of the canonical presentable projection for
the packed ordinary inserter gives a dense presentation by presentable-underlying objects.
The whole joint inserter is their `cardinalInd` closure. The generic generator and retract
characterizations then give accessibility and presentability, without invoking ordinary
inserter accessibility. No target functor is assumed to preserve presentable objects.

## References

* L. Positselski, *Notes on limits of accessible categories*, Remark 4.6, p. 17.
-/

@[expose] public section

namespace CategoryTheory

open Limits

universe w t

variable {K L : Type*} [Category* K] [Category* L]
variable {ι : Type t} (F G : ι → K ⥤ L)

/-- The joint inserter of a family of parallel pairs is the ordinary inserter of the two
functors obtained by packing their targets into a product category. -/
abbrev jointInserter := Inserter (Functor.pi' F) (Functor.pi' G)

namespace JointInserter

variable {F G}

/-- Construct a joint-inserter object from an object and its family of structure maps. -/
def mk (X : K) (hom : ∀ i, (F i).obj X ⟶ (G i).obj X) : jointInserter F G where
  obj := X
  hom := hom

@[simp] lemma mk_obj (X : K) (hom : ∀ i, (F i).obj X ⟶ (G i).obj X) :
    (mk (F := F) (G := G) X hom).obj = X := rfl

@[simp] lemma mk_hom (X : K) (hom : ∀ i, (F i).obj X ⟶ (G i).obj X) (i : ι) :
    (mk (F := F) (G := G) X hom).hom i = hom i := rfl

/-- Construct a joint-inserter morphism from a morphism satisfying every component square. -/
def homMk {X Y : jointInserter F G} (hom : X.obj ⟶ Y.obj)
    (comm : ∀ i, (F i).map hom ≫ Y.hom i = X.hom i ≫ (G i).map hom) : X ⟶ Y where
  hom := hom
  comm := funext comm

@[simp] lemma homMk_hom {X Y : jointInserter F G} (hom : X.obj ⟶ Y.obj)
    (comm : ∀ i, (F i).map hom ≫ Y.hom i = X.hom i ≫ (G i).map hom) :
    (homMk hom comm).hom = hom := rfl

/-- A joint-inserter morphism satisfies the inserter square at every component. -/
lemma comm {X Y : jointInserter F G} (f : X ⟶ Y) (i : ι) :
    (F i).map f.hom ≫ Y.hom i = X.hom i ≫ (G i).map f.hom :=
  congrFun (Inserter.comm f) i

/-- The projection from a joint inserter is the ordinary projection of its packed inserter. -/
abbrev proj (F G : ι → K ⥤ L) : jointInserter F G ⥤ K :=
  Inserter.proj (Functor.pi' F) (Functor.pi' G)

@[simp] lemma proj_obj (X : jointInserter F G) : (proj F G).obj X = X.obj := rfl

end JointInserter

namespace JointInserterAccessible

variable {F G}

private lemma presentableUnderlying_le (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (hι : HasCardinalLT ι κ) [IsCardinalAccessibleCategory K κ]
    [IsCardinalAccessibleCategory L κ] [∀ i, (F i).IsCardinalAccessible κ]
    [∀ i, (G i).IsCardinalAccessible κ] [∀ i, (F i).PreservesCardinalPresentable κ] :
    (isCardinalPresentable K κ).inverseImage (JointInserter.proj F G) ≤
      isCardinalPresentable (jointInserter F G) κ := by
  intro X hX
  change IsCardinalPresentable X.obj κ at hX
  let _ := hX
  let _ := Functor.isCardinalAccessible_pi' F κ
  let _ := Functor.isCardinalAccessible_pi' G κ
  let _ := Functor.preservesCardinalPresentable_pi' F κ hι
  infer_instance

/-- The whole joint inserter is the `κ`-filtered colimit closure of its objects whose
underlying object is `κ`-presentable. -/
theorem top_eq_cardinalInd (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (hι : HasCardinalLT ι κ)
    [IsCardinalAccessibleCategory K κ] [IsCardinalAccessibleCategory L κ]
    [∀ i, (F i).IsCardinalAccessible κ] [∀ i, (G i).IsCardinalAccessible κ]
    [∀ i, (F i).PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [HasColimitsOfShape lam.ord.ToType L]
    [∀ i, PreservesColimitsOfShape lam.ord.ToType (F i)]
    [∀ i, PreservesColimitsOfShape lam.ord.ToType (G i)] :
    (⊤ : ObjectProperty (jointInserter F G)) =
      ((isCardinalPresentable K κ).inverseImage (JointInserter.proj F G)).cardinalInd κ := by
  let _ : IsCardinalAccessibleCategory (∀ _ : ι, L) κ := isCardinalAccessibleCategory_pi hι
  let _ : HasColimitsOfShape lam.ord.ToType (∀ _ : ι, L) :=
    ⟨fun _ ↦ Pi.hasColimitOfHasColimitCompEval⟩
  let _ := Functor.isCardinalAccessible_pi' F κ
  let _ := Functor.isCardinalAccessible_pi' G κ
  let _ := Functor.preservesCardinalPresentable_pi' F κ hι
  let _ := Functor.preservesColimitsOfShape_pi' F lam.ord.ToType
  let _ := Functor.preservesColimitsOfShape_pi' G lam.ord.ToType
  apply le_antisymm _ le_top
  intro E _
  have hlam : HasCardinalLT lam.ord.ToType κ := by
    rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_toType, Cardinal.card_ord]
    exact hlamκ
  let _ : Nonempty lam.ord.ToType := Cardinal.nonempty_ord_toType
    (ne_of_gt (Cardinal.aleph0_pos.trans_le hlam₀))
  let _ : OrderBot lam.ord.ToType := WellFoundedLT.toOrderBot _
  let _ : NoMaxOrder lam.ord.ToType := Cardinal.noMaxOrder hlam₀
  let _ : IsCardinalFiltered (CostructuredArrow
      ((isCardinalPresentable K κ).inverseImage (JointInserter.proj F G)).ι E) κ :=
    Inserter.Accessible.isCardinalFiltered_costructuredArrow κ lam.ord.ToType hlam E
  obtain ⟨hc⟩ := Inserter.Accessible.isDenseAt_presentableUnderlying
    κ lam hlam₀ hlamκ E
  exact ObjectProperty.cardinalInd.of_essentiallySmall_index
    ⟨_, _, hc⟩ (fun j ↦ j.left.property)

/-- Under the `(κ, lam)` hypotheses, a joint inserter of fewer than `κ` pairs is
`κ`-accessible when every source functor preserves `κ`-presentable objects. -/
theorem isCardinalAccessibleCategory_jointInserter (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (hι : HasCardinalLT ι κ)
    [IsCardinalAccessibleCategory K κ] [IsCardinalAccessibleCategory L κ]
    [∀ i, (F i).IsCardinalAccessible κ] [∀ i, (G i).IsCardinalAccessible κ]
    [∀ i, (F i).PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [HasColimitsOfShape lam.ord.ToType L]
    [∀ i, PreservesColimitsOfShape lam.ord.ToType (F i)]
    [∀ i, PreservesColimitsOfShape lam.ord.ToType (G i)] :
    IsCardinalAccessibleCategory (jointInserter F G) κ := by
  let _ : IsCardinalAccessibleCategory (∀ _ : ι, L) κ := isCardinalAccessibleCategory_pi hι
  let _ : HasColimitsOfShape lam.ord.ToType (∀ _ : ι, L) :=
    ⟨fun _ ↦ Pi.hasColimitOfHasColimitCompEval⟩
  let _ := Functor.isCardinalAccessible_pi' F κ
  let _ := Functor.isCardinalAccessible_pi' G κ
  let _ := Functor.preservesCardinalPresentable_pi' F κ hι
  let _ := Functor.preservesColimitsOfShape_pi' F lam.ord.ToType
  let _ := Functor.preservesColimitsOfShape_pi' G lam.ord.ToType
  let P := (isCardinalPresentable K κ).inverseImage (JointInserter.proj F G)
  let Q := P.cardinalInd κ
  have hP : P ≤ isCardinalPresentable (jointInserter F G) κ := presentableUnderlying_le κ hι
  have hQ : Q = ⊤ := (top_eq_cardinalInd κ lam hlam₀ hlamκ hι).symm
  let _ : LocallySmall.{w} (jointInserter F G) :=
    locallySmall_of_faithful (JointInserter.proj F G)
  let _ : ObjectProperty.EssentiallySmall.{w} P := inferInstance
  let _ : (⊤ : ObjectProperty (jointInserter F G)).IsClosedUnderCardinalFilteredColimits κ :=
    ⟨fun J _ _ ↦ inferInstance⟩
  let _ : Q.ι.IsCardinalAccessible κ := by rw [hQ]; infer_instance
  let _ : ObjectProperty.EssentiallySmall.{w} (P.inverseImage Q.ι) :=
    .of_le (Q := (ObjectProperty.ιOfLE (P.le_cardinalInd κ)).essImage)
      fun X hX ↦ ⟨⟨X.obj, hX⟩, ⟨Iso.refl _⟩⟩
  have hg : (P.inverseImage Q.ι).IsCardinalFilteredGenerator κ :=
    ObjectProperty.isCardinalFilteredGenerator_inverseImage_ι hP
      (P.le_cardinalInd κ) le_rfl
  have hg' : HasCardinalFilteredGenerator Q.FullSubcategory κ := hg.hasCardinalFilteredGenerator
  have hc : HasCardinalFilteredColimits Q.FullSubcategory κ := by rw [hQ]; infer_instance
  let _ := hg'
  let _ := hc
  have h : IsCardinalAccessibleCategory Q.FullSubcategory κ := {}
  rw [hQ] at h
  let _ := h
  exact (ObjectProperty.topEquivalence (jointInserter F G)).isCardinalAccessibleCategory κ

/-- Presentability in a joint inserter is equivalent to presentability of its underlying
object. -/
theorem isCardinalPresentable_jointInserter_iff (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (hι : HasCardinalLT ι κ)
    [IsCardinalAccessibleCategory K κ] [IsCardinalAccessibleCategory L κ]
    [∀ i, (F i).IsCardinalAccessible κ] [∀ i, (G i).IsCardinalAccessible κ]
    [∀ i, (F i).PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [HasColimitsOfShape lam.ord.ToType L]
    [∀ i, PreservesColimitsOfShape lam.ord.ToType (F i)]
    [∀ i, PreservesColimitsOfShape lam.ord.ToType (G i)] (X : jointInserter F G) :
    IsCardinalPresentable X κ ↔ IsCardinalPresentable X.obj κ := by
  let _ : IsCardinalAccessibleCategory (∀ _ : ι, L) κ := isCardinalAccessibleCategory_pi hι
  let _ : HasColimitsOfShape lam.ord.ToType (∀ _ : ι, L) :=
    ⟨fun _ ↦ Pi.hasColimitOfHasColimitCompEval⟩
  let _ := Functor.isCardinalAccessible_pi' F κ
  let _ := Functor.isCardinalAccessible_pi' G κ
  let _ := Functor.preservesCardinalPresentable_pi' F κ hι
  let _ := Functor.preservesColimitsOfShape_pi' F lam.ord.ToType
  let _ := Functor.preservesColimitsOfShape_pi' G lam.ord.ToType
  let P := (isCardinalPresentable K κ).inverseImage (JointInserter.proj F G)
  have hP : P ≤ isCardinalPresentable (jointInserter F G) κ := presentableUnderlying_le κ hι
  let _ : IsCardinalAccessibleCategory (jointInserter F G) κ :=
    isCardinalAccessibleCategory_jointInserter κ lam hlam₀ hlamκ hι
  let _ : (P.cardinalInd κ).IsClosedUnderCardinalFilteredColimits κ :=
    ObjectProperty.isClosedUnderCardinalFilteredColimits_cardinalInd hP
  constructor
  · intro hX
    have hmem : P.cardinalInd κ X := by
      rw [← top_eq_cardinalInd κ lam hlam₀ hlamκ hι]
      trivial
    let Y : (P.cardinalInd κ).FullSubcategory := ⟨X, hmem⟩
    have hY : IsCardinalPresentable Y κ :=
      (P.cardinalInd κ).fullyFaithfulι.isCardinalPresentable_of_obj hX
    obtain ⟨Z, hZ, ⟨r⟩⟩ :=
      (ObjectProperty.isCardinalPresentable_cardinalInd_iff_retractClosure hP Y).mp hY
    change IsCardinalPresentable Z.obj κ at hZ
    let _ : IsCardinalPresentable ((JointInserter.proj F G).obj Z) κ := hZ
    exact (r.map (JointInserter.proj F G)).isCardinalPresentable κ
  · intro hX
    exact hP X hX

/-- The joint-inserter projection preserves `κ`-filtered colimits. -/
instance proj_isCardinalAccessible (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory K κ] [∀ i, (F i).IsCardinalAccessible κ] :
    (JointInserter.proj F G).IsCardinalAccessible κ := by
  let _ := Functor.isCardinalAccessible_pi' F κ
  infer_instance

/-- The joint-inserter projection preserves colimits of `lam`-chains. -/
instance proj_preservesColimitsOfShape_ord (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType K]
    [∀ i, PreservesColimitsOfShape lam.ord.ToType (F i)] :
    PreservesColimitsOfShape lam.ord.ToType (JointInserter.proj F G) := by
  let _ := Functor.preservesColimitsOfShape_pi' F lam.ord.ToType
  infer_instance

/-- The joint-inserter projection is conservative. -/
theorem proj_conservative : (JointInserter.proj F G).ReflectsIsomorphisms := by
  infer_instance

/-- The joint-inserter projection preserves `κ`-presentable objects. -/
theorem proj_preservesCardinalPresentable (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (hι : HasCardinalLT ι κ)
    [IsCardinalAccessibleCategory K κ] [IsCardinalAccessibleCategory L κ]
    [∀ i, (F i).IsCardinalAccessible κ] [∀ i, (G i).IsCardinalAccessible κ]
    [∀ i, (F i).PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [HasColimitsOfShape lam.ord.ToType L]
    [∀ i, PreservesColimitsOfShape lam.ord.ToType (F i)]
    [∀ i, PreservesColimitsOfShape lam.ord.ToType (G i)] :
    (JointInserter.proj F G).PreservesCardinalPresentable κ where
  le_inverseImage_isCardinalPresentable X hX :=
    (isCardinalPresentable_jointInserter_iff κ lam hlam₀ hlamκ hι X).mp hX

/-- The joint-inserter projection reflects `κ`-presentable objects. -/
theorem isCardinalPresentable_of_proj (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (hι : HasCardinalLT ι κ)
    [IsCardinalAccessibleCategory K κ] [IsCardinalAccessibleCategory L κ]
    [∀ i, (F i).IsCardinalAccessible κ] [∀ i, (G i).IsCardinalAccessible κ]
    [∀ i, (F i).PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [HasColimitsOfShape lam.ord.ToType L]
    [∀ i, PreservesColimitsOfShape lam.ord.ToType (F i)]
    [∀ i, PreservesColimitsOfShape lam.ord.ToType (G i)] (X : jointInserter F G)
    [IsCardinalPresentable ((JointInserter.proj F G).obj X) κ] :
    IsCardinalPresentable X κ :=
  (isCardinalPresentable_jointInserter_iff κ lam hlam₀ hlamκ hι X).mpr (by
    simpa only [JointInserter.proj_obj] using
      (inferInstance : IsCardinalPresentable ((JointInserter.proj F G).obj X) κ))

end JointInserterAccessible

end CategoryTheory
