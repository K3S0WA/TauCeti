/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.ObjectProperty.CardinalInd
public import TauCeti.CategoryTheory.Presentable.EquifierPresentable
public import TauCeti.CategoryTheory.Presentable.Pi

/-!
# Accessibility of joint equifiers

For a regular `κ`, an arbitrary infinite `lam < κ`, and fewer than `κ` pairs of natural
transformations, the joint equifier is `κ`-accessible when every source functor preserves
`κ`-presentable objects. Its `κ`-presentable objects are detected in the ambient category, and its
inclusion preserves `κ`-filtered colimits and colimits of `lam`-chains.

The packed natural transformations are used only for the ordinary presentable-factorization
theorem. The joint equifier is then identified directly with the `κ`-filtered colimit closure of
its ambiently `κ`-presentable objects. The generic `cardinalInd` API gives accessibility and the
characterization of presentable objects. Inclusion preservation is proved directly from joint
closure under colimits preserved by all source functors.

## Main results

* `CategoryTheory.JointEquifierAccessible.jointEquifier_eq_equifier_pi`: the packed presentation.
* `CategoryTheory.JointEquifierAccessible.jointEquifier_eq_cardinalInd`: the generating-property
  identification.
* `CategoryTheory.JointEquifierAccessible.isCardinalAccessibleCategory_jointEquifier`:
  accessibility.
* `CategoryTheory.JointEquifierAccessible.isCardinalPresentable_jointEquifier_iff`:
  presentability in the joint equifier is equivalent to ambient presentability.
* `CategoryTheory.JointEquifierAccessible.jointEquifier_ι_isCardinalAccessible` and
  `CategoryTheory.JointEquifierAccessible.jointEquifier_ι_preservesColimitsOfShape_ord`:
  preservation by the inclusion.

Only the source functors are assumed to preserve `κ`-presentable objects.

## References

* L. Positselski, *Notes on limits of accessible categories*, Remark 3.3, pp. 8--9.
-/

public section

namespace CategoryTheory.JointEquifierAccessible

open CategoryTheory Limits

universe w v v' u u' t j j'

variable {K : Type u} [Category.{v} K] {L : Type u'} [Category.{v'} L]
  {ι : Type t} {F G : ι → K ⥤ L}

/-- A joint equifier is the ordinary equifier of the packed natural transformations. -/
theorem jointEquifier_eq_equifier_pi (φ ψ : ∀ i, F i ⟶ G i) :
    jointEquifier φ ψ =
      equifier
        (NatTrans.pi' (C := fun _ : ι ↦ L) (F := Functor.pi' F)
          (G := Functor.pi' G) (fun i ↦ φ i))
        (NatTrans.pi' (C := fun _ : ι ↦ L) (F := Functor.pi' F)
          (G := Functor.pi' G) (fun i ↦ ψ i)) := by
  apply le_antisymm
  · intro X hX
    apply mem_equifier
    exact funext (app_eq_of_mem_jointEquifier hX)
  · intro X hX
    apply mem_jointEquifier
    exact fun i ↦ congrFun (eq_of_mem_equifier hX) i

private lemma preservesColimitsOfShape_pi'
    {J : Type j} [Category.{j'} J] (H : ι → K ⥤ L)
    [∀ i, PreservesColimitsOfShape J (H i)] :
    PreservesColimitsOfShape J (Functor.pi' H) := by
  refine ⟨fun {D} ↦ ⟨fun {c} hc ↦ ?_⟩⟩
  exact ⟨Pi.isColimitCoconeOfComponents
    (F := D ⋙ Functor.pi' H) (c := fun i ↦ (H i).mapCocone c)
    (fun i ↦ isColimitOfPreserves (H i) hc)⟩

private lemma isCardinalAccessible_pi' (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (H : ι → K ⥤ L) [HasCardinalFilteredColimits K κ]
    [∀ i, (H i).IsCardinalAccessible κ] :
    (Functor.pi' H).IsCardinalAccessible κ := by
  refine ⟨fun J _ _ ↦ ?_⟩
  let _ : ∀ i, PreservesColimitsOfShape J (H i) := fun i ↦
    (H i).preservesColimitsOfShape_of_isCardinalAccessible κ J
  exact preservesColimitsOfShape_pi' H

private lemma preservesCardinalPresentable_pi' (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (hι : HasCardinalLT ι κ) (H : ι → K ⥤ L) [IsCardinalAccessibleCategory L κ]
    [∀ i, (H i).PreservesCardinalPresentable κ] :
    (Functor.pi' H).PreservesCardinalPresentable κ where
  le_inverseImage_isCardinalPresentable X hX := by
    apply isCardinalPresentable_pi_of_forall hι
    exact fun i ↦ Functor.le_inverseImage_isCardinalPresentable (H i) κ X hX

private lemma hasColimitsOfShape_pi {J : Type j} [Category.{j'} J]
    [HasColimitsOfShape J L] : HasColimitsOfShape J (∀ _ : ι, L) :=
  ⟨fun _ ↦ Pi.hasColimitOfHasColimitCompEval⟩

private lemma mem_jointEquifier_of_isColimit (φ ψ : ∀ i, F i ⟶ G i)
    {J : Type j} [Category.{j'} J] {D : J ⥤ K} {c : Cocone D}
    [∀ i, PreservesColimit D (F i)] (hc : IsColimit c)
    (hD : ∀ j, jointEquifier φ ψ (D.obj j)) : jointEquifier φ ψ c.pt := by
  apply mem_jointEquifier
  intro i
  exact eq_of_mem_equifier (mem_equifier_of_isColimit (φ i) (ψ i) hc
    (fun j ↦ mem_equifier _ _ (app_eq_of_mem_jointEquifier (hD j) i)))

private instance closedUnderColimitsOfShape (φ ψ : ∀ i, F i ⟶ G i)
    (J : Type j) [Category.{j'} J] [∀ i, PreservesColimitsOfShape J (F i)] :
    (jointEquifier φ ψ).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨h⟩
    exact mem_jointEquifier_of_isColimit φ ψ h.isColimit h.prop_diag_obj

private lemma closedUnderCardinalFilteredColimits (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (φ ψ : ∀ i, F i ⟶ G i) [∀ i, (F i).IsCardinalAccessible κ] :
    (jointEquifier φ ψ).IsClosedUnderCardinalFilteredColimits κ where
  isCardinalClosedUnderColimitsOfShape' J _ _ := by
    let _ : ∀ i, PreservesColimitsOfShape J (F i) := fun i ↦
      (F i).preservesColimitsOfShape_of_isCardinalAccessible κ J
    infer_instance

/-- The inclusion of a joint equifier preserves `κ`-filtered colimits when every source functor
is `κ`-accessible. -/
instance jointEquifier_ι_isCardinalAccessible (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory K κ] (φ ψ : ∀ i, F i ⟶ G i)
    [∀ i, (F i).IsCardinalAccessible κ] :
    (jointEquifier φ ψ).ι.IsCardinalAccessible κ := by
  let _ := closedUnderCardinalFilteredColimits κ φ ψ
  infer_instance

/-- The inclusion of a joint equifier preserves colimits of `lam`-chains preserved by every
source functor. -/
instance jointEquifier_ι_preservesColimitsOfShape_ord (lam : Cardinal.{w})
    (φ ψ : ∀ i, F i ⟶ G i) [HasColimitsOfShape lam.ord.ToType K]
    [∀ i, PreservesColimitsOfShape lam.ord.ToType (F i)] :
    PreservesColimitsOfShape lam.ord.ToType (jointEquifier φ ψ).ι := by
  infer_instance

/-- A joint equifier is the `κ`-filtered colimit closure of its ambiently `κ`-presentable objects.
This is the generating-property form of AccessibleLimits §1.2.5. -/
theorem jointEquifier_eq_cardinalInd (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (hι : HasCardinalLT ι κ)
    (φ ψ : ∀ i, F i ⟶ G i) [IsCardinalAccessibleCategory K κ]
    [IsCardinalAccessibleCategory L κ] [∀ i, (F i).IsCardinalAccessible κ]
    [∀ i, (G i).IsCardinalAccessible κ] [∀ i, (F i).PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [HasColimitsOfShape lam.ord.ToType L]
    [∀ i, PreservesColimitsOfShape lam.ord.ToType (F i)]
    [∀ i, PreservesColimitsOfShape lam.ord.ToType (G i)] :
    jointEquifier φ ψ =
      ((jointEquifier φ ψ) ⊓ isCardinalPresentable K κ).cardinalInd κ := by
  let _ := closedUnderCardinalFilteredColimits κ φ ψ
  let _ : IsCardinalAccessibleCategory (∀ _ : ι, L) κ := isCardinalAccessibleCategory_pi hι
  let _ : HasColimitsOfShape lam.ord.ToType (∀ _ : ι, L) := hasColimitsOfShape_pi
  let _ : (Functor.pi' F).IsCardinalAccessible κ := isCardinalAccessible_pi' κ F
  let _ : (Functor.pi' G).IsCardinalAccessible κ := isCardinalAccessible_pi' κ G
  let _ : (Functor.pi' F).PreservesCardinalPresentable κ :=
    preservesCardinalPresentable_pi' κ hι F
  let _ : PreservesColimitsOfShape lam.ord.ToType (Functor.pi' F) :=
    preservesColimitsOfShape_pi' F
  let _ : PreservesColimitsOfShape lam.ord.ToType (Functor.pi' G) :=
    preservesColimitsOfShape_pi' G
  apply le_antisymm
  · intro X hX
    apply (ObjectProperty.cardinalInd_iff_exists inf_le_right).2
    intro Z g _
    obtain ⟨Y, hY, hYe, u, v, huv⟩ :=
      EquifierPresentable.exists_presentable_factorization
        κ (NatTrans.pi' (C := fun _ : ι ↦ L) (F := Functor.pi' F)
          (G := Functor.pi' G) (fun i ↦ φ i))
        (NatTrans.pi' (C := fun _ : ι ↦ L) (F := Functor.pi' F)
          (G := Functor.pi' G) (fun i ↦ ψ i)) lam hlam₀ hlamκ Z X g (by
            rw [← jointEquifier_eq_equifier_pi φ ψ]
            exact hX)
    rw [← jointEquifier_eq_equifier_pi φ ψ] at hYe
    exact ⟨Y, u, v, huv.symm, hYe, hY⟩
  · exact ObjectProperty.cardinalInd_le_iff.2 inf_le_left

/-- Under the `(κ, lam)` hypotheses, a joint equifier of fewer than `κ` pairs is
`κ`-accessible if every source functor preserves `κ`-presentable objects. -/
theorem isCardinalAccessibleCategory_jointEquifier (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (hι : HasCardinalLT ι κ)
    (φ ψ : ∀ i, F i ⟶ G i) [IsCardinalAccessibleCategory K κ]
    [IsCardinalAccessibleCategory L κ] [∀ i, (F i).IsCardinalAccessible κ]
    [∀ i, (G i).IsCardinalAccessible κ] [∀ i, (F i).PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [HasColimitsOfShape lam.ord.ToType L]
    [∀ i, PreservesColimitsOfShape lam.ord.ToType (F i)]
    [∀ i, PreservesColimitsOfShape lam.ord.ToType (G i)] :
    IsCardinalAccessibleCategory (jointEquifier φ ψ).FullSubcategory κ := by
  rw [jointEquifier_eq_cardinalInd κ lam hlam₀ hlamκ hι φ ψ]
  exact ObjectProperty.isCardinalAccessibleCategory_cardinalInd inf_le_right

/-- Presentability in a joint equifier is equivalent to presentability of the underlying object in
the ambient category. -/
theorem isCardinalPresentable_jointEquifier_iff (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (hι : HasCardinalLT ι κ)
    (φ ψ : ∀ i, F i ⟶ G i) [IsCardinalAccessibleCategory K κ]
    [IsCardinalAccessibleCategory L κ] [∀ i, (F i).IsCardinalAccessible κ]
    [∀ i, (G i).IsCardinalAccessible κ] [∀ i, (F i).PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [HasColimitsOfShape lam.ord.ToType L]
    [∀ i, PreservesColimitsOfShape lam.ord.ToType (F i)]
    [∀ i, PreservesColimitsOfShape lam.ord.ToType (G i)]
    (X : (jointEquifier φ ψ).FullSubcategory) :
    IsCardinalPresentable X κ ↔ IsCardinalPresentable X.obj κ := by
  revert X
  rw [jointEquifier_eq_cardinalInd κ lam hlam₀ hlamκ hι φ ψ]
  intro X
  exact ObjectProperty.isCardinalPresentable_cardinalInd_iff inf_le_right X

end CategoryTheory.JointEquifierAccessible
