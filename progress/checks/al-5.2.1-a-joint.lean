/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Presentable.EquifierAccessible
public import TauCeti.CategoryTheory.Presentable.Pi

/-!
# Accessibility of joint equifiers

For a regular `κ` and an arbitrary infinite `lam < κ`, the joint equifier of fewer than `κ` pairs
of natural transformations between `κ`-accessible functors is `κ`-accessible when every source
functor preserves `κ`-presentable objects. Its `κ`-presentable objects are detected in the ambient
category, and its inclusion preserves `κ`-filtered colimits and colimits of `lam`-chains.

The families of functors and natural transformations are packed with `Functor.pi'` and
`NatTrans.pi'`. The joint equifier is then the ordinary equifier of the packed transformations,
to which the results of `EquifierAccessible` apply. Product accessibility and presentability come
from `Pi`; no target functor is assumed to preserve presentable objects.

## Main results

* `CategoryTheory.JointEquifierAccessible.jointEquifier_eq_equifier_pi'`: the packed
  identification.
* `CategoryTheory.JointEquifierAccessible.hasColimitsOfShape_jointEquifier` and
  `CategoryTheory.JointEquifierAccessible.jointEquifier_ι_preservesColimitsOfShape`: existence
  and inclusion preservation for every suitable colimit shape.
* `CategoryTheory.JointEquifierAccessible.isCardinalAccessibleCategory_jointEquifier`:
  accessibility.
* `CategoryTheory.JointEquifierAccessible.isCardinalPresentable_jointEquifier_iff`:
  presentability in the joint equifier is equivalent to presentability in the ambient category.
* `CategoryTheory.JointEquifierAccessible.jointEquifier_ι_isCardinalAccessible` and
  `CategoryTheory.JointEquifierAccessible.jointEquifier_ι_preservesColimitsOfShape_ord`:
  preservation by the inclusion.

## References

* L. Positselski, *Notes on limits of accessible categories*, Remark 3.3, pp. 8--9.
-/

public section

namespace CategoryTheory.JointEquifierAccessible

open CategoryTheory Limits

universe w t

variable {K L : Type*} [Category* K] [Category* L]
variable {ι : Type t} {F G : ι → K ⥤ L}

/-- A joint equifier is the ordinary equifier of the natural transformations obtained by packing
its two families into the product of their target categories. -/
lemma jointEquifier_eq_equifier_pi' (φ ψ : ∀ i, F i ⟶ G i) :
    jointEquifier φ ψ = equifier
      (NatTrans.pi' (F := Functor.pi' F) (G := Functor.pi' G) (fun i => φ i))
      (NatTrans.pi' (F := Functor.pi' F) (G := Functor.pi' G) (fun i => ψ i)) := by
  apply le_antisymm
  · intro X hX
    exact mem_equifier _ _ (funext (app_eq_of_mem_jointEquifier hX))
  · intro X hX
    exact mem_jointEquifier _ _ (fun i => congrFun (eq_of_mem_equifier hX) i)

/-- A joint equifier has every colimit shape preserved by all its source functors. -/
instance hasColimitsOfShape_jointEquifier (J : Type*) [Category* J] [HasColimitsOfShape J K]
    (φ ψ : ∀ i, F i ⟶ G i) [∀ i, PreservesColimitsOfShape J (F i)] :
    HasColimitsOfShape J (jointEquifier φ ψ).FullSubcategory := by
  let _ := Functor.preservesColimitsOfShape_pi' F J
  rw [jointEquifier_eq_equifier_pi']
  infer_instance

/-- The inclusion of a joint equifier preserves every colimit shape preserved by its sources. -/
instance jointEquifier_ι_preservesColimitsOfShape (J : Type*) [Category* J]
    [HasColimitsOfShape J K] (φ ψ : ∀ i, F i ⟶ G i)
    [∀ i, PreservesColimitsOfShape J (F i)] :
    PreservesColimitsOfShape J (jointEquifier φ ψ).ι := by
  let _ := Functor.preservesColimitsOfShape_pi' F J
  rw [jointEquifier_eq_equifier_pi']
  infer_instance

/-- Under the `(κ, lam)` hypotheses, a joint equifier of fewer than `κ` pairs is `κ`-accessible
if every source functor preserves `κ`-presentable objects. -/
theorem isCardinalAccessibleCategory_jointEquifier (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (hι : HasCardinalLT ι κ)
    (φ ψ : ∀ i, F i ⟶ G i)
    [IsCardinalAccessibleCategory K κ] [IsCardinalAccessibleCategory L κ]
    [∀ i, (F i).IsCardinalAccessible κ] [∀ i, (G i).IsCardinalAccessible κ]
    [∀ i, (F i).PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [HasColimitsOfShape lam.ord.ToType L]
    [∀ i, PreservesColimitsOfShape lam.ord.ToType (F i)]
    [∀ i, PreservesColimitsOfShape lam.ord.ToType (G i)] :
    IsCardinalAccessibleCategory (jointEquifier φ ψ).FullSubcategory κ := by
  let _ : IsCardinalAccessibleCategory (∀ _ : ι, L) κ := isCardinalAccessibleCategory_pi hι
  let _ : HasColimitsOfShape lam.ord.ToType (∀ _ : ι, L) :=
    ⟨fun _ => Pi.hasColimitOfHasColimitCompEval⟩
  let _ := Functor.isCardinalAccessible_pi' F κ
  let _ := Functor.isCardinalAccessible_pi' G κ
  let _ := Functor.preservesCardinalPresentable_pi' F κ hι
  let _ := Functor.preservesColimitsOfShape_pi' F lam.ord.ToType
  let _ := Functor.preservesColimitsOfShape_pi' G lam.ord.ToType
  rw [jointEquifier_eq_equifier_pi']
  exact EquifierAccessible.isCardinalAccessibleCategory_equifier κ lam hlam₀ hlamκ _ _

/-- Presentability in a joint equifier of fewer than `κ` pairs is equivalent to presentability of
the underlying object in the ambient category. -/
theorem isCardinalPresentable_jointEquifier_iff (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (hι : HasCardinalLT ι κ)
    (φ ψ : ∀ i, F i ⟶ G i)
    [IsCardinalAccessibleCategory K κ] [IsCardinalAccessibleCategory L κ]
    [∀ i, (F i).IsCardinalAccessible κ] [∀ i, (G i).IsCardinalAccessible κ]
    [∀ i, (F i).PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [HasColimitsOfShape lam.ord.ToType L]
    [∀ i, PreservesColimitsOfShape lam.ord.ToType (F i)]
    [∀ i, PreservesColimitsOfShape lam.ord.ToType (G i)]
    (X : (jointEquifier φ ψ).FullSubcategory) :
    IsCardinalPresentable X κ ↔ IsCardinalPresentable X.obj κ := by
  let _ : IsCardinalAccessibleCategory (∀ _ : ι, L) κ := isCardinalAccessibleCategory_pi hι
  let _ : HasColimitsOfShape lam.ord.ToType (∀ _ : ι, L) :=
    ⟨fun _ => Pi.hasColimitOfHasColimitCompEval⟩
  let _ := Functor.isCardinalAccessible_pi' F κ
  let _ := Functor.isCardinalAccessible_pi' G κ
  let _ := Functor.preservesCardinalPresentable_pi' F κ hι
  let _ := Functor.preservesColimitsOfShape_pi' F lam.ord.ToType
  let _ := Functor.preservesColimitsOfShape_pi' G lam.ord.ToType
  -- Revert `X` so its full-subcategory type and underlying object are rewritten together.
  revert X
  rw [jointEquifier_eq_equifier_pi']
  intro X
  exact EquifierAccessible.isCardinalPresentable_equifier_iff κ lam hlam₀ hlamκ _ _ X

/-- The inclusion of a joint equifier preserves `κ`-filtered colimits when every source functor
is `κ`-accessible. -/
instance jointEquifier_ι_isCardinalAccessible (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory K κ] (φ ψ : ∀ i, F i ⟶ G i)
    [∀ i, (F i).IsCardinalAccessible κ] :
    (jointEquifier φ ψ).ι.IsCardinalAccessible κ := by
  let _ := Functor.isCardinalAccessible_pi' F κ
  rw [jointEquifier_eq_equifier_pi']
  infer_instance

/-- The inclusion of a joint equifier preserves colimits of `lam`-chains when every source
functor preserves them. -/
instance jointEquifier_ι_preservesColimitsOfShape_ord (lam : Cardinal.{w})
    (φ ψ : ∀ i, F i ⟶ G i) [HasColimitsOfShape lam.ord.ToType K]
    [∀ i, PreservesColimitsOfShape lam.ord.ToType (F i)] :
    PreservesColimitsOfShape lam.ord.ToType (jointEquifier φ ψ).ι := by
  let _ := Functor.preservesColimitsOfShape_pi' F lam.ord.ToType
  rw [jointEquifier_eq_equifier_pi']
  infer_instance

end CategoryTheory.JointEquifierAccessible
