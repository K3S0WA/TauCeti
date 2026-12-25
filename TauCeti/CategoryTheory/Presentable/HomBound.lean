/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.StrongGenerator
public import Mathlib.CategoryTheory.Presentable.Type
public import Mathlib.CategoryTheory.Presentable.Uniformization
public import Mathlib.CategoryTheory.HomCongr

/-!
# Non-strict bounds on hom cardinals

Accessible set-valued functors have explicit non-strict growth bounds on presentable objects.
Applied to a uniformized small strong generator and induction on bounded colimit presentations,
this gives a numerical bound on hom cardinals in locally presentable categories.
-/

public section

open CategoryTheory Limits

universe w u

namespace CategoryTheory

/-- The successor of `μ ^ κ` is sharply greater than `κ` when `κ < μ` are regular. -/
lemma isRegular_succ_power {κ μ : Cardinal.{w}} [Fact κ.IsRegular] [Fact μ.IsRegular] :
    (Order.succ (μ ^ κ)).IsRegular := by
  have hκ₁ : (1 : Cardinal.{w}) ≤ κ :=
    Cardinal.one_le_aleph0.trans (Fact.out : κ.IsRegular).aleph0_le
  exact Cardinal.isRegular_succ
    ((Fact.out : μ.IsRegular).aleph0_le.trans (Cardinal.self_le_power μ hκ₁))

lemma sharplyLT_succ_power {κ μ : Cardinal.{w}} [Fact κ.IsRegular] [Fact μ.IsRegular]
    (hκμ : κ < μ) :
    let _ : Fact (Order.succ (μ ^ κ)).IsRegular := ⟨isRegular_succ_power⟩
    Cardinal.SharplyLT κ (Order.succ (μ ^ κ)) := by
  have hκ₀ := (Fact.out : κ.IsRegular).aleph0_le
  have hκ₁ : (1 : Cardinal.{w}) ≤ κ := Cardinal.one_le_aleph0.trans hκ₀
  have hμκ : μ ≤ μ ^ κ := Cardinal.self_le_power μ hκ₁
  let _ : Fact (Order.succ (μ ^ κ)).IsRegular := ⟨isRegular_succ_power⟩
  apply Cardinal.SharplyLT.of_pow_lt (hκμ.trans_le hμκ |>.trans (Order.lt_succ _))
  intro α β hα hβ
  rw [Order.lt_succ_iff] at hβ ⊢
  calc
    β ^ α ≤ (μ ^ κ) ^ α := Cardinal.power_le_power_right hβ
    _ = μ ^ (κ * α) := by rw [Cardinal.power_mul]
    _ ≤ μ ^ κ := Cardinal.power_le_power_left (Fact.out : μ.IsRegular).ne_zero
      (Cardinal.mul_le_of_le hκ₀ le_rfl hα.le)

/-- An accessible set-valued functor grows at most from `μ` to `μ ^ κ` on
`μ`-presentable objects, once it preserves `κ`-presentable objects. -/
lemma mk_obj_le_power_of_isCardinalPresentable
    {C : Type u} [Category.{w} C] (F : C ⥤ Type w)
    {κ μ : Cardinal.{w}} [Fact κ.IsRegular] [Fact μ.IsRegular]
    [IsCardinalAccessibleCategory C κ] [IsCardinalAccessibleCategory (Type w) κ]
    [F.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ]
    (Y : C) [IsCardinalPresentable Y μ] (hκμ : κ < μ) :
    Cardinal.mk (F.obj Y) ≤ μ ^ κ := by
  let θ := Order.succ (μ ^ κ)
  let _ : Fact θ.IsRegular := ⟨by
    dsimp [θ]
    exact isRegular_succ_power⟩
  have hκθ : Cardinal.SharplyLT κ θ := sharplyLT_succ_power hκμ
  let _ : IsCardinalAccessibleCategory C θ := hκθ.isCardinalAccessibleCategory C
  let _ : IsCardinalAccessibleCategory (Type w) θ := hκθ.isCardinalAccessibleCategory _
  let _ : F.IsCardinalAccessible θ := Functor.isCardinalAccessible_of_le F hκθ.le
  have hF : F.PreservesCardinalPresentable θ :=
    IsCardinalAccessibleCategory.uniformization_aux F hκθ (fun X hX ↦
      isCardinalPresentable_monotone _ hκθ.le _
        (Functor.le_inverseImage_isCardinalPresentable F κ X hX))
  let _ := hF
  have hκ₁ : (1 : Cardinal.{w}) ≤ κ :=
    Cardinal.one_le_aleph0.trans (Fact.out : κ.IsRegular).aleph0_le
  let _ : IsCardinalPresentable Y θ := isCardinalPresentable_of_le Y
    ((Cardinal.self_le_power μ hκ₁).trans (Order.le_succ _))
  have hY : HasCardinalLT (F.obj Y) θ :=
    (Types.isCardinalPresentable_iff θ).1 (inferInstance : IsCardinalPresentable (F.obj Y) θ)
  exact Order.lt_succ_iff.1 ((hasCardinalLT_iff_cardinal_mk_lt _ _).1 hY)

end CategoryTheory
