/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.Type
public import Mathlib.SetTheory.Cardinal.Aleph

/-!
# A counterexample to the strict form of Simpson's hom bound

For each regular cardinal `κ`, the singular cardinal `ℵ_ (κ.ord + κ.ord)` has cofinality `κ`.
Under GCH at that cardinal, the types of cardinality `κ` and
`ℵ_ (κ.ord + κ.ord)` satisfy the
presentability hypotheses of Simpson Corollary 8.1.7 at the successor cardinals, but their
hom cardinal equals the proposed bound.
Consequently, the strict existential statement fails in `Type` under GCH for every candidate `κ`.

This module deliberately does not assert a corrected form of Corollary 8.1.7.
-/

public section

open scoped Cardinal
open CategoryTheory Limits
open Ordinal

universe u

namespace CategoryTheory

/-- The singular cardinal used to test strict exponential hom bounds. -/
noncomputable def simpsonCounterexampleCardinal (κ : Cardinal.{u}) : Cardinal.{u} :=
  ℵ_ (κ.ord + κ.ord)

lemma aleph0_le_simpsonCounterexampleCardinal (κ : Cardinal.{u}) :
    Cardinal.aleph0 ≤ simpsonCounterexampleCardinal κ :=
  Cardinal.aleph0_le_aleph _

lemma lt_simpsonCounterexampleCardinal {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    κ < simpsonCounterexampleCardinal κ := by
  apply (Cardinal.le_aleph_ord κ).trans_lt
  rw [simpsonCounterexampleCardinal, Cardinal.aleph_lt_aleph]
  simpa only [add_zero] using (add_lt_add_iff_left κ.ord).2 hκ.ord_pos

lemma cof_simpsonCounterexampleCardinal {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    (simpsonCounterexampleCardinal κ).ord.cof = κ := by
  have hlim : Order.IsSuccLimit (κ.ord + κ.ord) :=
    Ordinal.isSuccLimit_add _ (Cardinal.isSuccLimit_ord hκ.aleph0_le)
  rw [simpsonCounterexampleCardinal, Cardinal.ord_aleph, Ordinal.cof_omega hlim,
    Ordinal.cof_add _ hκ.ord_pos.ne', hκ.cof_ord]

lemma power_simpsonCounterexampleCardinal {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hGCH : (2 : Cardinal.{u}) ^ simpsonCounterexampleCardinal κ =
      Order.succ (simpsonCounterexampleCardinal κ)) :
    simpsonCounterexampleCardinal κ ^ κ = Order.succ (simpsonCounterexampleCardinal κ) := by
  let δ := simpsonCounterexampleCardinal κ
  have hδ : Cardinal.aleph0 ≤ δ := aleph0_le_simpsonCounterexampleCardinal κ
  have hκδ : κ < δ := lt_simpsonCounterexampleCardinal hκ
  have hlow : Order.succ δ ≤ δ ^ κ := by
    apply Order.succ_le_of_lt
    rw [← cof_simpsonCounterexampleCardinal hκ]
    exact Cardinal.lt_power_cof_ord hδ
  apply le_antisymm _ hlow
  calc
    δ ^ κ ≤ ((2 : Cardinal.{u}) ^ δ) ^ κ :=
      Cardinal.power_le_power_right (Cardinal.cantor δ).le
    _ = (2 : Cardinal.{u}) ^ (δ * κ) := by rw [← Cardinal.power_mul]
    _ = (2 : Cardinal.{u}) ^ δ := by
      rw [Cardinal.mul_eq_left hδ hκδ.le hκ.pos.ne']
    _ = Order.succ δ := hGCH

lemma succ_power_succ_simpsonCounterexampleCardinal {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hGCH : (2 : Cardinal.{u}) ^ simpsonCounterexampleCardinal κ =
      Order.succ (simpsonCounterexampleCardinal κ)) :
    Order.succ (simpsonCounterexampleCardinal κ) ^ Order.succ κ =
      Order.succ (simpsonCounterexampleCardinal κ) := by
  let δ := simpsonCounterexampleCardinal κ
  have hδ : Cardinal.aleph0 ≤ δ := aleph0_le_simpsonCounterexampleCardinal κ
  have hκδ : κ < δ := lt_simpsonCounterexampleCardinal hκ
  calc
    Order.succ δ ^ Order.succ κ = ((2 : Cardinal.{u}) ^ δ) ^ Order.succ κ := by rw [hGCH]
    _ = (2 : Cardinal.{u}) ^ (δ * Order.succ κ) := by rw [← Cardinal.power_mul]
    _ = (2 : Cardinal.{u}) ^ δ := by
      rw [Cardinal.mul_eq_left hδ (Order.succ_le_of_lt hκδ)
        (Cardinal.isRegular_succ hκ.aleph0_le).pos.ne']
    _ = Order.succ δ := hGCH

/-- GCH contradicts the strict Simpson hom bound for every regular threshold in `Type`. -/
theorem simpson_strict_hom_bound_counterexample (κ : Cardinal.{u}) (hκ : κ.IsRegular)
    (hGCH : (2 : Cardinal.{u}) ^ simpsonCounterexampleCardinal κ =
      Order.succ (simpsonCounterexampleCardinal κ)) :
    let δ := simpsonCounterexampleCardinal κ
    let lam := Order.succ κ
    let mu := Order.succ δ
    let _ : Fact lam.IsRegular := ⟨Cardinal.isRegular_succ hκ.aleph0_le⟩
    let _ : Fact mu.IsRegular :=
    ⟨Cardinal.isRegular_succ (aleph0_le_simpsonCounterexampleCardinal κ)⟩
    κ < lam ∧ κ < mu ∧
      IsCardinalPresentable κ.ord.ToType lam ∧ IsCardinalPresentable δ.ord.ToType mu ∧
      ¬ HasCardinalLT (κ.ord.ToType ⟶ δ.ord.ToType) (mu ^ lam) := by
  let δ := simpsonCounterexampleCardinal κ
  let lam := Order.succ κ
  let mu := Order.succ δ
  let _ : Fact lam.IsRegular := ⟨Cardinal.isRegular_succ hκ.aleph0_le⟩
  let _ : Fact mu.IsRegular :=
    ⟨Cardinal.isRegular_succ (aleph0_le_simpsonCounterexampleCardinal κ)⟩
  have hκδ : κ < δ := lt_simpsonCounterexampleCardinal hκ
  have hGCHδ : (2 : Cardinal.{u}) ^ δ = mu := hGCH
  have hpow : δ ^ κ = mu := power_simpsonCounterexampleCardinal hκ hGCHδ
  have hmulam : mu ^ lam = mu := succ_power_succ_simpsonCounterexampleCardinal hκ hGCHδ
  have hX : IsCardinalPresentable κ.ord.ToType lam := by
    rw [Types.isCardinalPresentable_iff, hasCardinalLT_iff_cardinal_mk_lt,
      Cardinal.mk_ord_toType]
    exact Order.lt_succ κ
  have hY : IsCardinalPresentable δ.ord.ToType mu := by
    rw [Types.isCardinalPresentable_iff, hasCardinalLT_iff_cardinal_mk_lt,
      Cardinal.mk_ord_toType]
    exact Order.lt_succ δ
  refine ⟨Order.lt_succ κ, hκδ.trans (Order.lt_succ δ), hX, hY, ?_⟩
  rw [hasCardinalLT_iff_cardinal_mk_lt]
  have hh : Cardinal.mk (κ.ord.ToType ⟶ δ.ord.ToType) = δ ^ κ := by
    calc
      Cardinal.mk (κ.ord.ToType ⟶ δ.ord.ToType) =
          Cardinal.mk (κ.ord.ToType → δ.ord.ToType) :=
        Cardinal.mk_congr TypeCat.homEquiv
      _ = δ ^ κ := by
        rw [← Cardinal.power_def, Cardinal.mk_ord_toType, Cardinal.mk_ord_toType]
  rw [hh, hpow, hmulam]
  exact lt_irrefl _

/-- GCH refutes the full existential form of Simpson's strict bound in `Type`. -/
theorem not_exists_simpson_strict_hom_bound_type
    (hGCH : ∀ c : Cardinal.{u}, Cardinal.aleph0 ≤ c → (2 : Cardinal.{u}) ^ c = Order.succ c) :
    ¬ ∃ (κ : Cardinal.{u}) (_ : Fact κ.IsRegular),
      IsCardinalLocallyPresentable (Type u) κ ∧
      ∀ (lam mu : Cardinal.{u}) [Fact lam.IsRegular] [Fact mu.IsRegular],
        κ < lam → κ < mu → ∀ (X Y : Type u)
          [IsCardinalPresentable X lam] [IsCardinalPresentable Y mu],
          HasCardinalLT (X ⟶ Y) (mu ^ lam) := by
  rintro ⟨κ, hκ, -, hbound⟩
  let δ := simpsonCounterexampleCardinal κ
  let _ : Fact (Order.succ κ).IsRegular :=
    ⟨Cardinal.isRegular_succ hκ.out.aleph0_le⟩
  have hδ : Cardinal.aleph0 ≤ δ := aleph0_le_simpsonCounterexampleCardinal κ
  let _ : Fact (Order.succ δ).IsRegular := ⟨Cardinal.isRegular_succ hδ⟩
  obtain ⟨hκlam, hκmu, hX, hY, hn⟩ :=
    simpson_strict_hom_bound_counterexample κ hκ.out (hGCH δ hδ)
  let _ := hX
  let _ := hY
  exact hn (hbound _ _ hκlam hκmu _ _)

end CategoryTheory
