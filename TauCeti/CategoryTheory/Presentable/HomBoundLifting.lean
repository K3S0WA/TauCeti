/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Presentable.HomBound
public import TauCeti.CategoryTheory.MorphismProperty.FilteredLifting

/-!
# The non-strict hom bound in the right-lifting presentation

At `(2 ^ lam)⁺`, the non-strict estimate at `lam` is strictly below the final
regular cardinal. This lets the existing lifting-square count run without any general
hom-estimate hypothesis. The input stages are `lam`-presentable, which is stronger than
the presentability at `(2 ^ lam)⁺` used in their output.
-/

public section

open CategoryTheory Limits Cardinal

universe w u

namespace CategoryTheory.MorphismProperty

/-- The non-strict estimate at `lam` gives a strict bound at the larger exponential
cardinal used by the right-lifting assembly. -/
lemma hasCardinalLT_hom_succ_two_pow_of_homBoundCardinal_lt
    {C : Type u} [Category.{w} C] [IsLocallyPresentable.{w} C]
    {mu lam : Cardinal.{w}} [Fact lam.IsRegular]
    (A B : C) [IsCardinalPresentable A lam] [IsCardinalPresentable B lam]
    (hκlam : homBoundCardinal C < lam) (hmu : 1 ≤ mu) :
    HasCardinalLT (A ⟶ B) ((Order.succ ((2 : Cardinal.{w}) ^ lam)) ^ mu) := by
  let _ : Fact (homBoundCardinal C).IsRegular := fact_homBoundCardinal C
  rw [hasCardinalLT_iff_cardinal_mk_lt]
  calc
    Cardinal.mk (A ⟶ B) ≤ lam ^ lam := (homBoundCardinal_spec C).2 lam lam hκlam hκlam A B
    _ = (2 : Cardinal.{w}) ^ lam := Cardinal.power_self_eq (Fact.out : lam.IsRegular).aleph0_le
    _ < Order.succ ((2 : Cardinal.{w}) ^ lam) := Order.lt_succ _
    _ ≤ (Order.succ ((2 : Cardinal.{w}) ^ lam)) ^ mu := Cardinal.self_le_power _ hmu

variable {C : Type u} [Category.{w} C] [IsLocallyPresentable.{w} C]
variable {I : MorphismProperty C} {J : Type w} [PartialOrder J]
variable {X : Arrow C} (p : ColimitPresentation J X)

/-- The right-lifting filtered presentation from the non-strict hom bound. No hom
estimate is assumed: `homBoundCardinal_spec` supplies it. The input stages are
`lam`-presentable; the output stages need only be presentable at `(2 ^ lam)⁺`. -/
lemma exists_rlp_closedPresentation_succ_two_pow_of_hom_bound
    {mu lam : Cardinal.{w}} [Fact lam.IsRegular]
    [Fact (Order.succ ((2 : Cardinal.{w}) ^ lam)).IsRegular]
    [IsCardinalFiltered J (Order.succ ((2 : Cardinal.{w}) ^ lam))]
    [∀ i : I.toSet, IsCardinalPresentable i.val.left lam]
    [∀ i : I.toSet, IsCardinalPresentable i.val.right lam]
    [∀ j, IsCardinalPresentable (p.diag.obj j) lam]
    (hκlam : homBoundCardinal C < lam) (hmu : 1 ≤ mu) (hmulam : mu ≤ lam)
    (hlam : Cardinal.aleph0 ≤ lam) (hf : I.rlp X.hom)
    (hI : I.HasCardinalLT (Order.succ ((2 : Cardinal.{w}) ^ lam))) :
    ∃ (J' : Type w) (_ : SmallCategory J')
      (_ : IsCardinalFiltered J' (Order.succ ((2 : Cardinal.{w}) ^ lam)))
      (q : ColimitPresentation J' X), ∀ j, I.rlp (q.diag.obj j).hom ∧
        IsCardinalPresentable (q.diag.obj j) (Order.succ ((2 : Cardinal.{w}) ^ lam)) := by
  let _ : Fact (homBoundCardinal C).IsRegular := fact_homBoundCardinal C
  let _ : IsCardinalLocallyPresentable C (homBoundCardinal C) := (homBoundCardinal_spec C).1
  let _ : IsCardinalLocallyPresentable C lam := IsCardinalLocallyPresentable.of_le C hκlam.le
  let _ (j : J) : IsCardinalPresentable (p.diag.obj j)
      (Order.succ ((2 : Cardinal.{w}) ^ lam)) := isCardinalPresentable_of_le _
    ((Cardinal.cantor lam).le.trans (Order.le_succ _))
  exact exists_rlp_closedPresentation_succ_two_pow p hmulam hlam hf hI
    (fun i j ↦ ⟨hasCardinalLT_hom_succ_two_pow_of_homBoundCardinal_lt _ _ hκlam hmu,
      hasCardinalLT_hom_succ_two_pow_of_homBoundCardinal_lt _ _ hκlam hmu⟩)

end CategoryTheory.MorphismProperty
