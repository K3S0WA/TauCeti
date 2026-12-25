/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Presentable.HomBoundLifting

/-!
# Ordinary-import consumers of the non-strict hom bound

The first consumer specializes the exact non-strict estimate to types. The second applies
the right-lifting presentation in types without supplying a hom estimate.
-/

public section

open scoped Cardinal
open CategoryTheory Limits

universe u

namespace HomBoundConsumer

/-- The exact non-strict hom-cardinality estimate for the category of types. -/
theorem exists_type_hom_cardinal_le :
    ∃ (κ : Cardinal.{u}) (_ : Fact κ.IsRegular),
      IsCardinalLocallyPresentable (Type u) κ ∧
      ∀ (lam mu : Cardinal.{u}) [Fact lam.IsRegular] [Fact mu.IsRegular],
        κ < lam → κ < mu → ∀ (X Y : Type u)
          [IsCardinalPresentable X lam] [IsCardinalPresentable Y mu],
          Cardinal.mk (X ⟶ Y) ≤ mu ^ lam :=
  exists_regular_hom_cardinal_le

/-- The right-lifting presentation in types, with no hom-estimate hypothesis. -/
theorem type_rlp_presentation
    {I : MorphismProperty (Type u)} {J : Type u} [PartialOrder J]
    {X : Arrow (Type u)} (p : ColimitPresentation J X)
    {mu lam : Cardinal.{u}} [Fact lam.IsRegular]
    [Fact (Order.succ ((2 : Cardinal.{u}) ^ lam)).IsRegular]
    [IsCardinalFiltered J (Order.succ ((2 : Cardinal.{u}) ^ lam))]
    [∀ i : I.toSet, IsCardinalPresentable i.val.left lam]
    [∀ i : I.toSet, IsCardinalPresentable i.val.right lam]
    [∀ j, IsCardinalPresentable (p.diag.obj j) lam]
    (hκlam : homBoundCardinal (Type u) < lam) (hmu : 1 ≤ mu) (hmulam : mu ≤ lam)
    (hlam : Cardinal.aleph0 ≤ lam) (hf : I.rlp X.hom)
    (hI : I.HasCardinalLT (Order.succ ((2 : Cardinal.{u}) ^ lam))) :
    ∃ (J' : Type u) (_ : SmallCategory J')
      (_ : IsCardinalFiltered J' (Order.succ ((2 : Cardinal.{u}) ^ lam)))
      (q : ColimitPresentation J' X), ∀ j, I.rlp (q.diag.obj j).hom ∧
        IsCardinalPresentable (q.diag.obj j) (Order.succ ((2 : Cardinal.{u}) ^ lam)) :=
  MorphismProperty.exists_rlp_closedPresentation_succ_two_pow_of_hom_bound
    p hκlam hmu hmulam hlam hf hI

end HomBoundConsumer
