/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Presentable.HomBoundCounterexample

/-!
# Ordinary-import checks for the hom-bound counterexample

The consumer applies the negation of the full existential statement. No hom estimate is
assumed as a standalone hypothesis.
-/

public section

open scoped Cardinal
open CategoryTheory

universe u

namespace HomBoundCounterexampleConsumer

/-- GCH rules out the full existential form of the strict bound in `Type`. -/
theorem no_existential_bound
    (hGCH : ∀ c : Cardinal.{u}, Cardinal.aleph0 ≤ c →
      (2 : Cardinal.{u}) ^ c = Order.succ c) :
    ¬ ∃ (κ : Cardinal.{u}) (_ : Fact κ.IsRegular),
      IsCardinalLocallyPresentable (Type u) κ ∧
      ∀ (lam mu : Cardinal.{u}) [Fact lam.IsRegular] [Fact mu.IsRegular],
        κ < lam → κ < mu → ∀ (X Y : Type u)
          [IsCardinalPresentable X lam] [IsCardinalPresentable Y mu],
          HasCardinalLT (X ⟶ Y) (mu ^ lam) :=
  not_exists_simpson_strict_hom_bound_type hGCH

end HomBoundCounterexampleConsumer
