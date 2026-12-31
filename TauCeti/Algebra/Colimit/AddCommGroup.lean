/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Colimit.Module

/-!
# Isomorphisms from direct limits of abelian groups

Mathlib's `AddCommGroup.DirectLimit.lift` maps the direct limit of a directed system of abelian
groups to a group `P`. Mathlib shows that it is injective if the maps from the members are. Here is
the criterion that also covers members that do not inject: the map is bijective if every element of
`P` comes from a member, and every element of a member with image zero vanishes in a later member.

## Main results

* `AddCommGroup.DirectLimit.lift_bijective`: the criterion.
-/

public section

namespace AddCommGroup.DirectLimit

variable {ι : Type*} [Preorder ι] [DecidableEq ι] [Nonempty ι] [IsDirectedOrder ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] {f : ∀ i j, i ≤ j → G i →+ G j} {P : Type*} [AddCommGroup P]
  {g : ∀ i, G i →+ P}

/-- A homomorphism from a direct limit is bijective if every element of the target is in the image
of a member, and every element of a member with image zero vanishes in a later member. -/
theorem lift_bijective (hg : ∀ i j hij x, g j (f i j hij x) = g i x)
    (hsurj : ∀ p, ∃ i x, g i x = p) (hinj : ∀ i x, g i x = 0 → ∃ j hij, f i j hij x = 0) :
    Function.Bijective (lift G f P g hg) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha ↦ ?_, fun p ↦ ?_⟩
  · induction a using DirectLimit.induction_on with | _ i x
    rw [lift_of] at ha
    obtain ⟨j, hij, h⟩ := hinj i x ha
    rw [← of_f hij, h, map_zero]
  · obtain ⟨i, x, rfl⟩ := hsurj p
    exact ⟨of G f i x, lift_of _ _ _ _ _⟩

end AddCommGroup.DirectLimit
