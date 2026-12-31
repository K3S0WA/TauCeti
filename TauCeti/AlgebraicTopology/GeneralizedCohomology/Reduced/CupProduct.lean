/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GeneralizedCohomology.Reduced.InternalProduct
public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.AddBasepoint

/-!
# Cross products and cup products for spaces without basepoint

Let `E` be a reduced cohomology theory with a multiplicative structure, and let `X` be a space such
that the space `X₊` with a disjoint basepoint is a pointed CW complex, for example a Hausdorff CW
complex. Since `X₊` is a cocommutative comonoid for the smash product, the cohomology `E*(X₊)` of
`X` is a graded commutative ring under the cup product
(`TauCeti.ReducedCohomologyTheory.MultiplicativeStructure.gRing`,
`TauCeti.ReducedCohomologyTheory.MultiplicativeStructure.cup_comm`).

This file constructs the cross product `Eᵖ(X₊) × E^q(Y₊) → E^{p+q}(k(X × Y)₊)` from the external
product and proves that it and the cup product determine each other.

## Main declarations

In the namespace `TauCeti.ReducedCohomologyTheory.MultiplicativeStructure`:

* `prodCross`: the cross product;
* `prodCross_eq_cup`: `a × b = pr₁^* a ∪ pr₂^* b`;
* `pull_addBasepointDiag_prodCross`: `a ∪ b = Δ^*(a × b)` for the diagonal `Δ : X → k(X × X)`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.2 (cup and cross
  products in ordinary cohomology).
-/

public section

noncomputable section

universe u v

open CategoryTheory MonoidalCategory ComonObj

namespace TauCeti

open BasedTopologicalSpace PointedCWHomotopyCat

attribute [local instance] ComonObj.instTensorUnit

namespace ReducedCohomologyTheory.MultiplicativeStructure

variable {E : ReducedCohomologyTheory.{u} AddCommGrpCat.{v}} (M : E.MultiplicativeStructure)

/-- The internal product of two pullbacks to a comonoid is a pullback of the external product. -/
lemma cup_pull_pull {C X Y : PointedCWHomotopyCat.{u}} [ComonObj C] (f : C ⟶ X) (g : C ⟶ Y)
    {p q n : ℤ} (h : p + q = n) (a : E.Coh p X) (b : E.Coh q Y) :
    M.cup h (pull f a) (pull g b) = pull (Δ[C] ≫ (f ⊗ₘ g)) (M.cross h a b) := by
  rw [cup_apply, M.cross_pull, pull_pull]

variable {X Y : TopCat.{u}} (hX : isPointedCW (addBasepoint.obj X))
  (hY : isPointedCW (addBasepoint.obj Y))

/-- The **cross product** `Eᵖ(X) × E^q(Y) → Eⁿ(X × Y)`, for `p + q = n`, on the cohomology
`E*(X₊)` of spaces, with the compactly generated topology on `X × Y`. -/
def prodCross {p q n : ℤ} (h : p + q = n) :
    E.Coh p (of _ hX) →+ E.Coh q (of _ hY) →+
      E.Coh n (of _ (isPointedCW_addBasepoint_kelleyProd hX hY)) :=
  (AddMonoidHom.compHom (pull (addBasepointTensorIso hX hY).inv)).comp (M.cross h)

lemma prodCross_apply {p q n : ℤ} (h : p + q = n) (a : E.Coh p (of _ hX))
    (b : E.Coh q (of _ hY)) :
    M.prodCross hX hY h a b = pull (addBasepointTensorIso hX hY).inv (M.cross h a b) :=
  (rfl)

/-- **The cross product is given by cup products**, `a × b = pr₁^* a ∪ pr₂^* b`. -/
theorem prodCross_eq_cup {p q n : ℤ} (h : p + q = n) (a : E.Coh p (of _ hX))
    (b : E.Coh q (of _ hY)) : M.prodCross hX hY h a b =
      M.cup h (pull (addBasepointFst hX hY) a) (pull (addBasepointSnd hX hY) b) := by
  rw [cup_pull_pull, comul_comp_addBasepointFst_tensorHom_addBasepointSnd, prodCross_apply]

/-- **The cup product is the pullback of the cross product** along the diagonal of the space. -/
theorem pull_addBasepointDiag_prodCross [UCompactlyGeneratedSpace.{u} X] {p q n : ℤ} (h : p + q = n)
    (a : E.Coh p (of _ hX)) (b : E.Coh q (of _ hX)) :
    pull (addBasepointDiag hX) (M.prodCross hX hX h a b) = M.cup h a b := by
  rw [prodCross_eq_cup, pull_cup, pull_pull, pull_pull, addBasepointDiag_fst,
    addBasepointDiag_snd, pull_id, pull_id]

end ReducedCohomologyTheory.MultiplicativeStructure

end TauCeti
