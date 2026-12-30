/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Principal.MilnorJoin.Basic

/-!
# Maps to Milnor's join from coordinates

Let `G` be a topological group and `X` a topological space. Continuous functions
`w₀, w₁, … : X → [0, ∞)`, of which only finitely many are nonzero at each point and whose sum is
`1`, together with maps `ℓ_i : X → G` continuous where `w_i` is positive, define a continuous map
from `X` to Milnor's infinite join of copies of `G` (`TauCeti.MilnorTotalSpace.ofCoord`): the point
`x` has weight `w_i x` and label `ℓ_i x` at the index `i`. The functions `w_i` need not be locally
finite. If `G` acts on `X` on the right, the `w_i` are invariant and the `ℓ_i` are equivariant, then
so is this map (`TauCeti.MilnorTotalSpace.ofCoord_op_smul`).

## References

* J. Milnor, *Construction of universal bundles, II*, Ann. of Math. (2) 63 (1956), 430–436, §3.
* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4, §12.
-/

public section

noncomputable section

open Function MulOpposite Set Topology

namespace TauCeti.MilnorTotalSpace

variable {G X : Type*} [TopologicalSpace X] (w : ℕ → C(X, ℝ)) (ℓ : ℕ → X → G)
  (hw : ∀ i x, 0 ≤ w i x) (hfin : ∀ x, (support fun i ↦ w i x).Finite)
  (hsum : ∀ x, ∑ᶠ i, w i x = 1)

private def coordPt (x : X) : MilnorTotalSpace G :=
  ofFinsetCoord (hfin x).toFinset (fun i ↦ w i x) (fun i ↦ ℓ i x) (fun i _ ↦ hw i x)
    ((finsum_eq_sum _ (hfin x)).symm.trans (hsum x))

private theorem weight_coordPt (i : ℕ) (x : X) : weight i (coordPt w ℓ hw hfin hsum x) = w i x := by
  rw [coordPt, weight_ofFinsetCoord]
  split_ifs with h
  · rfl
  · exact (notMem_support.1 (mt (hfin x).mem_toFinset.2 h)).symm

private theorem label_coordPt {i : ℕ} {x : X} (hx : 0 < w i x) :
    label i (coordPt w ℓ hw hfin hsum x) = ℓ i x :=
  label_ofFinsetCoord _ _ _ _ _ ((hfin x).mem_toFinset.2 hx.ne') hx

variable [TopologicalSpace G] (hℓ : ∀ i, ContinuousOn (ℓ i) {x | 0 < w i x})

/-- **The map to Milnor's join defined by coordinates**: continuous functions `w i : X → [0, ∞)`,
finitely many of them nonzero at each point, with sum `1`, and maps `ℓ i : X → G` continuous where
`w i` is positive, define the continuous map sending `x` to the point with weight `w i x` and label
`ℓ i x` at the index `i`. -/
def ofCoord : C(X, MilnorTotalSpace G) where
  toFun := coordPt w ℓ hw hfin hsum
  continuous_toFun := by
    refine continuous_iff.2 ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> simp only [weight_coordPt]
    · exact (w i).continuous
    · exact (hℓ i).congr fun x hx ↦ label_coordPt w ℓ hw hfin hsum hx

/-- The weight of `ofCoord w ℓ` at the index `i` is `w i`. -/
@[simp]
theorem weight_ofCoord (i : ℕ) (x : X) : weight i (ofCoord w ℓ hw hfin hsum hℓ x) = w i x :=
  weight_coordPt w ℓ hw hfin hsum i x

/-- The label of `ofCoord w ℓ` at the index `i` is `ℓ i` where the weight is positive. -/
@[simp]
theorem label_ofCoord {i : ℕ} {x : X} (hx : 0 < w i x) :
    label i (ofCoord w ℓ hw hfin hsum hℓ x) = ℓ i x :=
  label_coordPt w ℓ hw hfin hsum hx

/-- **Equivariant coordinates define an equivariant map to Milnor's join**: if the weights are
invariant under a right action of `G` on `X`, and the labels are equivariant where the weights are
positive, then the map `ofCoord w ℓ` is equivariant. -/
theorem ofCoord_op_smul [Group G] [SMul Gᵐᵒᵖ X] (hwG : ∀ i (g : G) x, w i (op g • x) = w i x)
    (hℓG : ∀ i (g : G) x, 0 < w i x → ℓ i (op g • x) = ℓ i x * g) (g : G) (x : X) :
    ofCoord w ℓ hw hfin hsum hℓ (op g • x) = op g • ofCoord w ℓ hw hfin hsum hℓ x := by
  refine ext_coord (fun i ↦ ?_) fun i hi ↦ ?_
  · rw [weight_smul, weight_ofCoord, weight_ofCoord, hwG]
  · rw [mem_coordSet_iff, weight_ofCoord] at hi
    have hx : 0 < w i x := by rwa [← hwG i g]
    rw [label_op_smul g (by rwa [mem_coordSet_iff, weight_ofCoord]), label_ofCoord _ _ _ _ _ _ hi,
      label_ofCoord _ _ _ _ _ _ hx, hℓG i g x hx]

end TauCeti.MilnorTotalSpace
