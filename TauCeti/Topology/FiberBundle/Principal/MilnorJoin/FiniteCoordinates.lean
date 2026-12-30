/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Principal.MilnorJoin.Coordinates

/-!
# Maps to Milnor's join from finitely many coordinates

Let `G` be a topological group and `X` a topological space. Continuous functions
`w₀, …, w_{N-1} : X → [0, ∞)` with sum `1`, together with maps `ℓ_j : X → G` continuous where `w_j`
is positive, define a continuous map from `X` to Milnor's infinite join of copies of `G`
(`TauCeti.MilnorTotalSpace.ofFinCoord`): the point `x` has weight `w_j x` and label `ℓ_j x` at the
index `j < N`, and weight zero at the other indices. If `G` acts on `X` on the right, the `w_j` are
invariant and the `ℓ_j` are equivariant, then so is this map
(`TauCeti.MilnorTotalSpace.ofFinCoord_op_smul`). It is the case of finitely many nonzero weights of
`TauCeti.MilnorTotalSpace.ofCoord`. This is how a principal bundle with a finite
partition of unity subordinate to trivializing open sets is classified by Milnor's universal
bundle.

## References

* J. Milnor, *Construction of universal bundles, II*, Ann. of Math. (2) 63 (1956), 430–436, §3.
* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4, §12.
-/

public section

noncomputable section

open Function MulOpposite Set Topology

namespace TauCeti.MilnorTotalSpace

variable {G X : Type*} [TopologicalSpace X] {N : ℕ}

variable (w : Fin N → C(X, ℝ)) (ℓ : Fin N → X → G) (hw : ∀ j x, 0 ≤ w j x)
  (hsum : ∀ x, ∑ j, w j x = 1)

private def extendWeight (i : ℕ) : C(X, ℝ) := if h : i < N then w ⟨i, h⟩ else 0

private theorem extendWeight_val (j : Fin N) : extendWeight w j = w j := dite_eq_left j.isLt

private theorem extendWeight_of_le {i : ℕ} (hi : N ≤ i) : extendWeight w i = 0 :=
  dite_eq_right hi.not_gt

private theorem support_extendWeight (x : X) :
    support (fun i ↦ extendWeight w i x) ⊆ Finset.range N := fun i hi ↦ by
  by_contra h
  exact hi (by simp [extendWeight_of_le w (by simpa using h)])

include hsum in
private theorem finsum_extendWeight (x : X) : ∑ᶠ i, extendWeight w i x = 1 := by
  rw [finsum_eq_sum_of_support_subset _ (support_extendWeight w x), Finset.sum_range]
  simpa only [extendWeight_val] using hsum x

include hw in
private theorem extendWeight_nonneg (i : ℕ) (x : X) : 0 ≤ extendWeight w i x := by
  rcases lt_or_ge i N with hi | hi
  · exact (hw ⟨i, hi⟩ x).trans_eq (DFunLike.congr_fun (extendWeight_val w ⟨i, hi⟩) x).symm
  · simp [extendWeight_of_le w hi]

variable [Group G]

private def extendLabel (i : ℕ) (x : X) : G := if h : i < N then ℓ ⟨i, h⟩ x else 1

omit [TopologicalSpace X] in
private theorem extendLabel_val (j : Fin N) : extendLabel ℓ j = ℓ j :=
  funext fun _ ↦ dite_eq_left j.isLt

variable [TopologicalSpace G] (hℓ : ∀ j, ContinuousOn (ℓ j) {x | 0 < w j x})

include hℓ in
private theorem continuousOn_extendLabel (i : ℕ) :
    ContinuousOn (extendLabel ℓ i) {x | 0 < extendWeight w i x} := by
  rcases lt_or_ge i N with hi | hi
  · rw [extendLabel_val ℓ ⟨i, hi⟩, extendWeight_val w ⟨i, hi⟩]
    exact hℓ ⟨i, hi⟩
  · simp [extendWeight_of_le w hi]

/-- **The map to Milnor's join defined by finitely many coordinates**: continuous functions
`w j : X → [0, ∞)`, `j < N`, with sum `1`, and maps `ℓ j : X → G` continuous where `w j` is
positive, define the continuous map sending `x` to the point with weight `w j x` and label `ℓ j x`
at the index `j < N`, and with weight zero at the indices at least `N`. -/
def ofFinCoord : C(X, MilnorTotalSpace G) :=
  ofCoord (extendWeight w) (extendLabel ℓ) (extendWeight_nonneg w hw)
    (fun x ↦ (Finset.finite_toSet _).subset (support_extendWeight w x))
    (finsum_extendWeight w hsum) (continuousOn_extendLabel w ℓ hℓ)

/-- The weight of `ofFinCoord w ℓ` at an index `j < N` is `w j`. -/
@[simp]
theorem weight_ofFinCoord (j : Fin N) (x : X) :
    weight j (ofFinCoord w ℓ hw hsum hℓ x) = w j x :=
  (weight_ofCoord _ _ _ _ _ _ _ _).trans (DFunLike.congr_fun (extendWeight_val w j) x)

/-- The weights of `ofFinCoord w ℓ` vanish at the indices at least `N`. -/
theorem weight_ofFinCoord_of_le {i : ℕ} (hi : N ≤ i) (x : X) :
    weight i (ofFinCoord w ℓ hw hsum hℓ x) = 0 :=
  (weight_ofCoord _ _ _ _ _ _ _ _).trans (DFunLike.congr_fun (extendWeight_of_le w hi) x)

/-- The label of `ofFinCoord w ℓ` at an index `j < N` is `ℓ j` where the weight is positive. -/
@[simp]
theorem label_ofFinCoord {j : Fin N} {x : X} (hx : 0 < w j x) :
    label j (ofFinCoord w ℓ hw hsum hℓ x) = ℓ j x :=
  (label_ofCoord _ _ _ _ _ _ (by rwa [extendWeight_val])).trans (congrFun (extendLabel_val ℓ j) x)

/-- **Equivariant coordinates define an equivariant map to Milnor's join**: if the weights are
invariant under a right action of `G` on `X`, and the labels are equivariant where the weights are
positive, then the map `ofFinCoord w ℓ` is equivariant. -/
theorem ofFinCoord_op_smul [SMul Gᵐᵒᵖ X] (hwG : ∀ j (g : G) x, w j (op g • x) = w j x)
    (hℓG : ∀ j (g : G) x, 0 < w j x → ℓ j (op g • x) = ℓ j x * g) (g : G) (x : X) :
    ofFinCoord w ℓ hw hsum hℓ (op g • x) = op g • ofFinCoord w ℓ hw hsum hℓ x := by
  refine ofCoord_op_smul _ _ _ _ _ _ (fun i g x ↦ ?_) (fun i g x hx ↦ ?_) g x <;>
    rcases lt_or_ge i N with hi | hi
  · rw [extendWeight_val w ⟨i, hi⟩, hwG]
  · simp [extendWeight_of_le w hi]
  · rw [extendWeight_val w ⟨i, hi⟩] at hx
    rw [extendLabel_val ℓ ⟨i, hi⟩, hℓG _ g x hx]
  · simp [extendWeight_of_le w hi] at hx

end TauCeti.MilnorTotalSpace
