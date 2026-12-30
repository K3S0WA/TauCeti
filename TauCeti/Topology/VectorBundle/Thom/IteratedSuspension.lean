/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import TauCeti.Topology.Category.BasedTopologicalSpace.ReducedSuspension
public import TauCeti.Topology.VectorBundle.Thom.Suspension

/-!
# The Thom space of a bundle plus a trivial bundle is an iterated suspension

Let `E → B` be a bundle with normed fibres. Adding the trivial bundle of rank `r` to `E` suspends
its Thom space `r` times: there is an isomorphism of based spaces

  `Th(ℝʳ ⊕ E) ≅ Σʳ Th(E)`

(`TauCeti.thomSpaceTrivialPiProdIso`), over any base.

The fibre of the trivial bundle is `Fin r → ℝ` with the maximum norm, and the sum also carries the
maximum norm. `Σʳ` is the iterate
`TauCeti.BasedTopologicalSpace.iteratedReducedSuspension` of the reduced suspension functor. The
last coordinate of `ℝʳ` is suspended first: the isomorphism for `r + 1` is the one for `r` and the
bundle `ℝ ⊕ E`, followed by the `r`-fold suspension of the homeomorphism
`TauCeti.thomSpaceTrivialProdHomeomorph` (`TauCeti.thomSpaceTrivialPiProdIso_succ`).

## References

* M. F. Atiyah, *Thom complexes*, Proceedings of the London Mathematical Society (3) 11 (1961),
  291–310.
-/

public section

noncomputable section

open Bundle CategoryTheory

universe u v

namespace TauCeti

open BasedTopologicalSpace

section Split

variable {B : Type u} [TopologicalSpace B] {F : Type v} (E : B → Type u)
  [∀ b, NormedAddCommGroup (E b)] [TopologicalSpace (TotalSpace F E)]

variable (F) in
/-- Splitting off the last coordinate: `ℝʳ⁺¹ ⊕ E` is `ℝʳ ⊕ (ℝ ⊕ E)`. -/
def trivialPiSuccProdHomeomorph (r : ℕ) :
    TotalSpace ((Fin (r + 1) → ℝ) × F) (Trivial B (Fin (r + 1) → ℝ) ×ᵇ E) ≃ₜ
      TotalSpace ((Fin r → ℝ) × (ℝ × F)) (Trivial B (Fin r → ℝ) ×ᵇ (Trivial B ℝ ×ᵇ E)) where
  toFun v := ⟨v.proj, Fin.init (α := fun _ ↦ ℝ) v.snd.1, v.snd.1 (Fin.last r), v.snd.2⟩
  invFun v := ⟨v.proj, Fin.snoc (α := fun _ ↦ ℝ) v.snd.1 v.snd.2.1, v.snd.2.2⟩
  left_inv v := congrArg (fun x ↦ (⟨v.proj, x, v.snd.2⟩ :
    TotalSpace ((Fin (r + 1) → ℝ) × F) (Trivial B (Fin (r + 1) → ℝ) ×ᵇ E)))
      (Fin.snoc_init_self (α := fun _ ↦ ℝ) v.snd.1)
  right_inv v := by
    refine congrArg (TotalSpace.mk v.proj) (Prod.ext ?_ (Prod.ext ?_ rfl))
    · exact Fin.init_snoc (α := fun _ ↦ ℝ) _ _
    · exact Fin.snoc_last (α := fun _ ↦ ℝ) _ _
  continuous_toFun := by
    have h := FiberBundle.Prod.continuous_trivial_prod_iff.1 (continuous_id
      (X := TotalSpace ((Fin (r + 1) → ℝ) × F) (Trivial B (Fin (r + 1) → ℝ) ×ᵇ E)))
    exact FiberBundle.Prod.continuous_trivial_prod_iff.2 ⟨h.1,
      continuous_pi fun i ↦ (continuous_apply i.castSucc).comp h.2.1,
      FiberBundle.Prod.continuous_trivial_prod_iff.2
        ⟨h.1, (continuous_apply (Fin.last r)).comp h.2.1, h.2.2⟩⟩
  continuous_invFun := by
    have h := FiberBundle.Prod.continuous_trivial_prod_iff.1 (continuous_id
      (X := TotalSpace ((Fin r → ℝ) × (ℝ × F)) (Trivial B (Fin r → ℝ) ×ᵇ (Trivial B ℝ ×ᵇ E))))
    have h' := FiberBundle.Prod.continuous_trivial_prod_iff.1 h.2.2
    exact FiberBundle.Prod.continuous_trivial_prod_iff.2
      ⟨h.1, Continuous.finSnoc (A := fun _ ↦ ℝ) h.2.1 h'.2.1, h'.2.2⟩

theorem norm_trivialPiSuccProdHomeomorph (r : ℕ)
    (v : TotalSpace ((Fin (r + 1) → ℝ) × F) (Trivial B (Fin (r + 1) → ℝ) ×ᵇ E)) :
    ‖(trivialPiSuccProdHomeomorph F E r v).snd‖ = ‖v.snd‖ := by
  obtain ⟨b, x, v⟩ := v
  -- The norms of the two vectors are unfolded.
  change max ‖Fin.init (α := fun _ ↦ ℝ) x‖ (max ‖x (Fin.last r)‖ ‖v‖) = max ‖x‖ ‖v‖
  have hx : ‖x‖ = max ‖Fin.init (α := fun _ ↦ ℝ) x‖ ‖x (Fin.last r)‖ := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_)
      (max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i ↦ norm_le_pi_norm x _)
        (norm_le_pi_norm x _))
    induction i using Fin.lastCases with
    | last => exact le_max_right _ _
    | cast i => exact (norm_le_pi_norm (Fin.init (α := fun _ ↦ ℝ) x) i).trans (le_max_left _ _)
  rw [hx, max_assoc]

variable (F) in
/-- Adding the trivial bundle of rank zero does not change the total space. -/
def trivialPiZeroProdHomeomorph (hproj : Continuous (TotalSpace.proj : TotalSpace F E → B)) :
    TotalSpace ((Fin 0 → ℝ) × F) (Trivial B (Fin 0 → ℝ) ×ᵇ E) ≃ₜ TotalSpace F E where
  toFun v := ⟨v.proj, v.snd.2⟩
  invFun v := ⟨v.proj, (0 : Fin 0 → ℝ), v.snd⟩
  left_inv v := congrArg (TotalSpace.mk v.proj)
    (Prod.ext (Subsingleton.elim (α := Fin 0 → ℝ) _ _) rfl)
  right_inv _ := rfl
  continuous_toFun := FiberBundle.Prod.continuous_totalSpaceSnd
  continuous_invFun :=
    FiberBundle.Prod.continuous_trivial_prod_iff.2 ⟨hproj, continuous_const, continuous_id⟩

theorem norm_trivialPiZeroProdHomeomorph
    (hproj : Continuous (TotalSpace.proj : TotalSpace F E → B))
    (v : TotalSpace ((Fin 0 → ℝ) × F) (Trivial B (Fin 0 → ℝ) ×ᵇ E)) :
    ‖(trivialPiZeroProdHomeomorph F E hproj v).snd‖ = ‖v.snd‖ := by
  obtain ⟨b, x, v⟩ := v
  -- The norms of the two vectors are unfolded.
  change ‖v‖ = max ‖x‖ ‖v‖
  rw [Subsingleton.elim x 0]
  exact (max_eq_right (norm_zero.trans_le (norm_nonneg v))).symm

end Split

/-- **The Thom space of `ℝʳ ⊕ E` is the `r`-fold reduced suspension of the Thom space of `E`**, for
a bundle `E` with normed fibres and continuous projection, over any base. The fibres of the sum
carry the maximum norm. The last coordinate of `ℝʳ` is suspended first. -/
def thomSpaceTrivialPiProdIso {B : Type u} [TopologicalSpace B] :
    ∀ (r : ℕ) (F : Type v) (E : B → Type u) [∀ b, NormedAddCommGroup (E b)]
      [TopologicalSpace (TotalSpace F E)] (_ : Continuous (TotalSpace.proj : TotalSpace F E → B)),
      (⟨thomSpace ((Fin r → ℝ) × F) (Trivial B (Fin r → ℝ) ×ᵇ E), thomSpaceBasepoint _ _⟩ :
          BasedTopologicalSpace.{u}) ≅
        (iteratedReducedSuspension r).obj ⟨thomSpace F E, thomSpaceBasepoint F E⟩
  | 0, F, E, _, _, hproj =>
    isoOfHomeomorph (thomSpaceCongr (trivialPiZeroProdHomeomorph F E hproj)
      (norm_trivialPiZeroProdHomeomorph E hproj)) (thomSpaceCongr_basepoint _ _)
  | r + 1, F, E, _, _, hproj =>
    isoOfHomeomorph (thomSpaceCongr (trivialPiSuccProdHomeomorph F E r)
        (norm_trivialPiSuccProdHomeomorph E r)) (thomSpaceCongr_basepoint _ _) ≪≫
      thomSpaceTrivialPiProdIso r (ℝ × F) (Trivial B ℝ ×ᵇ E)
        (hproj.comp FiberBundle.Prod.continuous_totalSpaceSnd) ≪≫
      (iteratedReducedSuspension r).mapIso
        (isoOfHomeomorph (thomSpaceTrivialProdHomeomorph F E hproj)
          (thomSpaceTrivialProdHomeomorph_basepoint hproj))

section Lemmas

variable {B : Type u} [TopologicalSpace B] (F : Type v) (E : B → Type u)
  [∀ b, NormedAddCommGroup (E b)] [TopologicalSpace (TotalSpace F E)]
  (hproj : Continuous (TotalSpace.proj : TotalSpace F E → B))

theorem thomSpaceTrivialPiProdIso_zero :
    thomSpaceTrivialPiProdIso 0 F E hproj =
      isoOfHomeomorph (thomSpaceCongr (trivialPiZeroProdHomeomorph F E hproj)
        (norm_trivialPiZeroProdHomeomorph E hproj)) (thomSpaceCongr_basepoint _ _) := by
  rw [thomSpaceTrivialPiProdIso]

/-- The isomorphism for `r + 1` splits off the last coordinate and suspends it first. -/
theorem thomSpaceTrivialPiProdIso_succ (r : ℕ) :
    thomSpaceTrivialPiProdIso (r + 1) F E hproj =
      isoOfHomeomorph (thomSpaceCongr (trivialPiSuccProdHomeomorph F E r)
          (norm_trivialPiSuccProdHomeomorph E r)) (thomSpaceCongr_basepoint _ _) ≪≫
        thomSpaceTrivialPiProdIso r (ℝ × F) (Trivial B ℝ ×ᵇ E)
          (hproj.comp FiberBundle.Prod.continuous_totalSpaceSnd) ≪≫
        (iteratedReducedSuspension r).mapIso
          (isoOfHomeomorph (thomSpaceTrivialProdHomeomorph F E hproj)
            (thomSpaceTrivialProdHomeomorph_basepoint hproj)) := by
  rw [thomSpaceTrivialPiProdIso]

end Lemmas

end TauCeti
