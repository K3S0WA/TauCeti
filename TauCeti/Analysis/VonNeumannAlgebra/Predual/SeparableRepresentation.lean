/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
public import TauCeti.Analysis.CStarAlgebra.Representation.VectorFunctional
public import TauCeti.Analysis.VonNeumannAlgebra.Predual
import TauCeti.Analysis.CStarAlgebra.GNS.Nondegenerate
import TauCeti.Analysis.CStarAlgebra.State.Series
import TauCeti.Analysis.Normed.Operator.Norming
import TauCeti.Analysis.VonNeumannAlgebra.Predual.Mul
import TauCeti.Analysis.VonNeumannAlgebra.Predual.Representation
import TauCeti.Analysis.VonNeumannAlgebra.Predual.Star

/-!
# W⋆-algebras with separable predual

Let `A` be a unital C⋆-algebra with a predual `P`. Then `P` is separable if and only if `A` has a
faithful normal unital representation on a separable Hilbert space
(`Submodule.IsPredual.separableSpace_iff_exists_representation`). Normal means that the matrix
coefficients belong to `P` (`Submodule.IsNormalRepresentation`).

If `P` is separable, then a weighted sum of countably many positive functionals in `P` is a positive
functional `ω` in `P` that vanishes at no nonzero positive element
(`Submodule.IsPredual.exists_positive_mem_forall_eq_zero`). The GNS representation of `ω` is
faithful and normal. Its Hilbert space is separable since the classes of countably many elements of
`A` that separate the functionals in `P` span a dense subspace. Conversely, `P` is the closed span
of the matrix coefficients of a faithful normal representation.

## References

* C. Anantharaman and S. Popa, *An Introduction to II₁ Factors*, §2.6.
* J. Peterson, *Notes on von Neumann Algebras* (2013), §2.8.
-/

public section

open Set Topology TopologicalSpace
open scoped ComplexOrder InnerProductSpace

universe u

namespace Submodule.IsPredual

section Faithful

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {P : Submodule ℂ (StrongDual ℂ A)}

/-- A separable predual contains a **faithful positive functional**: one that vanishes at no nonzero
nonnegative element. -/
theorem exists_positive_mem_forall_eq_zero (hP : P.IsPredual) [SeparableSpace P] :
    ∃ ω : A →P[ℂ] ℂ, (ω : StrongDual ℂ A) ∈ P ∧ ∀ a, 0 ≤ a → ω a = 0 → a = 0 := by
  -- A dense sequence `ω` of positive functionals in `P`.
  let T : Set (StrongDual ℂ A) := {φ | φ ∈ P ∧ ∃ ω : A →P[ℂ] ℂ, (ω : StrongDual ℂ A) = φ}
  have hT : IsSeparable T :=
    (IsSeparable.of_subtype (P : Set (StrongDual ℂ A))).mono fun φ hφ ↦ hφ.1
  obtain ⟨d, hdT, hd, hTd⟩ := hT.exists_countable_dense_subset
  obtain ⟨v, hv⟩ := (hd.insert 0).exists_eq_range (insert_nonempty 0 d)
  have hvT (n : ℕ) : v n ∈ T := by
    rcases hv ▸ mem_range_self n with h | h
    · exact h ▸ ⟨P.zero_mem, 0, by ext; simp⟩
    · exact hdT h
  choose hvP ω hω using hvT
  let w (n : ℕ) : ℝ := (1 / 2) ^ n / (‖v n‖ + 1)
  have hw (n : ℕ) : 0 < w n := by positivity
  let f (n : ℕ) : A →P[ℂ] ℂ := .mk₀ ((w n : ℂ) • v n) fun a ha ↦
    mul_nonneg (Complex.zero_le_real.2 (hw n).le) (hω n ▸ (ω n).map_nonneg ha)
  have hf : Summable fun n ↦ (f n : StrongDual ℂ A) := by
    refine .of_norm_bounded (g := fun n ↦ (1 / 2 : ℝ) ^ n) (by simpa using summable_geometric_two)
      fun n ↦ ?_
    -- The functional underlying `f n`, by definition.
    change ‖(w n : ℂ) • v n‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw n).le, div_mul_eq_mul_div]
    exact div_le_of_le_mul₀ (by positivity) (by positivity) (by gcongr; linarith)
  refine ⟨.tsum f, ?_, fun a ha h0 ↦ hP.eq_of_forall_positive_apply_eq fun ψ hψ ↦ ?_⟩
  · rw [PositiveContinuousLinearMap.toContinuousLinearMap_tsum]
    exact hP.isClosed.mem_of_tendsto hf.hasSum
      (.of_forall fun s ↦ sum_mem fun n _ ↦ P.smul_mem _ (hvP n))
  · -- All `v n` vanish at `a`, and `ψ` is in their closure.
    have hva (n : ℕ) : v n a = 0 := by
      have h := (PositiveContinuousLinearMap.tsum_apply_eq_zero_iff hf ha).1 h0 n
      exact (mul_eq_zero.1 h).resolve_left (Complex.ofReal_ne_zero.2 (hw n).ne')
    have hcl : IsClosed {φ : StrongDual ℂ A | φ a = 0} := isClosed_eq (by fun_prop) (by fun_prop)
    have hd0 : d ⊆ {φ : StrongDual ℂ A | φ a = 0} := fun φ hφ ↦ by
      obtain ⟨n, rfl⟩ := hv ▸ mem_insert_of_mem 0 hφ
      exact hva n
    rw [map_zero]
    exact closure_minimal hd0 hcl (hTd ⟨hψ, ψ, rfl⟩)

/-- If a predual is separable, then the GNS space of each of its positive functionals is
separable. -/
private theorem separableSpace_gns (hP : P.IsPredual) [SeparableSpace P] {ω : A →P[ℂ] ℂ}
    (hω : (ω : StrongDual ℂ A) ∈ P) : SeparableSpace ω.toPositiveLinearMap.GNS := by
  set f := ω.toPositiveLinearMap
  obtain ⟨D, hD, hne, -, hn⟩ :=
    (IsSeparable.of_subtype (P : Set (StrongDual ℂ A))).exists_countable_norming
  have htop : (span ℂ (f.toGNS '' D)).topologicalClosure = ⊤ := by
    rw [topologicalClosure_eq_top_iff, eq_bot_iff]
    -- For `ξ` orthogonal to the classes of `D`, the functional `x ↦ ⟪ξ, [x]⟫` in `P` is zero.
    refine fun ξ hξ ↦ ?_
    obtain ⟨φ, hφ, h⟩ :=
      isNormalRepresentation_iff.1 (hP.isNormalRepresentation_gns hω) ξ f.gnsVector
    have h' (x : A) : φ x = ⟪ξ, f.toGNS x⟫_ℂ := by
      rw [h, f.gnsVector_eq_toGNS_one, f.gnsNonUnitalStarAlgHom_apply_toGNS, mul_one]
    have hφ0 : φ = 0 := by
      have hD0 : ∀ d ∈ D, ‖φ d‖ = 0 := fun d hd ↦ by
        rw [h', (mem_orthogonal' _ ξ).1 hξ _ (subset_span (mem_image_of_mem _ hd)), norm_zero]
      rw [← norm_eq_zero, hn φ hφ, image_congr hD0, hne.image_const, csSup_singleton]
    refine f.denseRange_toGNS.eq_zero_of_inner_right ℂ fun x ↦ ?_
    rw [inner_eq_zero_symm, ← h', hφ0, zero_apply]
  have h : IsSeparable ((span ℂ (f.toGNS '' D)).topologicalClosure : Set f.GNS) :=
    (((hD.image _).isSeparable.span (R := ℂ)).closure)
  rw [htop] at h
  exact isSeparable_univ_iff.1 h

end Faithful

/-- **Separable preduals and separable Hilbert spaces.** The predual of a W⋆-algebra is separable if
and only if the algebra has a faithful normal unital representation on a separable Hilbert space. -/
theorem separableSpace_iff_exists_representation {A : Type u} [CStarAlgebra A]
    {P : Submodule ℂ (StrongDual ℂ A)} (hP : P.IsPredual) :
    SeparableSpace P ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)), SeparableSpace H ∧ Function.Injective π ∧
          P.IsNormalRepresentation π := by
  constructor
  · intro
    let := CStarAlgebra.spectralOrder A
    have := CStarAlgebra.spectralOrderedRing A
    obtain ⟨ω, hω, h0⟩ := hP.exists_positive_mem_forall_eq_zero
    set f := ω.toPositiveLinearMap
    refine ⟨f.GNS, inferInstance, inferInstance, inferInstance, f.gnsStarAlgHom,
      hP.separableSpace_gns hω, ?_,
      isNormalRepresentation_iff.2 fun ξ η ↦ ?_⟩
    · refine (injective_iff_map_eq_zero _).2 fun a ha ↦ star_mul_self_eq_zero.1 <|
        h0 _ (star_mul_self_nonneg a) ?_
      have h1 : f.toGNS a = 0 := by
        have h2 : f.gnsNonUnitalStarAlgHom a (f.toGNS 1) = 0 :=
          congr($ha (f.toGNS 1))
        rwa [f.gnsNonUnitalStarAlgHom_apply_toGNS, mul_one] at h2
      exact (f.toGNS_eq_zero_iff a).1 h1
    · simpa using isNormalRepresentation_iff.1 (hP.isNormalRepresentation_gns hω) ξ η
  · rintro ⟨H, _, _, _, π, _, hπ, hπP⟩
    let π' : A →L[ℂ] H →L[ℂ] H := π.toLinearMap.mkContinuous 1 fun a ↦ by
      simpa using NonUnitalStarAlgHom.norm_apply_le π a
    let c (p : H × H) : StrongDual ℂ A := innerSL ℂ p.1 ∘L π'.flip p.2
    have hc : Continuous c := by fun_prop
    have hS : {φ : StrongDual ℂ A | ∃ ξ η, ∀ a, φ a = ⟪ξ, π a η⟫_ℂ} ⊆ range c :=
      fun φ ⟨ξ, η, h⟩ ↦ ⟨(ξ, η), ContinuousLinearMap.ext fun a ↦ (h a).symm⟩
    rw [hP.eq_topologicalClosure_span hπ hπP]
    exact (((isSeparable_range hc).mono hS).span (R := ℂ)).closure.separableSpace

end Submodule.IsPredual
