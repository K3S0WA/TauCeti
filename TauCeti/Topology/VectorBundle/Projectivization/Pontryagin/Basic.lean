/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Projectivization.Chern.Basic
public import TauCeti.Topology.VectorBundle.Riemannian.Complexification
import TauCeti.Topology.VectorBundle.Projectivization.Chern.WhitneySum

/-!
# Pontryagin classes

Let `E → B` be a real vector bundle with fibre inner products over a compact base. Its
complexification `ℂ ⊗ E` is a Hermitian vector bundle
(`TauCeti.Topology.VectorBundle.Riemannian.Complexification`), and the **Pontryagin classes** of `E`
are

`pᵢ(E) = (-1)ⁱ c₂ᵢ(ℂ ⊗ E) ∈ H⁴ⁱ(B; ℤ)`

(`TauCeti.pontryaginClass`), with the Chern classes `TauCeti.chernClass`. Hence `p₀(E) = 1` and
`pᵢ(E) = 0` for `2i > rank E`; the classes are natural and depend only on the isomorphism class of
`E`.

For two bundles the Whitney sum formula of the Chern classes, applied to
`ℂ ⊗ (E₁ ⊕ E₂) ≅ (ℂ ⊗ E₁) ⊕ (ℂ ⊗ E₂)`, gives

`pₖ(E₁ ⊕ E₂) = ∑_{i ≤ k} pᵢ(E₁) pₖ₋ᵢ(E₂) + (-1)ᵏ ∑_{i < k} c₂ᵢ₊₁(ℂ ⊗ E₁) c₂₍ₖ₋ᵢ₎₋₁(ℂ ⊗ E₂)`

(`TauCeti.of_pontryaginClass_hermitianSum`). The usual statement is that the Whitney sum formula
`p(E₁ ⊕ E₂) = p(E₁) p(E₂)` holds up to elements of order `2`: the odd Chern classes of a
complexification are killed by `2`, because `ℂ ⊗ E` is isomorphic to its conjugate. That is not
proved here. If one of the bundles is trivial the last sum vanishes, so the Pontryagin classes are
stable (`TauCeti.pontryaginClass_hermitianSum_trivial`).

## Main definition

* `TauCeti.pontryaginClass F E i`: the class `pᵢ(E) ∈ H⁴ⁱ(B; ℤ)`.

## Main results

* `TauCeti.pontryaginClass_eq_neg_one_pow_smul_chernClass`: `pᵢ(E) = (-1)ⁱ c₂ᵢ(ℂ ⊗ E)`, with any
  model space for the projectivization.
* `TauCeti.pontryaginClass_zero`, `TauCeti.pontryaginClass_eq_zero_of_finrank_lt_two_mul`:
  `p₀(E) = 1`, and `pᵢ(E) = 0` for `2i > rank E`.
* `TauCeti.singularCohomologyMap_pontryaginClass`, `TauCeti.pontryaginClass_pullback`,
  `TauCeti.pontryaginClass_eq_of_continuousLinearEquiv`: naturality and invariance under
  isomorphisms.
* `TauCeti.of_pontryaginClass_hermitianSum`: the formula for `pₖ(E₁ ⊕ E₂)` above.
* `TauCeti.pontryaginClass_trivial_eq_zero`, `TauCeti.pontryaginClass_hermitianSum_trivial`:
  trivial bundles and stability.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §15 (Pontryagin classes).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Bundle Module DirectSum
open scoped TensorProduct

namespace TauCeti

-- Cohomology with unit coefficients `ℤ` is taken with the `ℤ`-linear structure
-- `ModuleCat.instLinear` of a category of modules, which the cohomology rings use.
attribute [local instance 1100] ModuleCat.instLinear

attribute [local instance] TensorProduct.complexInnerProductSpace

/-- The even integral cohomology group `H²ⁱ(X; ℤ)`, as a family indexed by `i`. -/
local macro "evenH(" X:term ")" : term => `(fun i : ℕ ↦
  (TopCat.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) $X (2 * i) : Type))

variable {B : Type} [TopologicalSpace B] [CompactSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E]

/-- The standard Hermitian space of the dimension of `F`, a model for the fibres of the
projectivization of the complexification. -/
private theorem fact_finrank_euclideanSpace (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Fact (finrank ℂ (EuclideanSpace ℂ (Fin (finrank ℝ F))) = finrank ℂ (Complexification F)) :=
  ⟨by rw [finrank_euclideanSpace_fin, Complexification.finrank_complex]⟩

attribute [local instance] fact_finrank_euclideanSpace

variable (F E) in
/-- The `i`-th **Pontryagin class** `pᵢ(E) = (-1)ⁱ c₂ᵢ(ℂ ⊗ E) ∈ H⁴ⁱ(B; ℤ)` of a real vector bundle
`E` with fibre inner products over a compact base. -/
def pontryaginClass (i : ℕ) :
    (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ))
      (2 * (2 * i)) :=
  (-1 : ℤ) ^ i • chernClass (Complexification F) (fun x ↦ ℂ ⊗[ℝ] E x)
    (EuclideanSpace ℂ (Fin (finrank ℝ F))) (2 * i)

/-- `pᵢ(E) = (-1)ⁱ c₂ᵢ(ℂ ⊗ E)`, where the Chern class is computed with any model space `V`. -/
theorem pontryaginClass_eq_neg_one_pow_smul_chernClass (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [FiniteDimensional ℂ V]
    [Fact (finrank ℂ V = finrank ℂ (Complexification F))] (i : ℕ) :
    pontryaginClass F E i =
      (-1 : ℤ) ^ i • chernClass (Complexification F) (fun x ↦ ℂ ⊗[ℝ] E x) V (2 * i) :=
  congrArg _ (chernClass_modelSpace_eq _)

/-- `p₀(E) = 1`. -/
@[simp]
theorem pontryaginClass_zero :
    pontryaginClass F E 0 = (TopCat.of B).singularCohomologyZeroOne := by
  rw [pontryaginClass, pow_zero, one_smul]
  exact chernClass_zero

/-- **The Pontryagin classes vanish above half the rank**: `pᵢ(E) = 0` for `2i > rank E`. -/
theorem pontryaginClass_eq_zero_of_finrank_lt_two_mul {i : ℕ} (h : finrank ℝ F < 2 * i) :
    pontryaginClass F E i = 0 := by
  rw [pontryaginClass, chernClass_eq_zero_of_finrank_lt (by
    rwa [Complexification.finrank_complex])]
  exact zsmul_zero _

/-! ### Naturality -/

section Naturality

variable {B' : Type} [TopologicalSpace B'] [CompactSpace B']
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']

/-- **Naturality of the Pontryagin classes.** Let `g : B' → B` be a continuous map of compact spaces
and `Φ b : E' b ≃L E (g b)` continuous linear equivalences of the fibres, continuous as a map of
total spaces. Then `g^* pᵢ(E) = pᵢ(E')` for every `i`. -/
theorem singularCohomologyMap_pontryaginClass {E' : B' → Type}
    [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
    [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E']
    [ContinuousFiberNorm F' E'] {g : C(B', B)} {Φ : ∀ b, E' b ≃L[ℝ] E (g b)}
    (hΦ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (g v.proj) (Φ v.proj v.snd))
    (i : ℕ) :
    TopCat.singularCohomologyMap (TopCat.ofHom g) (2 * (2 * i)) (pontryaginClass F E i) =
      pontryaginClass F' E' i := by
  have hΦ' : Continuous fun u : TotalSpace (Complexification F') fun x ↦ ℂ ⊗[ℝ] E' x ↦
      TotalSpace.mk' (Complexification F) (E := fun x ↦ ℂ ⊗[ℝ] E x) (g u.proj)
        ((Φ u.proj).baseChangeComplex u.snd) :=
    (continuous_totalSpaceMk_baseChangeComplex
      (Φ := fun b ↦ (Φ b).toContinuousLinearMap) hΦ).congr fun u ↦ congrArg (TotalSpace.mk _)
        (DFunLike.congr_fun (Φ u.proj).toContinuousLinearMap_baseChangeComplex.symm u.snd)
  rw [pontryaginClass, pontryaginClass, map_zsmul,
    singularCohomologyMap_chernClass (V' := EuclideanSpace ℂ (Fin (finrank ℝ F')))
      (Φ := fun b ↦ (Φ b).baseChangeComplex) hΦ']

/-- **Pontryagin classes of a pullback.** For a continuous map `g : B' → B` of compact spaces,
`pᵢ(g^* E) = g^* pᵢ(E)` for every `i`. -/
@[simp]
theorem pontryaginClass_pullback (g : C(B', B)) (i : ℕ) :
    pontryaginClass F ((g : B' → B) *ᵖ E) i =
      TopCat.singularCohomologyMap (TopCat.ofHom g) (2 * (2 * i)) (pontryaginClass F E i) :=
  (singularCohomologyMap_pontryaginClass (E' := (g : B' → B) *ᵖ E)
    (Φ := fun b ↦ ContinuousLinearEquiv.refl ℝ (E (g b))) (Pullback.continuous_lift F E g) i).symm

/-- **Isomorphic bundles have the same Pontryagin classes.** The isomorphisms of the fibres need not
be isometric. -/
theorem pontryaginClass_eq_of_continuousLinearEquiv {E' : B → Type}
    [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
    [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E']
    [ContinuousFiberNorm F' E'] {Φ : ∀ b, E' b ≃L[ℝ] E b}
    (hΦ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F v.proj (Φ v.proj v.snd))
    (i : ℕ) : pontryaginClass F' E' i = pontryaginClass F E i :=
  (singularCohomologyMap_pontryaginClass (g := .id B) hΦ i).symm.trans
    (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id _ _) _)

end Naturality

/-! ### Trivial bundles -/

/-- The complexification of a trivial bundle has the Chern classes of a trivial bundle. -/
private theorem chernClass_complexification_trivial_eq_zero {G : Type} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] {i : ℕ} (hi : i ≠ 0) :
    chernClass (B := B) (Complexification G) (fun x ↦ ℂ ⊗[ℝ] Trivial B G x)
      (EuclideanSpace ℂ (Fin (finrank ℝ G))) i = 0 := by
  have : FiniteDimensional ℂ (ℂ ⊗[ℝ] G) := inferInstance
  refine chernClass_eq_zero_of_continuousLinearEquiv (F' := ℂ ⊗[ℝ] G)
    (fun _ ↦ ContinuousLinearEquiv.refl ℂ (ℂ ⊗[ℝ] G)) ?_ hi
  have h := continuous_complexification_totalSpace_iff.1
    (continuous_id (X := TotalSpace (Complexification G) fun x ↦ ℂ ⊗[ℝ] Trivial B G x))
  have hs := (Trivial.isInducing_toProd B G).continuous
  exact (isInducing_realPart_prod_imaginaryPart G).continuous_iff.2
    ((continuous_snd.comp (hs.comp h.1)).prodMk (continuous_snd.comp (hs.comp h.2)))

/-- **The Pontryagin classes of a trivial bundle vanish in positive degrees.** -/
theorem pontryaginClass_trivial_eq_zero (B : Type) [TopologicalSpace B] [CompactSpace B]
    (G : Type) [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] {i : ℕ}
    (hi : i ≠ 0) : pontryaginClass G (Trivial B G) i = 0 := by
  rw [pontryaginClass, chernClass_complexification_trivial_eq_zero (by omega)]
  exact zsmul_zero _

/-! ### Direct sums -/

section DirectSum

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {E₂ : B → Type} [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace ℝ (E₂ x)]
  [TopologicalSpace (TotalSpace G E₂)] [FiberBundle G E₂] [VectorBundle ℝ G E₂]
  [ContinuousFiberNorm G E₂]

/-- The Whitney sum formula for the Chern classes of `ℂ ⊗ (E₁ ⊕ E₂)`. -/
private theorem of_chernClass_complexification_hermitianSum (m : ℕ) :
    DirectSum.of evenH(TopCat.of B) m (chernClass (Complexification (F × G))
        (fun x ↦ ℂ ⊗[ℝ] HermitianSum ℝ E E₂ x) (EuclideanSpace ℂ (Fin (finrank ℝ (F × G)))) m) =
      ∑ j ∈ Finset.range (m + 1),
        DirectSum.of evenH(TopCat.of B) j (chernClass (Complexification F) (fun x ↦ ℂ ⊗[ℝ] E x)
          (EuclideanSpace ℂ (Fin (finrank ℝ F))) j) *
        DirectSum.of evenH(TopCat.of B) (m - j) (chernClass (Complexification G)
          (fun x ↦ ℂ ⊗[ℝ] E₂ x) (EuclideanSpace ℂ (Fin (finrank ℝ G))) (m - j)) := by
  have : Fact (finrank ℂ (EuclideanSpace ℂ (Fin (finrank ℝ (F × G)))) =
      finrank ℂ (Complexification F × Complexification G)) :=
    ⟨by simp [Module.finrank_prod]⟩
  rw [chernClass_eq_of_continuousLinearEquiv
    (V := EuclideanSpace ℂ (Fin (finrank ℝ (F × G))))
    (continuous_totalSpaceMk_complexificationHermitianSumEquiv (F := F) (E := E) (F₂ := G)
      (E₂ := E₂))]
  exact of_chernClass_hermitianSum m

/-- A sum over `j ≤ 2 k` splits into the sums over the even and the odd `j`. -/
private theorem sum_range_two_mul_add_one {M : Type*} [AddCommMonoid M] (f : ℕ → M) (k : ℕ) :
    ∑ j ∈ Finset.range (2 * k + 1), f j =
      ∑ i ∈ Finset.range (k + 1), f (2 * i) + ∑ i ∈ Finset.range k, f (2 * i + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    rw [hk, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun i ↦ f (2 * i)) (k + 1),
      Finset.sum_range_succ (fun i ↦ f (2 * i + 1)) k, hk]
    abel

/-- **The Pontryagin classes of a direct sum**, exactly and not only up to `2`-torsion:
`pₖ(E₁ ⊕ E₂) = ∑_{i ≤ k} pᵢ(E₁) pₖ₋ᵢ(E₂) + (-1)ᵏ ∑_{i < k} c₂ᵢ₊₁(ℂ ⊗ E₁) c₂₍ₖ₋ᵢ₎₋₁(ℂ ⊗ E₂)` in the
even integral cohomology ring of the base. The Chern classes may be computed with any model spaces
`V₁` and `V₂`. -/
theorem of_pontryaginClass_hermitianSum (V₁ V₂ : Type)
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [CompleteSpace V₁] [FiniteDimensional ℂ V₁]
    [Fact (finrank ℂ V₁ = finrank ℂ (Complexification F))]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [CompleteSpace V₂] [FiniteDimensional ℂ V₂]
    [Fact (finrank ℂ V₂ = finrank ℂ (Complexification G))] (k : ℕ) :
    DirectSum.of evenH(TopCat.of B) (2 * k) (pontryaginClass (F × G) (HermitianSum ℝ E E₂) k) =
      ∑ i ∈ Finset.range (k + 1), DirectSum.of evenH(TopCat.of B) (2 * i) (pontryaginClass F E i) *
        DirectSum.of evenH(TopCat.of B) (2 * (k - i)) (pontryaginClass G E₂ (k - i)) +
      (-1 : ℤ) ^ k • ∑ i ∈ Finset.range k,
        DirectSum.of evenH(TopCat.of B) (2 * i + 1)
          (chernClass (Complexification F) (fun x ↦ ℂ ⊗[ℝ] E x) V₁ (2 * i + 1)) *
        DirectSum.of evenH(TopCat.of B) (2 * (k - i) - 1)
          (chernClass (Complexification G) (fun x ↦ ℂ ⊗[ℝ] E₂ x) V₂ (2 * (k - i) - 1)) := by
  rw [pontryaginClass, map_zsmul, of_chernClass_complexification_hermitianSum,
    sum_range_two_mul_add_one, smul_add, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi : i ≤ k := Finset.mem_range_succ_iff.1 hi
    rw [pontryaginClass, pontryaginClass, map_zsmul, map_zsmul, smul_mul_smul_comm, ← pow_add,
      Nat.add_sub_cancel' hi, show 2 * k - 2 * i = 2 * (k - i) by omega]
  · refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [chernClass_modelSpace_eq (F := Complexification F) (V' := V₁),
      chernClass_modelSpace_eq (F := Complexification G) (V' := V₂),
      show 2 * k - (2 * i + 1) = 2 * (k - i) - 1 by omega]

/-- **Stability of the Pontryagin classes**: adding a trivial bundle does not change them,
`pₖ(E ⊕ ε) = pₖ(E)`. -/
@[simp]
theorem pontryaginClass_hermitianSum_trivial {G : Type} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] (k : ℕ) :
    pontryaginClass (F × G) (HermitianSum ℝ E (Trivial B G)) k = pontryaginClass F E k := by
  refine DirectSum.of_injective (β := evenH(TopCat.of B)) (2 * k) ?_
  rw [of_pontryaginClass_hermitianSum (EuclideanSpace ℂ (Fin (finrank ℝ F)))
    (EuclideanSpace ℂ (Fin (finrank ℝ G))), Finset.sum_range_succ, Finset.sum_eq_zero,
    Finset.sum_eq_zero (s := Finset.range k), smul_zero, zero_add, add_zero, Nat.sub_self,
    pontryaginClass_zero]
  · exact (congrArg (_ * ·) (TopCat.of B).one_evenSingularCohomology.symm).trans (mul_one _)
  · intro i hi
    have hi := Finset.mem_range.1 hi
    rw [chernClass_complexification_trivial_eq_zero (by omega), map_zero, mul_zero]
  · intro i hi
    have hi := Finset.mem_range.1 hi
    rw [pontryaginClass_trivial_eq_zero B G (by omega), map_zero, mul_zero]

end DirectSum

end TauCeti
