/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Riemannian.DirectSum
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
public import TauCeti.Topology.VectorBundle.Thom.Space
import TauCeti.Topology.VectorBundle.Smul

/-!
# The Thom space does not depend on the fibre norm

Let `E` and `E'` be vector bundles of finite rank over the same base, real or complex, each with a
continuous fibre norm. An isomorphism `e : E ≅ E'` of vector bundles need not preserve the norms, so
it need not map unit discs to unit discs. Rescaling it along rays,

  `v ↦ (‖v‖ / ‖e v‖) • e v`,

gives a homeomorphism of total spaces which preserves the norm
(`TauCeti.normPreservingHomeomorph`), and hence a pointed homeomorphism `Th(E) ≃ₜ Th(E')`
(`TauCeti.thomSpaceCongrOfLinearEquiv`). For the identity of a bundle with two continuous fibre
norms this says that the Thom space is independent of the norm. For instance the maximum norm on a
direct sum, which is the one of Mathlib's fibrewise product, and the Euclidean one, which is the one
of `TauCeti.HermitianSum`, give homeomorphic Thom spaces
(`TauCeti.thomSpaceProdHomeomorphHermitianSum`). There is no condition on the base.

The rescaled map is continuous on the zero section by the criterion
`TauCeti.continuousAt_totalSpace_of_tendsto_norm`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press, 1974, §18.
-/

public section

noncomputable section

open Bundle Filter Set Topology

universe u

namespace TauCeti

section Fiber

variable {𝕜 V W : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- The linear bijection `φ`, rescaled along rays to preserve the norm. -/
private def rescaleFiber (φ : V ≃ₗ[𝕜] W) (v : V) : W :=
  ((‖v‖ / ‖φ v‖ : ℝ) : 𝕜) • φ v

private theorem norm_rescaleFiber (φ : V ≃ₗ[𝕜] W) (v : V) : ‖rescaleFiber φ v‖ = ‖v‖ := by
  by_cases hv : v = 0
  · simp [rescaleFiber, hv]
  · have : ‖φ v‖ ≠ 0 := by simpa using hv
    rw [rescaleFiber, norm_smul, RCLike.norm_ofReal, abs_div, abs_norm, abs_norm,
      div_mul_cancel₀ _ this]

private theorem rescaleFiber_symm_rescaleFiber (φ : V ≃ₗ[𝕜] W) (v : V) :
    rescaleFiber φ.symm (rescaleFiber φ v) = v := by
  by_cases hv : v = 0
  · simp [rescaleFiber, hv]
  · have h : ‖v‖ ≠ 0 := by simpa using hv
    have h' : ‖φ v‖ ≠ 0 := by simpa using hv
    have hsymm : φ.symm (rescaleFiber φ v) = ((‖v‖ / ‖φ v‖ : ℝ) : 𝕜) • v := by
      rw [rescaleFiber, map_smul, φ.symm_apply_apply]
    rw [rescaleFiber, norm_rescaleFiber, hsymm, smul_smul, ← RCLike.ofReal_mul, norm_smul,
      RCLike.norm_ofReal, abs_div, abs_norm, abs_norm]
    have : ‖v‖ / (‖v‖ / ‖φ v‖ * ‖v‖) * (‖v‖ / ‖φ v‖) = 1 := by field_simp
    rw [this, RCLike.ofReal_one, one_smul]

end Fiber

section Rescale

variable {𝕜 : Type*} [RCLike 𝕜] {B : Type*} [TopologicalSpace B]
  {F : Type*} {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace 𝕜 (E b)] [ContinuousFiberNorm F E]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [FiniteDimensional 𝕜 F']
  {E' : B → Type*} [TopologicalSpace (TotalSpace F' E')]
  [∀ b, NormedAddCommGroup (E' b)] [∀ b, NormedSpace 𝕜 (E' b)] [FiberBundle F' E']
  [VectorBundle 𝕜 F' E'] [ContinuousFiberNorm F' E']

private theorem continuous_rescaleFiber (e : ∀ b, E b ≃ₗ[𝕜] E' b)
    (hproj : Continuous (TotalSpace.proj : TotalSpace F E → B))
    (he : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, e v.proj v.snd⟩ : TotalSpace F' E')) :
    Continuous fun v : TotalSpace F E ↦
      (⟨v.proj, rescaleFiber (e v.proj) v.snd⟩ : TotalSpace F' E') := by
  have hn : Continuous fun v : TotalSpace F E ↦ ‖v.snd‖ := ContinuousFiberNorm.continuous_norm
  have hn' : Continuous fun v : TotalSpace F E ↦ ‖e v.proj v.snd‖ :=
    (ContinuousFiberNorm.continuous_norm (F := F') (E := E')).comp he
  refine continuous_iff_continuousAt.2 fun v ↦ ?_
  by_cases hv : v.snd = 0
  · refine continuousAt_totalSpace_of_tendsto_norm 𝕜 hproj.continuousAt
      (norm_eq_zero.1 ((norm_rescaleFiber _ _).trans (norm_eq_zero.2 hv))) ?_
    simp only [norm_rescaleFiber]
    simpa [hv] using hn.tendsto v
  · have hv' : ‖e v.proj v.snd‖ ≠ 0 := by simpa using hv
    exact (VectorBundle.continuous_smul 𝕜 F' E').continuousAt.comp
      (f := fun w : TotalSpace F E ↦ (((‖w.snd‖ / ‖e w.proj w.snd‖ : ℝ) : 𝕜),
        (⟨w.proj, e w.proj w.snd⟩ : TotalSpace F' E')))
      ((RCLike.continuous_ofReal.continuousAt.comp
        (hn.continuousAt.div hn'.continuousAt hv')).prodMk he.continuousAt)

end Rescale

section Homeomorph

variable {𝕜 : Type*} [RCLike 𝕜] {B : Type u} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {E : B → Type u} [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
  [∀ b, NormedSpace 𝕜 (E b)] [FiberBundle F E] [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [FiniteDimensional 𝕜 F']
  {E' : B → Type u} [TopologicalSpace (TotalSpace F' E')] [∀ b, NormedAddCommGroup (E' b)]
  [∀ b, NormedSpace 𝕜 (E' b)] [FiberBundle F' E'] [VectorBundle 𝕜 F' E']
  [ContinuousFiberNorm F' E'] (e : ∀ b, E b ≃ₗ[𝕜] E' b)
  (he : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, e v.proj v.snd⟩ : TotalSpace F' E'))
  (he' : Continuous fun v : TotalSpace F' E' ↦
    (⟨v.proj, (e v.proj).symm v.snd⟩ : TotalSpace F E))

/-- An isomorphism `e` of vector bundles of finite rank with continuous fibre norms, rescaled along
rays to `v ↦ (‖v‖ / ‖e v‖) • e v`, is a homeomorphism of the total spaces. It preserves the norm
(`TauCeti.norm_normPreservingHomeomorph`), but it is not linear on the fibres in general. -/
def normPreservingHomeomorph : TotalSpace F E ≃ₜ TotalSpace F' E' where
  toFun v := ⟨v.proj, rescaleFiber (e v.proj) v.snd⟩
  invFun v := ⟨v.proj, rescaleFiber (e v.proj).symm v.snd⟩
  left_inv v := congrArg (TotalSpace.mk v.proj) (rescaleFiber_symm_rescaleFiber (e v.proj) v.snd)
  right_inv v :=
    congrArg (TotalSpace.mk v.proj) (rescaleFiber_symm_rescaleFiber (e v.proj).symm v.snd)
  continuous_toFun := continuous_rescaleFiber e (FiberBundle.continuous_proj F E) he
  continuous_invFun := continuous_rescaleFiber (fun b ↦ (e b).symm)
    (FiberBundle.continuous_proj F' E') he'

theorem normPreservingHomeomorph_apply (v : TotalSpace F E) :
    normPreservingHomeomorph e he he' v =
      ⟨v.proj, ((‖v.snd‖ / ‖e v.proj v.snd‖ : ℝ) : 𝕜) • e v.proj v.snd⟩ :=
  (rfl)

@[simp]
theorem norm_normPreservingHomeomorph (v : TotalSpace F E) :
    ‖(normPreservingHomeomorph e he he' v).snd‖ = ‖v.snd‖ :=
  norm_rescaleFiber _ _

@[simp]
theorem normPreservingHomeomorph_symm :
    (normPreservingHomeomorph e he he').symm =
      normPreservingHomeomorph (fun b ↦ (e b).symm) he' he :=
  (rfl)

/-- **Isomorphic vector bundles have homeomorphic Thom spaces**, for vector bundles of finite rank
with continuous fibre norms over the same base, whether or not the isomorphism preserves the norms.
In particular the Thom space does not depend on the norm. The class of `v` corresponds to the class
of `(‖v‖ / ‖e v‖) • e v`. -/
def thomSpaceCongrOfLinearEquiv : thomSpace F E ≃ₜ thomSpace F' E' :=
  thomSpaceCongr (normPreservingHomeomorph e he he') (norm_normPreservingHomeomorph e he he')

@[simp]
theorem thomSpaceCongrOfLinearEquiv_thomSpaceπ (v : discBundle F E) :
    thomSpaceCongrOfLinearEquiv e he he' (thomSpaceπ F E v) =
      thomSpaceπ F' E' ⟨normPreservingHomeomorph e he he' v, mem_discBundle.2
        ((norm_normPreservingHomeomorph e he he' v).trans_le (mem_discBundle.1 v.property))⟩ :=
  thomSpaceCongr_thomSpaceπ _ _ v

@[simp]
theorem thomSpaceCongrOfLinearEquiv_basepoint :
    thomSpaceCongrOfLinearEquiv e he he' (thomSpaceBasepoint F E) = thomSpaceBasepoint F' E' :=
  thomSpaceCongr_basepoint _ _

end Homeomorph

section DirectSum

variable (𝕜 : Type*) [RCLike 𝕜] {B : Type u} [TopologicalSpace B]
  (F₁ : Type*) [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
  (E₁ : B → Type u) [TopologicalSpace (TotalSpace F₁ E₁)] [∀ b, NormedAddCommGroup (E₁ b)]
  [∀ b, InnerProductSpace 𝕜 (E₁ b)] [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  [ContinuousFiberNorm F₁ E₁]
  (F₂ : Type*) [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂]
  (E₂ : B → Type u) [TopologicalSpace (TotalSpace F₂ E₂)] [∀ b, NormedAddCommGroup (E₂ b)]
  [∀ b, InnerProductSpace 𝕜 (E₂ b)] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  [ContinuousFiberNorm F₂ E₂]

/-- The Thom spaces of the direct sum of two bundles with the maximum norm and with the orthogonal
sum of the inner products on the fibres are homeomorphic. -/
def thomSpaceProdHomeomorphHermitianSum :
    thomSpace (F₁ × F₂) (E₁ ×ᵇ E₂) ≃ₜ thomSpace (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) :=
  thomSpaceCongrOfLinearEquiv (fun b ↦ (HermitianSum.toProd (𝕜 := 𝕜) b).symm)
    -- Both total spaces have the same points and the same topology.
    (continuous_id (X := TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂)))
    (continuous_id (X := TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂)))

/-- The homeomorphism `TauCeti.thomSpaceProdHomeomorphHermitianSum` is the one induced by the
identity of the fibres `E₁ b × E₂ b`, so its values are given by
`TauCeti.thomSpaceCongrOfLinearEquiv_thomSpaceπ`. -/
theorem thomSpaceProdHomeomorphHermitianSum_def :
    thomSpaceProdHomeomorphHermitianSum 𝕜 F₁ E₁ F₂ E₂ =
      thomSpaceCongrOfLinearEquiv (fun b ↦ (HermitianSum.toProd (𝕜 := 𝕜) b).symm)
        (continuous_id (X := TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂)))
        (continuous_id (X := TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂))) :=
  (rfl)

@[simp]
theorem thomSpaceProdHomeomorphHermitianSum_basepoint :
    thomSpaceProdHomeomorphHermitianSum 𝕜 F₁ E₁ F₂ E₂ (thomSpaceBasepoint _ _) =
      thomSpaceBasepoint _ _ :=
  thomSpaceCongrOfLinearEquiv_basepoint _ _ _

end DirectSum

end TauCeti
