/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Bordism.Relative.Basic
public import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Geometry.Manifold.Boundary.SmoothMap
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.ModelTransport.Interior
import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Basic

/-!
# Relative bordisms from regular sublevels

`TauCeti.RelBordism.nonempty_of_sublevel`: a compact regular sublevel `{f ≤ 0}` in a manifold `N`
without boundary, whose level `f⁻¹(0)` contains two relative cycles, is a relative bordism between
them. It is the source of all relative bordisms in which a corner has to be rounded: instead of
rounding the corner, one cuts out a smooth domain near it.
-/

public section

open Function Set Topology Manifold Module
open scoped Manifold ContDiff

universe u v

namespace TauCeti

variable {n : ℕ} {X : Type v} [TopologicalSpace X] {A : Set X}

section Boundary

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless] {N : Type u}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] {f : N → ℝ}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Z]
  [IsManifold (𝓡 n) ∞ Z] {κ : Z → N}

/-- An immersion `κ` of an `n`-manifold into a level of `f`, read as a map `k` into the boundary of
the sublevel, is a local diffeomorphism. -/
private theorem isLocalDiffeomorph_boundary_of_immersion (hE : finrank ℝ E = n + 1)
    (hf : ContMDiff J 𝓘(ℝ) ∞ f) (hreg : IsRegularValue J 𝓘(ℝ) f 0) (hκ : ContMDiff (𝓡 n) J ∞ κ)
    (hκ' : ∀ z, Injective (mfderiv (𝓡 n) J κ z)) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hE
    ∀ k : Z → (𝓡∂ (n + 1)).boundary {p | f p ≤ 0}, (∀ z, ((k z : {p | f p ≤ 0}) : N) = κ z) →
      IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ k := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hE
  have := isManifold_scalarRegularSublevel hreg hE ENat.LEInfty.out hf
  have := isManifold_boundary (n := n) (k := ∞) {p | f p ≤ 0}
  intro k hkκ
  have hkκ' : Subtype.val ∘ Subtype.val ∘ k = κ := funext hkκ
  have hk : ContMDiff (𝓡 n) (𝓡 n) ∞ k := by
    refine contMDiff_iff_comp_subtypeVal_boundary.2 fun z ↦ ?_
    exact contMDiffWithinAt_univ.1 <| (contMDiffWithinAt_subtypeVal_comp_scalarRegularSublevel_iff
      hreg hE ENat.LEInfty.out hf le_rfl).1 (hkκ' ▸ hκ z).contMDiffWithinAt
  have hv : ContMDiff (𝓡 n) J ∞
      (Subtype.val ∘ Subtype.val : (𝓡∂ (n + 1)).boundary {p | f p ≤ 0} → N) :=
    (contMDiff_subtypeVal_scalarRegularSublevel hreg hE ENat.LEInfty.out hf).comp
      contMDiff_subtypeVal_boundary
  intro z
  refine isLocalDiffeomorphAt_of_injective_mfderiv hk.contMDiffOn isOpen_univ (mem_univ z)
    BoundarylessManifold.isInteriorPoint (by simp) (.of_comp (f := mfderiv (𝓡 n) J
      (Subtype.val ∘ Subtype.val : (𝓡∂ (n + 1)).boundary {p | f p ≤ 0} → N) (k z)) ?_) rfl
  rw [← ContinuousLinearMap.coe_comp, ← mfderiv_comp z (hv.mdifferentiableAt (by simp))
    (hk.mdifferentiableAt (by simp)), comp_assoc, hkκ']
  exact hκ' z

end Boundary

namespace RelBordism

variable {s t : RelBordismCycle.{u} n X A}

/-- The case of a model `J` without boundary. -/
private theorem nonempty_of_sublevel_aux {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless]
    (hE : finrank ℝ E = n + 1) {N : Type u} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold J ∞ N] [T2Space N] {f : N → ℝ} (hf : ContMDiff J 𝓘(ℝ) ∞ f)
    (hreg : IsRegularValue J 𝓘(ℝ) f 0) (hc : IsCompact {p | f p ≤ 0})
    {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Z]
    [IsManifold (𝓡 n) ∞ Z] {ι : s.M ⊕ t.M → Z}
    (hι : IsSmoothEmbedding (borderedModel n) (𝓡 n) ∞ ι) {κ : Z → N}
    (hκ : ContMDiff (𝓡 n) J ∞ κ) (hκ' : ∀ z, Injective (mfderiv (𝓡 n) J κ z))
    (hκi : Injective (κ ∘ ι)) (hU : ∀ x, ∀ᶠ z in 𝓝 (ι x), f (κ z) = 0)
    (F : C({p | f p ≤ 0}, X)) (hF : ∀ x h, F ⟨κ (ι x), h⟩ = (s.sum t).f x)
    (hA : ∀ p (h : f p = 0), p ∉ range (κ ∘ ι) → F ⟨p, h.le⟩ ∈ A) : Nonempty (RelBordism s t) := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hE
  have := isManifold_scalarRegularSublevel hreg hE ENat.LEInfty.out hf
  have hb := boundary_scalarRegularSublevel hreg hE ENat.LEInfty.out hf
  have : CompactSpace {p | f p ≤ 0} := isCompact_iff_compactSpace.1 hc
  have := isManifold_boundary (n := n) (k := ∞) {p | f p ≤ 0}
  let U : TopologicalSpace.Opens Z := ⟨interior {z | f (κ z) = 0}, isOpen_interior⟩
  have hUm (z : U) : f (κ z) = 0 := interior_subset z.property
  let k (z : U) : (𝓡∂ (n + 1)).boundary {p | f p ≤ 0} :=
    ⟨⟨κ z, (hUm z).le⟩, by rw [hb]; exact hUm z⟩
  have hUl := isLocalDiffeomorph_subtype_val (I := 𝓡 n) (n := ∞) (U := U)
  have hkl : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ k :=
    isLocalDiffeomorph_boundary_of_immersion hE hf hreg (hκ.comp contMDiff_subtypeVal) (fun z ↦ by
      rw [mfderiv_comp z (hκ.mdifferentiableAt (by simp)) ((hUl z).mdifferentiableAt (by simp)),
        ContinuousLinearMap.coe_comp]
      exact (hκ' z).comp ((hUl z).mfderivToContinuousLinearEquiv (by simp)).injective)
      k fun _ ↦ rfl
  let j (x : s.M ⊕ t.M) : U := ⟨ι x, mem_interior_iff_mem_nhds.2 (hU x)⟩
  have hjc : Continuous j := hι.isEmbedding.continuous.subtype_mk _
  have hi : IsImmersion (borderedModel n) (𝓡 n) ∞ (k ∘ j) := by
    refine isImmersion_iff_forall_isImmersionAt.2 fun x ↦ ?_
    let k' : Z → (𝓡∂ (n + 1)).boundary {p | f p ≤ 0} := extend Subtype.val k fun _ ↦ k (j x)
    have hk' : k' ∘ (Subtype.val : U → Z) = k := extend_comp Subtype.val_injective _ _
    have hl : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ k' (ι x) :=
      (hUl (j x)).comp_iff_right.1 (hk' ▸ hkl (j x))
    rw [show k ∘ j = k' ∘ ι from funext fun y ↦ (congrFun hk' (j y)).symm]
    exact isImmersionAt_isLocalDiffeomorphAt_comp hl (hι.isImmersion.isImmersionAt x)
  have hii : Injective (k ∘ j) := fun x y h ↦ hκi (congrArg (fun z ↦ z.val.val) h)
  exact ⟨{
    W := {p | f p ≤ 0}, F := F, incl := k ∘ j
    isSmoothEmbedding_incl := ⟨hi,
      ((hkl.contMDiff.continuous.comp hjc).isClosedEmbedding hii).isEmbedding⟩
    F_inl x := hF (.inl x) _
    F_inr x := hF (.inr x) _
    F_mem z hz := hA z.val.val (hb.subset z.property)
      fun ⟨x, hx⟩ ↦ hz ⟨x, Subtype.ext (Subtype.ext hx)⟩ }⟩

/-- **A regular sublevel is a relative bordism.** Let `N` be a Hausdorff manifold of dimension
`n + 1` without boundary, `f : N → ℝ` a smooth function with regular value `0` and with `{f ≤ 0}`
compact, and `F : {f ≤ 0} → X` a continuous map. Suppose that `s.M ⊕ t.M` is embedded in the level
`f⁻¹(0)`, compatibly with the maps to `X`, and that the rest of the level goes to `A`. Then `s` and
`t` are bordant. The embedding is given as a smooth embedding `ι` in an `n`-manifold `Z` without
boundary and an immersion `κ` of `Z`, which maps to the level near the image of `ι`. -/
theorem nonempty_of_sublevel {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    (hE : finrank ℝ E = n + 1) {N : Type u} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold J ∞ N] [BoundarylessManifold J N] [T2Space N] {f : N → ℝ}
    (hf : ContMDiff J 𝓘(ℝ) ∞ f)
    (hreg : IsRegularValue J 𝓘(ℝ) f 0) (hc : IsCompact {p | f p ≤ 0})
    {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Z]
    [IsManifold (𝓡 n) ∞ Z] {ι : s.M ⊕ t.M → Z}
    (hι : IsSmoothEmbedding (borderedModel n) (𝓡 n) ∞ ι) {κ : Z → N}
    (hκ : ContMDiff (𝓡 n) J ∞ κ) (hκ' : ∀ z, Injective (mfderiv (𝓡 n) J κ z))
    (hκi : Injective (κ ∘ ι)) (hU : ∀ x, ∀ᶠ z in 𝓝 (ι x), f (κ z) = 0)
    (F : C({p | f p ≤ 0}, X)) (hF : ∀ x h, F ⟨κ (ι x), h⟩ = (s.sum t).f x)
    (hA : ∀ p (h : f p = 0), p ∉ range (κ ∘ ι) → F ⟨p, h.le⟩ ∈ A) : Nonempty (RelBordism s t) := by
  let := BoundarylessModel.interiorChartedSpace J (M := N)
  have : IsManifold 𝓘(ℝ, E) ∞ (BoundarylessModel J N) := inferInstance
  let Φ := BoundarylessModel.interiorDiffeomorph J (M := N) ∞
  have : T2Space (BoundarylessModel J N) := Φ.toHomeomorph.symm.isEmbedding.t2Space
  have hΦ (p) : Φ.symm (Φ p) = p := Φ.symm_apply_apply p
  refine nonempty_of_sublevel_aux (J := 𝓘(ℝ, E)) hE (f := f ∘ Φ.symm) (hf.comp Φ.symm.contMDiff)
    (isRegularValue_iff.2 fun p hp ↦
      (Φ.symm.isRegularPoint_comp_iff (by simp)).2 (hreg.isRegularPoint hp)) ?_ hι (κ := Φ ∘ κ)
    (Φ.contMDiff.comp hκ) (fun z ↦ ?_)
    (Φ.injective.comp hκi) (fun x ↦ ?_)
    (F.comp ⟨_, Φ.symm.continuous.restrictPreimage (s := {p | f p ≤ 0})⟩) (fun x h ↦ ?_)
    fun p hp h ↦ hA (Φ.symm p) hp fun ⟨x, hx⟩ ↦ h ⟨x, ?_⟩
  · exact Φ.symm.toHomeomorph.isClosedEmbedding.isCompact_preimage hc
  · rw [mfderiv_comp z (Φ.mdifferentiable (by simp) _) (hκ.mdifferentiableAt (by simp)),
      ContinuousLinearMap.coe_comp, ← Φ.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (Φ.mfderivToContinuousLinearEquiv (by simp) _).injective.comp (hκ' z)
  · filter_upwards [hU x] with z hz
    exact (congrArg f (hΦ _)).trans hz
  · exact (congrArg F (Subtype.ext (hΦ _))).trans (hF x ((congrArg f (hΦ _)).symm.trans_le h))
  · exact (congrArg Φ hx).trans (Φ.apply_symm_apply p)

end RelBordism

end TauCeti
