/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Geometry.Diffeomorphism.Open
public import TauCeti.Geometry.Diffeomorphism.Topology
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Curry
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Opens
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.SmoothEvaluation
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Smoothing
public import TauCeti.Geometry.Manifold.Diffeomorph.Regularity
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Euclidean
import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions
import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.Homotopy.Affine
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Smooth approximation of families of diffeomorphisms

On compact boundaryless manifolds, a continuous family of smooth diffeomorphisms is homotopic
through diffeomorphisms to a jointly smooth family. The proof uses a finite-atlas `C¹` norm,
smooth evaluation on that Banach space, and density of smooth maps. A tubular retraction keeps
the affine homotopy close to the original family, and openness of the diffeomorphisms in the
`C¹` weak Whitney topology keeps every intermediate slice a diffeomorphism.

## Main results

* `Diffeomorph.exists_homotopy_ofSmoothFamily`: every continuous family has a jointly smooth
  representative in its homotopy class, with all intermediate slices diffeomorphisms.

## References

* M. Hirsch, *Differential Topology*, GTM 33, Chapter 2, §§1–2.
-/

public section

noncomputable section

open Set Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney

namespace Diffeomorph

variable {E H E' H' M P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' ∞ P] [T2Space P] [CompactSpace P]

omit [T2Space M] [CompactSpace M] in
private theorem exists_smooth_diffeomorph_coe_eq_of_mem_range_one {g : C^∞⟮I, M; I, M⟯}
    (hg : (⟨g, g.contMDiff.of_le (by simp)⟩ : C^(1 : ℕ)⟮I, M; I, M⟯) ∈
      range (toContMDiffMap : (M ≃ₘ^(1 : ℕ)⟮I, I⟯ M) → C^(1 : ℕ)⟮I, M; I, M⟯)) :
    g ∈ range (toContMDiffMap : (M ≃ₘ^∞⟮I, I⟯ M) → C^∞⟮I, M; I, M⟯) := by
  obtain ⟨h, hh⟩ := hg
  have hfg : (h : M → M) = g := congrArg DFunLike.coe hh
  have hbij : Function.Bijective g := hfg ▸ h.bijective
  have hloc : IsLocalDiffeomorph I I ∞ g := fun x ↦ by
    refine (TauCeti.isLocalDiffeomorphAt_iff_exists_mfderiv_eq g.contMDiff.contMDiffOn
      isOpen_univ (mem_univ x) BoundarylessManifold.isInteriorPoint (by simp)).2 ?_
    rw [← hfg]
    exact ⟨(h.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  refine ⟨hloc.diffeomorphOfBijective hbij, ContMDiffMap.ext fun x ↦ ?_⟩
  exact congrFun (hloc.coe_diffeomorphOfBijective hbij) x

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private noncomputable def retractDiffeomorphNeighborhood (U : Opens V)
    (R : C^(1 : ℕ)⟮𝓘(ℝ, V), U; I, M⟯) (d : C^(1 : ℕ)⟮I, M; I, M⟯) :
    Set C^(1 : ℕ)⟮I, M; 𝓘(ℝ, V), V⟯ :=
  {f | ∀ x, f x ∈ U} ∩ (R.compOpens d) ⁻¹'
    range (toContMDiffMap : (M ≃ₘ^(1 : ℕ)⟮I, I⟯ M) → C^(1 : ℕ)⟮I, M; I, M⟯)

omit [FiniteDimensional ℝ V] in
private theorem isOpen_retractDiffeomorphNeighborhood (U : Opens V)
    (R : C^(1 : ℕ)⟮𝓘(ℝ, V), U; I, M⟯) (d : C^(1 : ℕ)⟮I, M; I, M⟯) :
    IsOpen (retractDiffeomorphNeighborhood (I := I) U R d) :=
  (R.continuousOn_compOpens_manifoldWeakWhitney d).isOpen_inter_preimage
    (ContMDiffMap.isOpen_setOf_forall_mem U) (isOpen_range_toContMDiffMap (by simp))

omit [T2Space P] [FiniteDimensional ℝ V] in
private theorem exists_thickening_affine_mem_retractDiffeomorphNeighborhood
    {ι : Type*} [Fintype ι] {c : ι → M}
    {K : ∀ i, Compacts (extChartAt I (c i)).target}
    (hK : ∀ y : M, ∃ i, ∃ hy : y ∈ (extChartAt I (c i)).source,
      (⟨extChartAt I (c i) y, (extChartAt I (c i)).map_source hy⟩ :
        (extChartAt I (c i)).target) ∈ interior (K i : Set (extChartAt I (c i)).target))
    (U : Opens V) (R : C^(1 : ℕ)⟮𝓘(ℝ, V), U; I, M⟯) (d : C^(1 : ℕ)⟮I, M; I, M⟯)
    (F : C(P, C^(1 : ℕ)⟮I, M; 𝓘(ℝ, V), V⟯))
    (hF : ∀ p, F p ∈ retractDiffeomorphNeighborhood (I := I) U R d) :
    ∃ ε > 0, ∀ p a, ContMDiffMap.finiteAtlasSeminorm c K 1 le_rfl (a - F p) < ε →
      ∀ t : unitInterval,
        F p + (t : ℝ) • (a - F p) ∈ retractDiffeomorphNeighborhood (I := I) U R d := by
  let hN : NormedAddCommGroup C^(1 : ℕ)⟮I, M; 𝓘(ℝ, V), V⟯ :=
    ContMDiffMap.finiteAtlasNormedAddCommGroup 1 hK
  let hS : SeminormedAddCommGroup C^(1 : ℕ)⟮I, M; 𝓘(ℝ, V), V⟯ :=
    hN.toSeminormedAddCommGroup
  let hn : @NormedSpace ℝ C^(1 : ℕ)⟮I, M; 𝓘(ℝ, V), V⟯ _ hS :=
    ContMDiffMap.finiteAtlasNormedSpace (F := V) 1 hK
  have ht : hS.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace =
      ContMDiffMap.manifoldWeakWhitneyTopology := by
    change (ContMDiffMap.finiteAtlasNormedAddCommGroup (F := V)
      1 hK).toUniformSpace.toTopologicalSpace = _
    rfl
  obtain ⟨ε, hε, hsub⟩ := (isCompact_range F.continuous).exists_thickening_subset_open
    (ht ▸ isOpen_retractDiffeomorphNeighborhood U R d) (range_subset_iff.2 hF)
  refine ⟨ε, hε, fun p a ha t ↦ hsub ?_⟩
  refine mem_thickening_iff.2 ⟨F p, mem_range_self p, ?_⟩
  have ha' : dist a (F p) < ε := by
    rw [dist_eq_norm]
    change ContMDiffMap.finiteAtlasSeminorm c K 1 le_rfl (a - F p) < ε
    exact ha
  have ht : (t : ℝ) * dist a (F p) < ε :=
    (mul_le_of_le_one_left dist_nonneg t.property.2).trans_lt ha'
  have heq : F p + (t : ℝ) • (a - F p) - F p = (t : ℝ) • (a - F p) := by abel
  calc
    dist (F p + (t : ℝ) • (a - F p)) (F p) = (t : ℝ) * dist a (F p) := by
      simp only [dist_eq_norm]
      exact (congrArg norm heq).trans (by
        rw [norm_smul, Real.norm_of_nonneg t.property.1])
    _ < ε := ht

private theorem exists_smooth_curry_mem_ball
    {ι : Type*} [Fintype ι] {c : ι → M}
    {K : ∀ i, Compacts (extChartAt I (c i)).target}
    (F : C(P, C^(1 : ℕ)⟮I, M; 𝓘(ℝ, V), V⟯)) {ε : ℝ}
    (G : C^(1 : ℕ)⟮I'.prod I, P × M; 𝓘(ℝ, V), V⟯)
    (hG : ∀ p, ContMDiffMap.finiteAtlasSeminorm c K 1 le_rfl
      (ContMDiffMap.manifoldWeakWhitneyCurry G p - F p) < ε) :
    ∃ H : C^(1 : ℕ)⟮I'.prod I, P × M; 𝓘(ℝ, V), V⟯,
      ContMDiff (I'.prod I) 𝓘(ℝ, V) ∞ H ∧ ∀ p,
        ContMDiffMap.finiteAtlasSeminorm c K 1 le_rfl
          (ContMDiffMap.manifoldWeakWhitneyCurry H p - F p) < ε := by
  let O := (ContMDiffMap.manifoldWeakWhitneyCurry :
      C^(1 : ℕ)⟮I'.prod I, P × M; 𝓘(ℝ, V), V⟯ → C(P, C^(1 : ℕ)⟮I, M; 𝓘(ℝ, V), V⟯)) ⁻¹'
    {G : C(P, C^(1 : ℕ)⟮I, M; 𝓘(ℝ, V), V⟯) | ∀ p,
      ContMDiffMap.finiteAtlasSeminorm c K 1 le_rfl (G p - F p) < ε}
  have hO : IsOpen O := by
    have hopen : IsOpen {A : C(P, C^(1 : ℕ)⟮I, M; 𝓘(ℝ, V), V⟯) | ∀ p,
        ContMDiffMap.finiteAtlasSeminorm c K 1 le_rfl (A p) < ε} := by
      simpa only [Set.mem_ofPred_eq, range_subset_iff, Nat.cast_one] using
        ContinuousMap.isOpen_setOfPred_range_subset
          (isOpen_lt (ContMDiffMap.continuous_finiteAtlasSeminorm c K 1 le_rfl) continuous_const)
    have hsub : Continuous (fun A : C(P, C^(1 : ℕ)⟮I, M; 𝓘(ℝ, V), V⟯) => A - F) :=
      continuous_id.sub continuous_const
    exact (hopen.preimage hsub).preimage ContMDiffMap.continuous_manifoldWeakWhitneyCurry
  have hGO : G ∈ O := hG
  obtain ⟨H, hH, hHO⟩ := (ContMDiffMap.dense_setOf_contMDiff (N := 1)).exists_mem_open hO ⟨G, hGO⟩
  exact ⟨H, hH, hHO⟩


omit [I'.Boundaryless] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ V] in
private theorem exists_contMDiffOne_approx
    {ι : Type*} [Fintype ι] {c : ι → M}
    {K : ∀ i, Compacts (extChartAt I (c i)).target}
    (hK : ∀ y : M, ∃ i, ∃ hy : y ∈ (extChartAt I (c i)).source,
      (⟨extChartAt I (c i) y, (extChartAt I (c i)).map_source hy⟩ :
        (extChartAt I (c i)).target) ∈ interior (K i : Set (extChartAt I (c i)).target))
    (F : C(P, C^(1 : ℕ)⟮I, M; 𝓘(ℝ, V), V⟯)) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : C^(1 : ℕ)⟮I'.prod I, P × M; 𝓘(ℝ, V), V⟯, ∀ p,
      ContMDiffMap.finiteAtlasSeminorm c K 1 le_rfl
        (ContMDiffMap.manifoldWeakWhitneyCurry G p - F p) < ε := by
  let hN : NormedAddCommGroup C^(1 : ℕ)⟮I, M; 𝓘(ℝ, V), V⟯ :=
    ContMDiffMap.finiteAtlasNormedAddCommGroup 1 hK
  let hS : SeminormedAddCommGroup C^(1 : ℕ)⟮I, M; 𝓘(ℝ, V), V⟯ :=
    hN.toSeminormedAddCommGroup
  let hn : @NormedSpace ℝ C^(1 : ℕ)⟮I, M; 𝓘(ℝ, V), V⟯ _ hS :=
    ContMDiffMap.finiteAtlasNormedSpace (F := V) 1 hK
  obtain ⟨G, hG, -, -⟩ := F.continuous.exists_contMDiff_approx_and_eqOn I' ⊤
    (ε := fun _ ↦ ε) continuous_const (fun _ ↦ hε) isClosed_empty (by simp) contMDiffOn_empty
  let G' : C^(1 : ℕ)⟮I'.prod I, P × M; 𝓘(ℝ, V), V⟯ :=
    ⟨fun z ↦ G z.1 z.2, (ContMDiffMap.contMDiff_eval_finiteAtlas 1 hK).comp
      (((G.contMDiff.of_le (WithTop.coe_le_coe.2 le_top)).comp contMDiff_fst).prodMk contMDiff_snd)⟩
  refine ⟨G', fun p ↦ ?_⟩
  have hp := hG p
  rw [dist_eq_norm] at hp
  change ContMDiffMap.finiteAtlasSeminorm c K 1 le_rfl (G p - F p) < ε at hp
  have heq : ContMDiffMap.manifoldWeakWhitneyCurry G' p = G p := by
    apply ContMDiffMap.ext
    intro x
    rw [ContMDiffMap.manifoldWeakWhitneyCurry_apply]
    rfl
  rw [heq]
  exact hp


private theorem exists_smooth_approx
    {ι : Type*} [Fintype ι] {c : ι → M}
    {K : ∀ i, Compacts (extChartAt I (c i)).target}
    (hK : ∀ y : M, ∃ i, ∃ hy : y ∈ (extChartAt I (c i)).source,
      (⟨extChartAt I (c i) y, (extChartAt I (c i)).map_source hy⟩ :
        (extChartAt I (c i)).target) ∈ interior (K i : Set (extChartAt I (c i)).target))
    (F : C(P, C^(1 : ℕ)⟮I, M; 𝓘(ℝ, V), V⟯)) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : C^(1 : ℕ)⟮I'.prod I, P × M; 𝓘(ℝ, V), V⟯,
      ContMDiff (I'.prod I) 𝓘(ℝ, V) ∞ H ∧ ∀ p,
        ContMDiffMap.finiteAtlasSeminorm c K 1 le_rfl
          (ContMDiffMap.manifoldWeakWhitneyCurry H p - F p) < ε := by
  obtain ⟨G, hG⟩ := exists_contMDiffOne_approx (I' := I') hK F hε
  exact exists_smooth_curry_mem_ball (I' := I') F G hG



private noncomputable def retractAffineHomotopy (U : Opens V)
    (R : C^∞⟮𝓘(ℝ, V), U; I, M⟯)
    (F S : C(P, C^∞⟮I, M; 𝓘(ℝ, V), V⟯))
    (hAW : ∀ z x, ((ContinuousMap.Homotopy.affine F S).toContinuousMap z) x ∈ U) :
    C(unitInterval × P, C^∞⟮I, M; I, M⟯) :=
  let A := (ContinuousMap.Homotopy.affine F S).toContinuousMap
  ⟨fun z ↦ R.comp ((A z).codRestrictOpens U (hAW z)),
    (ContMDiffMap.continuous_comp_codRestrictOpens_manifoldWeakWhitney I M U R).comp
      (A.continuous.subtype_mk hAW)⟩

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [T2Space P] [CompactSpace P]
  [FiniteDimensional ℝ V] in
private theorem retractAffineHomotopy_apply (U : Opens V)
    (R : C^∞⟮𝓘(ℝ, V), U; I, M⟯)
    (F S : C(P, C^∞⟮I, M; 𝓘(ℝ, V), V⟯))
    (hAW : ∀ z x, ((ContinuousMap.Homotopy.affine F S).toContinuousMap z) x ∈ U)
    (z : unitInterval × P) (x : M) :
    retractAffineHomotopy U R F S hAW z x =
      R ⟨(ContinuousMap.Homotopy.affine F S).toContinuousMap z x, hAW z x⟩ := by
  change R.comp (((ContinuousMap.Homotopy.affine F S).toContinuousMap z).codRestrictOpens U
    (hAW z)) x = _
  rw [ContMDiffMap.comp_apply]
  exact congrArg R (Subtype.ext (ContMDiffMap.coe_codRestrictOpens_apply
    ((ContinuousMap.Homotopy.affine F S).toContinuousMap z) U (hAW z) x))

omit [T2Space M] [CompactSpace M] [T2Space P] [CompactSpace P] [FiniteDimensional ℝ V] in
private theorem retractAffineHomotopy_mem_range (U : Opens V)
    (R : C^∞⟮𝓘(ℝ, V), U; I, M⟯)
    (F S : C(P, C^∞⟮I, M; 𝓘(ℝ, V), V⟯))
    (hAW : ∀ z x, ((ContinuousMap.Homotopy.affine F S).toContinuousMap z) x ∈ U)
    (R₁ : C^(1 : ℕ)⟮𝓘(ℝ, V), U; I, M⟯) (d : C^(1 : ℕ)⟮I, M; I, M⟯)
    (F₁ S₁ : C(P, C^(1 : ℕ)⟮I, M; 𝓘(ℝ, V), V⟯))
    (hA : ∀ z x, ((ContinuousMap.Homotopy.affine F S).toContinuousMap z) x =
      ((ContinuousMap.Homotopy.affine F₁ S₁).toContinuousMap z) x)
    (hR : ∀ y, R y = R₁ y)
    (hmem : ∀ z, ((ContinuousMap.Homotopy.affine F₁ S₁).toContinuousMap z) ∈
      retractDiffeomorphNeighborhood (I := I) U R₁ d) (z : unitInterval × P) :
    retractAffineHomotopy U R F S hAW z ∈
      range (toContMDiffMap : (M ≃ₘ^∞⟮I, I⟯ M) → C^∞⟮I, M; I, M⟯) := by
  apply exists_smooth_diffeomorph_coe_eq_of_mem_range_one
  have hW : ∀ x, ((ContinuousMap.Homotopy.affine F₁ S₁).toContinuousMap z) x ∈ U := (hmem z).1
  have hm := (hmem z).2
  have heq : (⟨⇑(retractAffineHomotopy U R F S hAW z),
      (retractAffineHomotopy U R F S hAW z).contMDiff.of_le (by simp)⟩ :
      C^(1 : ℕ)⟮I, M; I, M⟯) =
      R₁.compOpens d ((ContinuousMap.Homotopy.affine F₁ S₁).toContinuousMap z) := by
    apply ContMDiffMap.ext
    intro x
    change retractAffineHomotopy U R F S hAW z x = _
    rw [retractAffineHomotopy_apply, ContMDiffMap.compOpens_apply R₁ d hW]
    rw [show (⟨((ContinuousMap.Homotopy.affine F S).toContinuousMap z) x, hAW z x⟩ : U) =
      ⟨((ContinuousMap.Homotopy.affine F₁ S₁).toContinuousMap z) x, hW x⟩ from
      Subtype.ext (hA z x), hR]
  rw [heq]
  exact hm


omit [I.Boundaryless] [T2Space M] [T2Space P] [CompactSpace P] [FiniteDimensional ℝ V] in
private theorem retractAffineHomotopy_zero (f : C(P, M ≃ₘ^∞⟮I, I⟯ M))
    (U : Opens V) (R : C^∞⟮𝓘(ℝ, V), U; I, M⟯)
    (F S : C(P, C^∞⟮I, M; 𝓘(ℝ, V), V⟯))
    (hAW : ∀ z x, ((ContinuousMap.Homotopy.affine F S).toContinuousMap z) x ∈ U)
    (hF : ∀ p x, R ⟨(ContinuousMap.Homotopy.affine F S).toContinuousMap (0, p) x,
      hAW (0, p) x⟩ = f p x) (p : P) :
    retractAffineHomotopy U R F S hAW (0, p) = (f p).toContMDiffMap := by
  apply ContMDiffMap.ext
  intro x
  rw [retractAffineHomotopy_apply]
  simpa using hF p x

omit [FiniteDimensional ℝ E'] [I.Boundaryless] [I'.Boundaryless] [T2Space M] [CompactSpace M]
  [IsManifold I' ∞ P] [T2Space P] [CompactSpace P] [FiniteDimensional ℝ V] in
private theorem contMDiff_retractAffineHomotopy_one (U : Opens V)
    (R : C^∞⟮𝓘(ℝ, V), U; I, M⟯)
    (F S : C(P, C^∞⟮I, M; 𝓘(ℝ, V), V⟯))
    (hAW : ∀ z x, ((ContinuousMap.Homotopy.affine F S).toContinuousMap z) x ∈ U)
    (hS : ContMDiff (I'.prod I) 𝓘(ℝ, V) ∞ fun z : P × M ↦ S z.1 z.2) :
    ContMDiff (I'.prod I) I ∞ fun z : P × M ↦ retractAffineHomotopy U R F S hAW (1, z.1) z.2 := by
  let A := (ContinuousMap.Homotopy.affine F S).toContinuousMap
  have hA : ContMDiff (I'.prod I) 𝓘(ℝ, V) ∞ fun z : P × M ↦ A (1, z.1) z.2 := by
    apply hS.congr
    intro z
    simp [A]
  have hsub : ContMDiff (I'.prod I) 𝓘(ℝ, V) ∞
      fun z : P × M ↦ (⟨A (1, z.1) z.2, hAW (1, z.1) z.2⟩ : U) :=
    (ContMDiff.subtypeVal_comp_iff U _).mp hA
  apply (R.contMDiff.comp hsub).congr
  intro z
  rw [retractAffineHomotopy_apply]
  rfl


private noncomputable def embeddedFamily (e : TauCeti.SmoothEmbedding I 𝓘(ℝ, V) ∞ M V)
    (f : C(P, M ≃ₘ^∞⟮I, I⟯ M)) : C(P, C^∞⟮I, M; 𝓘(ℝ, V), V⟯) :=
  let e' : C^∞⟮I, M; 𝓘(ℝ, V), V⟯ := ⟨e, e.contMDiff⟩
  let post : C(C^∞⟮I, M; I, M⟯, C^∞⟮I, M; 𝓘(ℝ, V), V⟯) :=
    ⟨fun h ↦ e'.comp h, ContMDiffMap.continuous_postcomp_manifoldWeakWhitney e'⟩
  let base : C(P, C^∞⟮I, M; I, M⟯) :=
    ⟨fun p ↦ (f p).toContMDiffMap, continuous_toContMDiffMap.comp f.continuous⟩
  post.comp base

private noncomputable def embeddedFamilyOne (e : TauCeti.SmoothEmbedding I 𝓘(ℝ, V) ∞ M V)
    (f : C(P, M ≃ₘ^∞⟮I, I⟯ M)) : C(P, C^(1 : ℕ)⟮I, M; 𝓘(ℝ, V), V⟯) :=
  let e' : C^(1 : ℕ)⟮I, M; 𝓘(ℝ, V), V⟯ := ⟨e, e.contMDiff.of_le (by simp)⟩
  let down : C(M ≃ₘ^∞⟮I, I⟯ M, C^(1 : ℕ)⟮I, M; I, M⟯) :=
    ⟨fun h ↦ ⟨h.toContMDiffMap, h.contMDiff.of_le (WithTop.coe_le_coe.2 le_top)⟩,
      (ContMDiffMap.continuous_mk_of_le_manifoldWeakWhitney (by simp)).comp
        continuous_toContMDiffMap⟩
  let post : C(C^(1 : ℕ)⟮I, M; I, M⟯, C^(1 : ℕ)⟮I, M; 𝓘(ℝ, V), V⟯) :=
    ⟨fun h ↦ e'.comp h, ContMDiffMap.continuous_postcomp_manifoldWeakWhitney e'⟩
  post.comp (down.comp f)



omit [I.Boundaryless] [T2Space M] [T2Space P] [CompactSpace P] [FiniteDimensional ℝ V] in
private theorem embeddedFamily_apply (e : TauCeti.SmoothEmbedding I 𝓘(ℝ, V) ∞ M V)
    (f : C(P, M ≃ₘ^∞⟮I, I⟯ M)) (p : P) (x : M) : embeddedFamily e f p x = e (f p x) := by
  rw [embeddedFamily]
  exact ContMDiffMap.comp_apply _ _ x

omit [I.Boundaryless] [T2Space M] [T2Space P] [CompactSpace P] [FiniteDimensional ℝ V] in
private theorem embeddedFamilyOne_apply (e : TauCeti.SmoothEmbedding I 𝓘(ℝ, V) ∞ M V)
    (f : C(P, M ≃ₘ^∞⟮I, I⟯ M)) (p : P) (x : M) : embeddedFamilyOne e f p x = e (f p x) := by
  rw [embeddedFamilyOne]
  exact ContMDiffMap.comp_apply _ _ x

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [I.Boundaryless] [I'.Boundaryless]
  [T2Space M] [CompactSpace M] [T2Space P] [CompactSpace P] [FiniteDimensional ℝ V] in
private theorem manifoldWeakWhitneyCurry_smooth_apply
    (H : C^(1 : ℕ)⟮I'.prod I, P × M; 𝓘(ℝ, V), V⟯)
    (hH : ContMDiff (I'.prod I) 𝓘(ℝ, V) ∞ H) (p : P) (x : M) :
    (ContMDiffMap.manifoldWeakWhitneyCurry (⟨H, hH⟩ :
      C^∞⟮I'.prod I, P × M; 𝓘(ℝ, V), V⟯)) p x = H (p, x) :=
  ContMDiffMap.manifoldWeakWhitneyCurry_apply _ _ _


omit [FiniteDimensional ℝ E'] [I.Boundaryless] [I'.Boundaryless] [T2Space M] [T2Space P]
  [CompactSpace P] [FiniteDimensional ℝ V] in
private theorem affine_embeddedFamily_eq (e : TauCeti.SmoothEmbedding I 𝓘(ℝ, V) ∞ M V)
    (f : C(P, M ≃ₘ^∞⟮I, I⟯ M)) (H : C^(1 : ℕ)⟮I'.prod I, P × M; 𝓘(ℝ, V), V⟯)
    (hH : ContMDiff (I'.prod I) 𝓘(ℝ, V) ∞ H) (z : unitInterval × P) (x : M) :
    ((ContinuousMap.Homotopy.affine (embeddedFamily e f)
      (ContMDiffMap.manifoldWeakWhitneyCurry ⟨H, hH⟩)).toContinuousMap z) x =
      ((ContinuousMap.Homotopy.affine (embeddedFamilyOne e f)
        (ContMDiffMap.manifoldWeakWhitneyCurry H)).toContinuousMap z) x := by
  simp only [ContinuousMap.Homotopy.coe_toContinuousMap,
    ContinuousMap.Homotopy.affine_apply, AffineMap.lineMap_apply_module']
  change (z.1 : ℝ) • ((ContMDiffMap.manifoldWeakWhitneyCurry ⟨H, hH⟩) z.2 x -
    embeddedFamily e f z.2 x) + embeddedFamily e f z.2 x =
    (z.1 : ℝ) • ((ContMDiffMap.manifoldWeakWhitneyCurry H) z.2 x -
      embeddedFamilyOne e f z.2 x) + embeddedFamilyOne e f z.2 x
  rw [embeddedFamily_apply, embeddedFamilyOne_apply, manifoldWeakWhitneyCurry_smooth_apply,
    ContMDiffMap.manifoldWeakWhitneyCurry_apply]


private noncomputable def retractionToContMDiff (U : Opens V) (r : V → M)
    (hr : ContMDiffOn 𝓘(ℝ, V) I ∞ r U) : C^∞⟮𝓘(ℝ, V), U; I, M⟯ :=
  ⟨fun y : U ↦ r y, contMDiffOn_univ.mp
    (hr.comp contMDiff_subtypeVal.contMDiffOn fun y _ ↦ y.property)⟩


private noncomputable def retractionToContMDiffOne (U : Opens V) (r : V → M)
    (hr : ContMDiffOn 𝓘(ℝ, V) I ∞ r U) : C^(1 : ℕ)⟮𝓘(ℝ, V), U; I, M⟯ :=
  ⟨fun y : U ↦ r y, contMDiffOn_univ.mp
    ((hr.of_le (WithTop.coe_le_coe.2 le_top)).comp contMDiff_subtypeVal.contMDiffOn
      fun y _ ↦ y.property)⟩


omit [I.Boundaryless] [T2Space M] [T2Space P] [CompactSpace P] [FiniteDimensional ℝ V] in
private theorem embeddedFamilyOne_mem_retractDiffeomorphNeighborhood
    (e : TauCeti.SmoothEmbedding I 𝓘(ℝ, V) ∞ M V) (f : C(P, M ≃ₘ^∞⟮I, I⟯ M))
    (U : Opens V) (r : V → M) (hr : ContMDiffOn 𝓘(ℝ, V) I ∞ r U)
    (d : C^(1 : ℕ)⟮I, M; I, M⟯) (heW : range e ⊆ U) (hre : ∀ x, r (e x) = x) (p : P) :
    embeddedFamilyOne e f p ∈ retractDiffeomorphNeighborhood (I := I) U
      (retractionToContMDiffOne U r hr) d := by
  refine ⟨fun x ↦ heW (mem_range_self (f p x)),
    (f p).ofLE (m := (1 : ℕ)) (WithTop.coe_le_coe.2 le_top), ?_⟩
  apply ContMDiffMap.ext
  intro x
  have hcoe : ((f p).ofLE (m := (1 : ℕ)) (WithTop.coe_le_coe.2 le_top) : M → M) x = (f p) x :=
    congrFun (Diffeomorph.coe_ofLE (f p) (m := (1 : ℕ)) (WithTop.coe_le_coe.2 le_top)) x
  rw [Diffeomorph.coe_toContMDiffMap, hcoe,
    ContMDiffMap.compOpens_apply (retractionToContMDiffOne U r hr) d
      (fun y ↦ heW (mem_range_self (f p y)))]
  exact (hre (f p x)).symm

omit [FiniteDimensional ℝ E'] [I.Boundaryless] [I'.Boundaryless] [T2Space M] [T2Space P]
  [CompactSpace P] [FiniteDimensional ℝ V] in
private theorem affine_embeddedFamily_mem_retractDiffeomorphNeighborhood
    (e : TauCeti.SmoothEmbedding I 𝓘(ℝ, V) ∞ M V) (f : C(P, M ≃ₘ^∞⟮I, I⟯ M))
    (U : Opens V) (r : V → M) (hr : ContMDiffOn 𝓘(ℝ, V) I ∞ r U)
    (d : C^(1 : ℕ)⟮I, M; I, M⟯) (H : C^(1 : ℕ)⟮I'.prod I, P × M; 𝓘(ℝ, V), V⟯)
    {ι : Type*} [Fintype ι] {c : ι → M} {K : ∀ i, Compacts (extChartAt I (c i)).target}
    {ε : ℝ}
    (hclose : ∀ p, ContMDiffMap.finiteAtlasSeminorm c K 1 le_rfl
      (ContMDiffMap.manifoldWeakWhitneyCurry H p - embeddedFamilyOne e f p) < ε)
    (haff : ∀ p a, ContMDiffMap.finiteAtlasSeminorm c K 1 le_rfl (a - embeddedFamilyOne e f p) < ε →
      ∀ t : unitInterval, embeddedFamilyOne e f p + (t : ℝ) • (a - embeddedFamilyOne e f p) ∈
        retractDiffeomorphNeighborhood (I := I) U (retractionToContMDiffOne U r hr) d)
    (z : unitInterval × P) :
    ((ContinuousMap.Homotopy.affine (embeddedFamilyOne e f)
      (ContMDiffMap.manifoldWeakWhitneyCurry H)).toContinuousMap z) ∈
      retractDiffeomorphNeighborhood (I := I) U (retractionToContMDiffOne U r hr) d := by
  rcases z with ⟨t, p⟩
  simpa only [ContinuousMap.Homotopy.coe_toContinuousMap,
    ContinuousMap.Homotopy.affine_apply, AffineMap.lineMap_apply_module', add_comm] using
    haff p (ContMDiffMap.manifoldWeakWhitneyCurry H p) (hclose p) t

omit [FiniteDimensional ℝ E'] [I.Boundaryless] [I'.Boundaryless] [T2Space M] [T2Space P]
  [CompactSpace P] [FiniteDimensional ℝ V] in
private theorem affine_embeddedFamily_mem_open (e : TauCeti.SmoothEmbedding I 𝓘(ℝ, V) ∞ M V)
    (f : C(P, M ≃ₘ^∞⟮I, I⟯ M)) (U : Opens V) (r : V → M)
    (hr : ContMDiffOn 𝓘(ℝ, V) I ∞ r U) (d : C^(1 : ℕ)⟮I, M; I, M⟯)
    (H : C^(1 : ℕ)⟮I'.prod I, P × M; 𝓘(ℝ, V), V⟯)
    (hH : ContMDiff (I'.prod I) 𝓘(ℝ, V) ∞ H)
    (hmem : ∀ z, ((ContinuousMap.Homotopy.affine (embeddedFamilyOne e f)
      (ContMDiffMap.manifoldWeakWhitneyCurry H)).toContinuousMap z) ∈
      retractDiffeomorphNeighborhood (I := I) U (retractionToContMDiffOne U r hr) d)
    (z : unitInterval × P) (x : M) :
    ((ContinuousMap.Homotopy.affine (embeddedFamily e f)
      (ContMDiffMap.manifoldWeakWhitneyCurry ⟨H, hH⟩)).toContinuousMap z) x ∈ U := by
  rw [affine_embeddedFamily_eq]
  exact (hmem z).1 x

omit [FiniteDimensional ℝ E'] [I.Boundaryless] [I'.Boundaryless] [T2Space M] [T2Space P]
  [CompactSpace P] [FiniteDimensional ℝ V] in
private theorem retract_affine_zero (e : TauCeti.SmoothEmbedding I 𝓘(ℝ, V) ∞ M V)
    (f : C(P, M ≃ₘ^∞⟮I, I⟯ M)) (U : Opens V) (r : V → M)
    (hr : ContMDiffOn 𝓘(ℝ, V) I ∞ r U) (H : C^(1 : ℕ)⟮I'.prod I, P × M; 𝓘(ℝ, V), V⟯)
    (hH : ContMDiff (I'.prod I) 𝓘(ℝ, V) ∞ H)
    (hAW : ∀ z x, ((ContinuousMap.Homotopy.affine (embeddedFamily e f)
      (ContMDiffMap.manifoldWeakWhitneyCurry ⟨H, hH⟩)).toContinuousMap z) x ∈ U)
    (heW : range e ⊆ U) (hre : ∀ x, r (e x) = x) (p : P) (x : M) :
    retractionToContMDiff U r hr ⟨((ContinuousMap.Homotopy.affine (embeddedFamily e f)
      (ContMDiffMap.manifoldWeakWhitneyCurry ⟨H, hH⟩)).toContinuousMap (0, p)) x,
      hAW (0, p) x⟩ = f p x := by
  have hy : (⟨((ContinuousMap.Homotopy.affine (embeddedFamily e f)
      (ContMDiffMap.manifoldWeakWhitneyCurry ⟨H, hH⟩)).toContinuousMap (0, p)) x,
      hAW (0, p) x⟩ : U) = ⟨e (f p x), heW (mem_range_self (f p x))⟩ := by
    apply Subtype.ext
    simp only [ContinuousMap.Homotopy.coe_toContinuousMap,
      ContinuousMap.Homotopy.affine_apply, AffineMap.lineMap_apply_module']
    simp only [Icc.coe_zero, zero_smul, zero_add]
    exact embeddedFamily_apply e f p x
  rw [hy]
  exact hre (f p x)

omit [FiniteDimensional ℝ E'] [I'.Boundaryless] [T2Space M] [T2Space P] [CompactSpace P]
  [FiniteDimensional ℝ V] in
private theorem exists_retractAffineHomotopy (f : C(P, M ≃ₘ^∞⟮I, I⟯ M))
    (U : Opens V) (R : C^∞⟮𝓘(ℝ, V), U; I, M⟯)
    (F : C(P, C^∞⟮I, M; 𝓘(ℝ, V), V⟯))
    (H : C^(1 : ℕ)⟮I'.prod I, P × M; 𝓘(ℝ, V), V⟯)
    (hH : ContMDiff (I'.prod I) 𝓘(ℝ, V) ∞ H)
    (hAW : ∀ z x, ((ContinuousMap.Homotopy.affine F
      (ContMDiffMap.manifoldWeakWhitneyCurry ⟨H, hH⟩)).toContinuousMap z) x ∈ U)
    (R₁ : C^(1 : ℕ)⟮𝓘(ℝ, V), U; I, M⟯) (d : C^(1 : ℕ)⟮I, M; I, M⟯)
    (F₁ : C(P, C^(1 : ℕ)⟮I, M; 𝓘(ℝ, V), V⟯))
    (hA : ∀ z x, ((ContinuousMap.Homotopy.affine F
      (ContMDiffMap.manifoldWeakWhitneyCurry ⟨H, hH⟩)).toContinuousMap z) x =
      ((ContinuousMap.Homotopy.affine F₁
        (ContMDiffMap.manifoldWeakWhitneyCurry H)).toContinuousMap z) x)
    (hR : ∀ y, R y = R₁ y)
    (hF : ∀ p x, R ⟨((ContinuousMap.Homotopy.affine F
      (ContMDiffMap.manifoldWeakWhitneyCurry ⟨H, hH⟩)).toContinuousMap (0, p)) x,
      hAW (0, p) x⟩ = f p x)
    (hmem : ∀ z, ((ContinuousMap.Homotopy.affine F₁
      (ContMDiffMap.manifoldWeakWhitneyCurry H)).toContinuousMap z) ∈
      retractDiffeomorphNeighborhood (I := I) U R₁ d) :
    ∃ B : C(unitInterval × P, C^∞⟮I, M; I, M⟯),
      (∀ z, B z ∈ range (toContMDiffMap : (M ≃ₘ^∞⟮I, I⟯ M) → C^∞⟮I, M; I, M⟯)) ∧
      (∀ p, B (0, p) = (f p).toContMDiffMap) ∧
      ContMDiff (I'.prod I) I ∞ fun z : P × M ↦ B (1, z.1) z.2 := by
  let Hs : C^∞⟮I'.prod I, P × M; 𝓘(ℝ, V), V⟯ := ⟨H, hH⟩
  have hHs : ContMDiff (I'.prod I) 𝓘(ℝ, V) ∞
      fun z : P × M ↦ (ContMDiffMap.manifoldWeakWhitneyCurry Hs) z.1 z.2 := by
    apply hH.congr
    intro z
    exact ContMDiffMap.manifoldWeakWhitneyCurry_apply Hs z.1 z.2
  refine ⟨retractAffineHomotopy U R F (ContMDiffMap.manifoldWeakWhitneyCurry ⟨H, hH⟩) hAW,
    fun z ↦ retractAffineHomotopy_mem_range U R F
      (ContMDiffMap.manifoldWeakWhitneyCurry ⟨H, hH⟩) hAW R₁ d F₁
      (ContMDiffMap.manifoldWeakWhitneyCurry H) hA hR hmem z,
    retractAffineHomotopy_zero f U R F
      (ContMDiffMap.manifoldWeakWhitneyCurry ⟨H, hH⟩) hAW hF,
    contMDiff_retractAffineHomotopy_one U R F
      (ContMDiffMap.manifoldWeakWhitneyCurry ⟨H, hH⟩) hAW hHs⟩



omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [I.Boundaryless] [I'.Boundaryless]
  [T2Space M] [T2Space P] [CompactSpace P] in
private theorem homotopic_ofSmoothFamily_of_isEmpty [IsEmpty M] (f : C(P, M ≃ₘ^∞⟮I, I⟯ M)) :
    ∃ g : P → M ≃ₘ^∞⟮I, I⟯ M,
      ∃ hg : ContMDiff (I'.prod I) I ∞ fun z : P × M ↦ g z.1 z.2,
        f.Homotopic (ofSmoothFamily g hg) := by
  let hg : ContMDiff (I'.prod I) I ∞ fun z : P × M ↦ f z.1 z.2 :=
    fun z ↦ isEmptyElim z.2
  let Hdiff : f.Homotopy (ofSmoothFamily f hg) :=
    { toFun := fun z ↦ f z.2
      continuous_toFun := f.continuous.comp continuous_snd
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun p ↦ (ofSmoothFamily_apply f hg p).symm }
  exact ⟨f, hg, ⟨Hdiff⟩⟩


omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [I.Boundaryless] [I'.Boundaryless]
  [T2Space M] [T2Space P] [CompactSpace P] in
private theorem exists_ofSmoothFamily_homotopy (f : C(P, M ≃ₘ^∞⟮I, I⟯ M))
    (B : C(unitInterval × P, C^∞⟮I, M; I, M⟯))
    (hBrange : ∀ z, B z ∈ range (toContMDiffMap : (M ≃ₘ^∞⟮I, I⟯ M) → C^∞⟮I, M; I, M⟯))
    (hB0 : ∀ p, B (0, p) = (f p).toContMDiffMap)
    (hB1 : ContMDiff (I'.prod I) I ∞ fun z : P × M ↦ B (1, z.1) z.2) :
    ∃ g : P → M ≃ₘ^∞⟮I, I⟯ M,
      ∃ hg : ContMDiff (I'.prod I) I ∞ fun z : P × M ↦ g z.1 z.2,
        f.Homotopic (ofSmoothFamily g hg) := by
  let g : P → M ≃ₘ^∞⟮I, I⟯ M := fun p ↦ (B (1, p)).toDiffeomorph
  have hg : ContMDiff (I'.prod I) I ∞ fun z : P × M ↦ g z.1 z.2 := by
    apply hB1.congr
    intro z
    exact ContMDiffMap.toDiffeomorph_apply (hBrange (1, z.1)) z.2
  let Hdiff : f.Homotopy (ofSmoothFamily g hg) :=
    { toFun := fun z ↦ (B z).toDiffeomorph
      continuous_toFun := ContMDiffMap.continuousOn_toDiffeomorph.comp_continuous
        B.continuous hBrange
      map_zero_left := by
        intro p
        rw [hB0 p, Diffeomorph.toDiffeomorph_toContMDiffMap]
      map_one_left := by
        intro p
        exact (ofSmoothFamily_apply g hg p).symm }
  exact ⟨g, hg, ⟨Hdiff⟩⟩

/-- Every continuous family of smooth diffeomorphisms between compact boundaryless manifolds is
homotopic through diffeomorphisms to a jointly smooth family. -/
theorem exists_homotopy_ofSmoothFamily (f : C(P, M ≃ₘ^∞⟮I, I⟯ M)) :
    ∃ g : P → M ≃ₘ^∞⟮I, I⟯ M,
      ∃ hg : ContMDiff (I'.prod I) I ∞ fun z : P × M ↦ g z.1 z.2,
        f.Homotopic (ofSmoothFamily g hg) := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact homotopic_ofSmoothFamily_of_isEmpty f
  obtain ⟨v, ⟨e⟩⟩ := TauCeti.SmoothEmbedding.exists_nonempty_euclidean_of_compact (I := I) (M := M)
  obtain ⟨W, hW, heW, -, r, hr, hre⟩ :=
    e.exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  let U : Opens (EuclideanSpace ℝ (Fin v)) := ⟨W, hW⟩
  let R := retractionToContMDiff U r hr
  let R₁ := retractionToContMDiffOne U r hr
  let F := embeddedFamily e f
  let F₁ := embeddedFamilyOne e f
  let d : C^(1 : ℕ)⟮I, M; I, M⟯ := ContMDiffMap.id
  have hFmem : ∀ p, F₁ p ∈ retractDiffeomorphNeighborhood (I := I) U R₁ d :=
    fun p ↦ embeddedFamilyOne_mem_retractDiffeomorphNeighborhood e f U r hr d heW hre p
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  obtain ⟨N, c, K, hK⟩ := TauCeti.exists_finite_compact_chart_cover (I := I) (M := M)
  obtain ⟨ε, hε, haff⟩ := exists_thickening_affine_mem_retractDiffeomorphNeighborhood
    hK U R₁ d F₁ hFmem
  obtain ⟨H, hH, hclose⟩ := exists_smooth_approx (I' := I') hK F₁ hε
  let S : C(P, C^∞⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin v)), EuclideanSpace ℝ (Fin v)⟯) :=
    ContMDiffMap.manifoldWeakWhitneyCurry ⟨H, hH⟩
  let S₁ : C(P, C^(1 : ℕ)⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin v)), EuclideanSpace ℝ (Fin v)⟯) :=
    ContMDiffMap.manifoldWeakWhitneyCurry H
  have hA : ∀ z x, ((ContinuousMap.Homotopy.affine F S).toContinuousMap z) x =
      ((ContinuousMap.Homotopy.affine F₁ S₁).toContinuousMap z) x :=
    fun z x ↦ affine_embeddedFamily_eq e f H hH z x
  have hmem : ∀ z, ((ContinuousMap.Homotopy.affine F₁ S₁).toContinuousMap z) ∈
      retractDiffeomorphNeighborhood (I := I) U R₁ d :=
    fun z ↦ affine_embeddedFamily_mem_retractDiffeomorphNeighborhood e f U r hr d H hclose haff z
  have hAW : ∀ z x, ((ContinuousMap.Homotopy.affine F S).toContinuousMap z) x ∈ U :=
    fun z x ↦ affine_embeddedFamily_mem_open e f U r hr d H hH hmem z x
  have hR : ∀ y, R y = R₁ y := fun _ ↦ rfl
  have hF : ∀ p x, R ⟨((ContinuousMap.Homotopy.affine F S).toContinuousMap (0, p)) x,
      hAW (0, p) x⟩ = f p x :=
    fun p x ↦ retract_affine_zero e f U r hr H hH hAW heW hre p x
  obtain ⟨B, hBrange, hB0, hB1⟩ := exists_retractAffineHomotopy f U R F H hH hAW R₁ d F₁
    hA hR hF hmem
  exact exists_ofSmoothFamily_homotopy f B hBrange hB0 hB1

end Diffeomorph

end
