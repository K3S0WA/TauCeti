/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.BallExterior
public import TauCeti.Geometry.Manifold.Boundary.Diffeomorph
public import TauCeti.Geometry.Manifold.Boundary.Interior
public import TauCeti.Geometry.Manifold.Boundary.Sum
public import TauCeti.Geometry.Manifold.Gluing.Basic
import TauCeti.Analysis.InnerProductSpace.Normalize
import TauCeti.Topology.Constructions.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Sphere.Connected

/-!
# The exterior of a coordinate ball in a manifold with boundary

If the coordinate ball lies in the manifold interior, the exterior has a half-space atlas made
from two open pieces. One retains the original ambient charts away from the closed coordinate
ball. The other is the ball exterior inside the boundaryless manifold interior, with its radial
atlas. Their overlap misses the radial sphere, so the ambient charts and radial charts are
compatible. The intrinsic boundary is consequently the disjoint union of the original ambient
boundary and the radial sphere.
-/

public section

noncomputable section

open Set Metric Topology Filter
open scoped Manifold ContDiff

namespace TauCeti

variable {E X : Type*} {n : ℕ} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace X] [Fact (Module.finrank ℝ E = n + 1)] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X]
  {φ : E → X} {r : ℝ}

/-- Lift a map whose range lies in the manifold interior to that interior. -/
private def interiorLift (φ : E → X) (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) :
    E → (𝓡∂ (n + 1)).interior X :=
  fun x ↦ ⟨φ x, hφi ⟨x, rfl⟩⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = n + 1)] [T2Space X] in
@[simp]
private theorem coe_interiorLift (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) (x : E) :
    (interiorLift φ hφi x : X) = φ x :=
  rfl

omit [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = n + 1)] [T2Space X] in
private theorem isOpenEmbedding_interiorLift (hφ : IsOpenEmbedding φ)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) : IsOpenEmbedding (interiorLift φ hφi) :=
  Topology.IsOpenEmbedding.codRestrict hφ _ _

omit [Fact (Module.finrank ℝ E = n + 1)] [T2Space X] in
private theorem isLocalDiffeomorph_interiorLift {k : WithTop ℕ∞}
    [IsManifold (𝓡∂ (n + 1)) k X] (hφ : IsOpenEmbedding φ)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ) :
    IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡 (n + 1)) k (interiorLift φ hφi) := by
  intro x
  refine IsLocalDiffeomorphAt.of_comp_left (f := Subtype.val) ?_
    ((𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior (interiorLift φ hφi x))
    (isOpenEmbedding_interiorLift hφ hφi).continuous.continuousAt
  rw [show Subtype.val ∘ interiorLift φ hφi = φ from rfl]
  exact hφd x

omit [T2Space X] in
private theorem contMDiffAt_interior_iff {k : WithTop ℕ∞}
    {Z HZ : Type*} [NormedAddCommGroup HZ] [NormedSpace ℝ HZ]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ HZ H'}
    [TopologicalSpace Z] [ChartedSpace H' Z] {f : Z → (𝓡∂ (n + 1)).interior X} {z : Z} :
    ContMDiffAt J (𝓡 (n + 1)) k f z ↔
      ContMDiffAt J (𝓡∂ (n + 1)) k (Subtype.val ∘ f) z := by
  constructor
  · intro hf
    have h := contMDiffAt_iff.1 hf
    apply contMDiffAt_iff.2
    refine ⟨(Topology.IsInducing.subtypeVal.continuousAt_iff (f := f) (x := z)).1 h.1, ?_⟩
    apply h.2.congr (fun w _ ↦ ?_) (by
      simp only [Function.comp_apply, extChartAt_to_inv]
      exact (ModelWithCorners.extChartAt_interior_apply (𝓡∂ (n + 1)) (f z) (f z)).symm)
    exact (ModelWithCorners.extChartAt_interior_apply (𝓡∂ (n + 1)) (f z)
      (f ((extChartAt J z).symm w))).symm
  · intro hf
    have h := contMDiffAt_iff.1 hf
    apply contMDiffAt_iff.2
    refine ⟨(Topology.IsInducing.subtypeVal.continuousAt_iff (f := f) (x := z)).2 h.1, ?_⟩
    apply h.2.congr (fun w _ ↦ ?_) (by
      simp only [Function.comp_apply, extChartAt_to_inv]
      exact ModelWithCorners.extChartAt_interior_apply (𝓡∂ (n + 1)) (f z) (f z))
    exact ModelWithCorners.extChartAt_interior_apply (𝓡∂ (n + 1)) (f z)
      (f ((extChartAt J z).symm w))

/-- The part of the exterior outside the closed coordinate ball, with its original charts. -/
private def ambientPiece (hφ : IsOpenEmbedding φ) (r : ℝ) : TopologicalSpace.Opens X :=
  haveI : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  ⟨(φ '' closedBall 0 r)ᶜ, ((isCompact_closedBall 0 r).image hφ.continuous).isClosed.isOpen_compl⟩

omit [ChartedSpace (EuclideanHalfSpace (n + 1)) X] in
private theorem ambientPiece_subset (hφ : IsOpenEmbedding φ) (r : ℝ) :
    (ambientPiece (n := n) hφ r : Set X) ⊆ ballExterior φ r := by
  intro x hx
  rw [mem_ballExterior]
  exact fun hx' ↦ hx (image_mono ball_subset_closedBall hx')

private def piece (hφ : IsOpenEmbedding φ) (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (r : ℝ) : Bool → Type _
  | false => ambientPiece (n := n) hφ r
  | true => ballExterior (interiorLift φ hφi) r

private instance pieceTopologicalSpace (hφ : IsOpenEmbedding φ)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) (r : ℝ) :
    ∀ j, TopologicalSpace (piece hφ hφi r j) := by
  intro j
  cases j <;> dsimp [piece] <;> infer_instance

@[instance_reducible]
private def pieceChartedSpace (hφ : IsOpenEmbedding φ)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) (hr : 0 < r) :
    ∀ j, ChartedSpace (EuclideanHalfSpace (n + 1)) (piece hφ hφi r j)
  | false => TopologicalSpace.Opens.instChartedSpace _
  | true => (isOpenEmbedding_interiorLift hφ hφi).ballExteriorChartedSpace hr


omit [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = n + 1)] [T2Space X] in
private theorem mem_ballExterior_of_mem_interiorLift
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) {y : (𝓡∂ (n + 1)).interior X}
    (hy : y ∈ ballExterior (interiorLift φ hφi) r) : (y : X) ∈ ballExterior φ r := by
  rw [mem_ballExterior] at hy ⊢
  rintro ⟨v, hv, hvx⟩
  exact hy ⟨v, hv, Subtype.ext hvx⟩

private def pieceMap (hφ : IsOpenEmbedding φ) (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (r : ℝ) : ∀ j, piece hφ hφi r j → ballExterior φ r
  | false, x => ⟨x.val, ambientPiece_subset hφ r x.property⟩
  | true, x => ⟨x.val.val, mem_ballExterior_of_mem_interiorLift hφi x.property⟩

@[simp]
private theorem coe_pieceMap_false (hφ : IsOpenEmbedding φ)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) (r : ℝ) (x : piece hφ hφi r false) :
    (pieceMap hφ hφi r false x : X) = x.val :=
  rfl

@[simp]
private theorem coe_pieceMap_true (hφ : IsOpenEmbedding φ)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) (r : ℝ) (x : piece hφ hφi r true) :
    (pieceMap hφ hφi r true x : X) = x.val.val :=
  rfl

private theorem range_pieceMap_true (hφ : IsOpenEmbedding φ)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) (r : ℝ) :
    range (pieceMap hφ hφi r true) = Subtype.val ⁻¹' (𝓡∂ (n + 1)).interior X := by
  ext q
  constructor
  · rintro ⟨y, rfl⟩
    exact y.val.property
  · intro hq
    have hqe : q.val ∉ φ '' ball 0 r := by simpa only [mem_ballExterior] using q.property
    let y : ballExterior (interiorLift φ hφi) r := ⟨⟨q, hq⟩, by
      rw [mem_ballExterior]
      rintro ⟨v, hv, hvx⟩
      exact hqe ⟨v, hv, congrArg Subtype.val hvx⟩⟩
    exact ⟨y, Subtype.ext rfl⟩

private theorem isOpenEmbedding_pieceMap (hφ : IsOpenEmbedding φ)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) (r : ℝ) (j : Bool) :
    IsOpenEmbedding (pieceMap hφ hφi r j) := by
  cases j
  · exact IsOpenEmbedding.inclusion (ambientPiece_subset hφ r)
      ((ambientPiece (n := n) hφ r).isOpen.preimage continuous_subtypeVal)
  · refine ⟨?_, ?_⟩
    · apply IsEmbedding.subtypeVal.of_comp_iff.1
      change IsEmbedding (fun x : piece hφ hφi r true ↦ (x.val.val : X))
      exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    · rw [range_pieceMap_true]
      exact (𝓡∂ (n + 1)).isOpen_interior_of_finiteDimensional X |>.preimage
        continuous_subtypeVal

private theorem exists_pieceMap (hφ : IsOpenEmbedding φ)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) (r : ℝ) (q : ballExterior φ r) :
    ∃ j y, pieceMap hφ hφi r j y = q := by
  by_cases hq : (q : X) ∈ (𝓡∂ (n + 1)).interior X
  · have hq' : q ∈ range (pieceMap hφ hφi r true) := by
      rw [range_pieceMap_true]
      exact hq
    obtain ⟨y, hy⟩ := hq'
    exact ⟨true, y, hy⟩
  · refine ⟨false, ⟨q, ?_⟩, Subtype.ext rfl⟩
    rintro ⟨v, _, hvx⟩
    exact hq (hvx ▸ hφi ⟨v, rfl⟩)

private theorem pieceIsManifold {k : WithTop ℕ∞} [IsManifold (𝓡∂ (n + 1)) k X]
    (hφ : IsOpenEmbedding φ) (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ) (hk : k ≤ ∞) (hr : 0 < r) :
    letI : ∀ j, ChartedSpace (EuclideanHalfSpace (n + 1)) (piece hφ hφi r j) :=
      pieceChartedSpace hφ hφi hr
    ∀ j, IsManifold (𝓡∂ (n + 1)) k (piece hφ hφi r j) := by
  let : ∀ j, ChartedSpace (EuclideanHalfSpace (n + 1)) (piece hφ hφi r j) :=
    pieceChartedSpace hφ hφi hr
  intro j
  cases j
  · exact TopologicalSpace.Opens.instIsManifoldSubtypeMem _
  · exact (isOpenEmbedding_interiorLift hφ hφi).isManifold_ballExteriorChartedSpace
      (isLocalDiffeomorph_interiorLift hφ hφi hφd) hk hr


private def pieceTransition (hφ : IsOpenEmbedding φ)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) (r : ℝ) (j k : Bool)
    (y : piece hφ hφi r k) (x : piece hφ hφi r j) : piece hφ hφi r k := by
  letI : Nonempty (piece hφ hφi r k) := ⟨y⟩
  exact ((isOpenEmbedding_pieceMap hφ hφi r k).toOpenPartialHomeomorph _).symm
    (pieceMap hφ hφi r j x)

private theorem pieceMap_comp_pieceTransition (hφ : IsOpenEmbedding φ)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) (r : ℝ) (j k : Bool)
    {x : piece hφ hφi r j} {y : piece hφ hφi r k}
    (hxy : pieceMap hφ hφi r j x = pieceMap hφ hφi r k y) :
    pieceMap hφ hφi r k ∘ pieceTransition hφ hφi r j k y =ᶠ[𝓝 x]
      pieceMap hφ hφi r j := by
  let : Nonempty (piece hφ hφi r k) := ⟨y⟩
  filter_upwards [(isOpenEmbedding_pieceMap hφ hφi r j).continuous.continuousAt
    ((isOpenEmbedding_pieceMap hφ hφi r k).isOpen_range.mem_nhds ⟨y, hxy.symm⟩)] with z hz
  exact (isOpenEmbedding_pieceMap hφ hφi r k).toOpenPartialHomeomorph_right_inv _ hz

private theorem contMDiffAt_pieceTransition_true_false {k : WithTop ℕ∞}
    [IsManifold (𝓡∂ (n + 1)) k X] (hφ : IsOpenEmbedding φ)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ) (hr : 0 < r)
    (x : piece hφ hφi r true) (y : piece hφ hφi r false)
    (hxy : pieceMap hφ hφi r true x = pieceMap hφ hφi r false y) :
    letI : ∀ j, ChartedSpace (EuclideanHalfSpace (n + 1)) (piece hφ hφi r j) :=
      pieceChartedSpace hφ hφi hr
    ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k
      (pieceTransition hφ hφi r true false y) x := by
  let : ∀ j, ChartedSpace (EuclideanHalfSpace (n + 1)) (piece hφ hφi r j) :=
    pieceChartedSpace hφ hφi hr
  let : ChartedSpace (EuclideanHalfSpace (n + 1)) (ballExterior (interiorLift φ hφi) r) :=
    (isOpenEmbedding_interiorLift hφ hφi).ballExteriorChartedSpace hr
  apply (TauCeti.ContMDiffAt.subtypeVal_comp_iff (ambientPiece (n := n) hφ r)
    (pieceTransition hφ hφi r true false y) x).1
  have hb : ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k
      (fun z : piece hφ hφi r true ↦ (z.val.val : X)) x :=
    ((𝓡∂ (n + 1)).contMDiff_subtypeVal_interior.comp
      ((isOpenEmbedding_interiorLift hφ hφi).contMDiff_subtypeVal_ballExteriorChartedSpace
        (isLocalDiffeomorph_interiorLift hφ hφi hφd).contMDiff hr)).contMDiffAt
  refine hb.congr_of_eventuallyEq ?_
  filter_upwards [pieceMap_comp_pieceTransition hφ hφi r true false hxy] with z hz
  exact congrArg (fun q : ballExterior φ r ↦ (q : X)) hz


private def radialTransition (hφ : IsOpenEmbedding φ)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) (r : ℝ)
    (y : piece hφ hφi r true) (x : piece hφ hφi r false) :
    ballExterior (interiorLift φ hφi) r :=
  pieceTransition hφ hφi r false true y x

private theorem contMDiffAt_radialTransition_ambient {k : WithTop ℕ∞}
    [IsManifold (𝓡∂ (n + 1)) k X] (hφ : IsOpenEmbedding φ)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) (hr : 0 < r)
    (x : piece hφ hφi r false) (y : piece hφ hφi r true)
    (hxy : pieceMap hφ hφi r false x = pieceMap hφ hφi r true y) :
    letI : ChartedSpace (EuclideanHalfSpace (n + 1)) (piece hφ hφi r false) :=
      pieceChartedSpace hφ hφi hr false
    ContMDiffAt (𝓡∂ (n + 1)) (𝓡 (n + 1)) k
      (Subtype.val ∘ pieceTransition hφ hφi r false true y) x := by
  let : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  let : ChartedSpace (EuclideanHalfSpace (n + 1)) (piece hφ hφi r false) :=
    pieceChartedSpace hφ hφi hr false
  let : ChartedSpace (EuclideanHalfSpace (n + 1)) (ballExterior (interiorLift φ hφi) r) :=
    (isOpenEmbedding_interiorLift hφ hφi).ballExteriorChartedSpace hr
  let : Nonempty (piece hφ hφi r true) := ⟨y⟩
  have hxval : x.val = y.val.val := congrArg (fun q : ballExterior φ r ↦ (q : X)) hxy
  have hxInt : x.val ∈ (𝓡∂ (n + 1)).interior X := hxval ▸ y.val.property
  let U : TopologicalSpace.Opens (ambientPiece (n := n) hφ r) :=
    ⟨Subtype.val ⁻¹' (𝓡∂ (n + 1)).interior X,
      (𝓡∂ (n + 1)).isOpen_interior_of_finiteDimensional X |>.preimage continuous_subtypeVal⟩
  let F : U → (𝓡∂ (n + 1)).interior X := fun z ↦ ⟨z.val.val, z.property⟩
  let xU : U := ⟨x, hxInt⟩
  have hF : ContMDiffAt (𝓡∂ (n + 1)) (𝓡 (n + 1)) k F xU := by
    apply contMDiffAt_interior_iff.2
    exact (contMDiff_subtypeVal.comp contMDiff_subtypeVal).contMDiffAt
  have hExt : ContMDiffAt (𝓡∂ (n + 1)) (𝓡 (n + 1)) k
      (Subtype.val.extend F (fun _ ↦ y.val)) xU := hF.extend_subtypeVal _
  refine hExt.congr_of_eventuallyEq ?_
  filter_upwards [pieceMap_comp_pieceTransition hφ hφi r false true hxy,
    U.isOpen.mem_nhds hxInt] with z hz hzU
  calc
    (pieceTransition hφ hφi r false true y z).val = F ⟨z, hzU⟩ := by
      apply Subtype.ext
      exact congrArg (fun q : ballExterior φ r ↦ (q : X)) hz
    _ = Subtype.val.extend F (fun _ ↦ y.val) z :=
      (Subtype.val_injective.extend_apply F (fun _ ↦ y.val) ⟨z, hzU⟩).symm

private theorem not_mem_range_radialTransition (hφ : IsOpenEmbedding φ)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) (hr : 0 < r)
    (x : piece hφ hφi r false) (y : piece hφ hφi r true)
    (hxy : pieceMap hφ hφi r false x = pieceMap hφ hφi r true y) :
    (pieceTransition hφ hφi r false true y x).val ∉ range fun u : sphere (0 : E) 1 ↦
      interiorLift φ hφi (r • (u : E)) := by
  have hxrange : pieceMap hφ hφi r false x ∈ range (pieceMap hφ hφi r true) :=
    ⟨y, hxy.symm⟩
  let : Nonempty (piece hφ hφi r true) := ⟨y⟩
  rintro ⟨u, hu⟩
  apply x.property
  have hus : r • (u : E) ∈ sphere (0 : E) r := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_eq_of_mem_sphere u, mul_one,
      Real.norm_of_nonneg hr.le]
  refine ⟨r • (u : E), sphere_subset_closedBall hus, ?_⟩
  have hright := (isOpenEmbedding_pieceMap hφ hφi r true).toOpenPartialHomeomorph_right_inv
    _ hxrange
  exact (congrArg (fun z : (𝓡∂ (n + 1)).interior X ↦ (z : X)) hu).trans
    (congrArg (fun q : ballExterior φ r ↦ (q : X)) hright)

private theorem contMDiffAt_pieceTransition_false_true {k : WithTop ℕ∞}
    [IsManifold (𝓡∂ (n + 1)) k X] (hφ : IsOpenEmbedding φ)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) (hr : 0 < r)
    (x : piece hφ hφi r false) (y : piece hφ hφi r true)
    (hxy : pieceMap hφ hφi r false x = pieceMap hφ hφi r true y) :
    letI : ChartedSpace (EuclideanHalfSpace (n + 1)) (piece hφ hφi r false) :=
      pieceChartedSpace hφ hφi hr false
    letI : ChartedSpace (EuclideanHalfSpace (n + 1)) (ballExterior (interiorLift φ hφi) r) :=
      (isOpenEmbedding_interiorLift hφ hφi).ballExteriorChartedSpace hr
    ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k
      (radialTransition hφ hφi r y) x := by
  let : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  let : ChartedSpace (EuclideanHalfSpace (n + 1)) (piece hφ hφi r false) :=
    pieceChartedSpace hφ hφi hr false
  let : ChartedSpace (EuclideanHalfSpace (n + 1)) (ballExterior (interiorLift φ hφi) r) :=
    (isOpenEmbedding_interiorLift hφ hφi).ballExteriorChartedSpace hr
  unfold radialTransition
  exact (isOpenEmbedding_interiorLift hφ hφi).contMDiffAt_ballExterior_of_not_mem_range
    hr (not_mem_range_radialTransition hφ hφi hr x y hxy)
    (contMDiffAt_radialTransition_ambient hφ hφi hr x y hxy)

/-- The half-space atlas on a ball exterior in a manifold whose boundary may be nonempty. -/
@[instance_reducible]
def ballExteriorWithBoundaryChartedSpace (hφ : IsOpenEmbedding φ)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) (hr : 0 < r) :
    ChartedSpace (EuclideanHalfSpace (n + 1)) (ballExterior φ r) := by
  letI : ∀ j, ChartedSpace (EuclideanHalfSpace (n + 1)) (piece hφ hφi r j) :=
    pieceChartedSpace hφ hφi hr
  exact chartedSpaceOfIsOpenEmbedding (isOpenEmbedding_pieceMap hφ hφi r) (exists_pieceMap hφ hφi r)

private theorem pieceDeck {k : WithTop ℕ∞} [IsManifold (𝓡∂ (n + 1)) k X]
    (hφ : IsOpenEmbedding φ) (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ) (hr : 0 < r) :
    letI : ∀ j, ChartedSpace (EuclideanHalfSpace (n + 1)) (piece hφ hφi r j) :=
      pieceChartedSpace hφ hφi hr
    ∀ (j l : Bool) (x : piece hφ hφi r j) (y : piece hφ hφi r l),
      pieceMap hφ hφi r j x = pieceMap hφ hφi r l y →
      ∃ T : piece hφ hφi r j → piece hφ hφi r l,
        ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k T x ∧
          pieceMap hφ hφi r l ∘ T =ᶠ[𝓝 x] pieceMap hφ hφi r j := by
  let : ∀ j, ChartedSpace (EuclideanHalfSpace (n + 1)) (piece hφ hφi r j) :=
    pieceChartedSpace hφ hφi hr
  intro j l x y hxy
  cases j <;> cases l
  · exact ⟨id, contMDiffAt_id, Filter.EventuallyEq.rfl⟩
  · exact ⟨pieceTransition hφ hφi r false true y,
      contMDiffAt_pieceTransition_false_true hφ hφi hr x y hxy,
      pieceMap_comp_pieceTransition hφ hφi r false true hxy⟩
  · exact ⟨pieceTransition hφ hφi r true false y,
      contMDiffAt_pieceTransition_true_false hφ hφi hφd hr x y hxy,
      pieceMap_comp_pieceTransition hφ hφi r true false hxy⟩
  · exact ⟨id, contMDiffAt_id, Filter.EventuallyEq.rfl⟩

/-- The two-piece ball-exterior atlas is a `C^k` manifold with boundary. -/
theorem isManifold_ballExteriorWithBoundaryChartedSpace {k : WithTop ℕ∞}
    [IsManifold (𝓡∂ (n + 1)) k X] (hφ : IsOpenEmbedding φ)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ) (hk : k ≤ ∞) (hr : 0 < r) :
    letI := ballExteriorWithBoundaryChartedSpace hφ hφi hr
    IsManifold (𝓡∂ (n + 1)) k (ballExterior φ r) := by
  let := ballExteriorWithBoundaryChartedSpace hφ hφi hr
  let : ∀ j, ChartedSpace (EuclideanHalfSpace (n + 1)) (piece hφ hφi r j) :=
    pieceChartedSpace hφ hφi hr
  let : ∀ j, IsManifold (𝓡∂ (n + 1)) k (piece hφ hφi r j) :=
    pieceIsManifold hφ hφi hφd hk hr
  exact isManifold_chartedSpaceOfIsOpenEmbedding (isOpenEmbedding_pieceMap hφ hφi r)
    (exists_pieceMap hφ hφi r) (pieceDeck hφ hφi hφd hr)

private theorem contMDiff_pieceMap {k : WithTop ℕ∞} [IsManifold (𝓡∂ (n + 1)) k X]
    (hφ : IsOpenEmbedding φ) (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ) (hk : k ≤ ∞) (hr : 0 < r)
    (j : Bool) :
    letI := ballExteriorWithBoundaryChartedSpace hφ hφi hr
    letI : ∀ j, ChartedSpace (EuclideanHalfSpace (n + 1)) (piece hφ hφi r j) :=
      pieceChartedSpace hφ hφi hr
    ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k (pieceMap hφ hφi r j) := by
  let := ballExteriorWithBoundaryChartedSpace hφ hφi hr
  let : ∀ j, ChartedSpace (EuclideanHalfSpace (n + 1)) (piece hφ hφi r j) :=
    pieceChartedSpace hφ hφi hr
  let : ∀ j, IsManifold (𝓡∂ (n + 1)) k (piece hφ hφi r j) :=
    pieceIsManifold hφ hφi hφd hk hr
  exact contMDiff_chartedSpaceOfIsOpenEmbedding (isOpenEmbedding_pieceMap hφ hφi r)
    (exists_pieceMap hφ hφi r) (pieceDeck hφ hφi hφd hr) j

private theorem isLocalDiffeomorph_pieceMap {k : WithTop ℕ∞}
    [IsManifold (𝓡∂ (n + 1)) k X] (hφ : IsOpenEmbedding φ)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ) (hk : k ≤ ∞) (hr : 0 < r)
    (j : Bool) :
    letI := ballExteriorWithBoundaryChartedSpace hφ hφi hr
    letI : ∀ j, ChartedSpace (EuclideanHalfSpace (n + 1)) (piece hφ hφi r j) :=
      pieceChartedSpace hφ hφi hr
    IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k (pieceMap hφ hφi r j) := by
  let := ballExteriorWithBoundaryChartedSpace hφ hφi hr
  let : ∀ j, ChartedSpace (EuclideanHalfSpace (n + 1)) (piece hφ hφi r j) :=
    pieceChartedSpace hφ hφi hr
  let : ∀ j, IsManifold (𝓡∂ (n + 1)) k (piece hφ hφi r j) :=
    pieceIsManifold hφ hφi hφd hk hr
  exact isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding (isOpenEmbedding_pieceMap hφ hφi r)
    (exists_pieceMap hφ hφi r) (pieceDeck hφ hφi hφd hr) j

/-- The intrinsic boundary of the two-piece exterior is the original boundary together with the
radial sphere. -/
theorem boundary_ballExteriorWithBoundaryChartedSpace {k : WithTop ℕ∞}
    [IsManifold (𝓡∂ (n + 1)) k X] (hφ : IsOpenEmbedding φ)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) (hr : 0 < r) :
    letI := ballExteriorWithBoundaryChartedSpace hφ hφi hr
    (𝓡∂ (n + 1)).boundary (ballExterior φ r) = Subtype.val ⁻¹'
      ((𝓡∂ (n + 1)).boundary X ∪ φ '' sphere 0 r) := by
  let := ballExteriorWithBoundaryChartedSpace hφ hφi hr
  let : ∀ j, ChartedSpace (EuclideanHalfSpace (n + 1)) (piece hφ hφi r j) :=
    pieceChartedSpace hφ hφi hr
  let : ChartedSpace (EuclideanHalfSpace (n + 1)) (ballExterior (interiorLift φ hφi) r) :=
    (isOpenEmbedding_interiorLift hφ hφi).ballExteriorChartedSpace hr
  ext q
  obtain ⟨j, y, rfl⟩ := exists_pieceMap hφ hφi r q
  let : Nonempty (piece hφ hφi r j) := ⟨y⟩
  have hb : (𝓡∂ (n + 1)).IsBoundaryPoint y ↔
      (𝓡∂ (n + 1)).IsBoundaryPoint (pieceMap hφ hφi r j y) :=
    (isOpenEmbedding_pieceMap hφ hφi r j).toOpenPartialHomeomorph.isBoundaryPoint_iff
      (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) rfl (mem_univ y)
  change (𝓡∂ (n + 1)).IsBoundaryPoint (pieceMap hφ hφi r j y) ↔ _
  rw [← hb]
  cases j
  · have hv : (𝓡∂ (n + 1)).IsBoundaryPoint y ↔ (𝓡∂ (n + 1)).IsBoundaryPoint y.val :=
      (𝓡∂ (n + 1)).isBoundaryPoint_iff_isBoundaryPoint_val
    rw [hv]
    constructor
    · exact Or.inl
    · rintro (h | ⟨v, hv, hq⟩)
      · exact h
      · exact (y.property ⟨v, sphere_subset_closedBall hv, hq⟩).elim
  · change y ∈ (𝓡∂ (n + 1)).boundary (ballExterior (interiorLift φ hφi) r) ↔ _
    rw [(isOpenEmbedding_interiorLift hφ hφi).boundary_ballExteriorChartedSpace (n := n) hr]
    have hnb : y.val.val ∉ (𝓡∂ (n + 1)).boundary X :=
      ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 y.val.property
    constructor
    · rintro ⟨v, hv, hq⟩
      exact .inr ⟨v, hv, congrArg Subtype.val hq⟩
    · rintro (hx | ⟨v, hv, hq⟩)
      · exact (hnb hx).elim
      · exact ⟨v, hv, Subtype.ext hq⟩

/-- The exterior inclusion is `C^k` for the two-piece atlas. -/
theorem contMDiff_subtypeVal_ballExteriorWithBoundaryChartedSpace {k : WithTop ℕ∞}
    [IsManifold (𝓡∂ (n + 1)) k X] (hφ : IsOpenEmbedding φ)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ) (hk : k ≤ ∞) (hr : 0 < r) :
    letI := ballExteriorWithBoundaryChartedSpace hφ hφi hr
    ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k (Subtype.val : ballExterior φ r → X) := by
  let := ballExteriorWithBoundaryChartedSpace hφ hφi hr
  let : ∀ j, ChartedSpace (EuclideanHalfSpace (n + 1)) (piece hφ hφi r j) :=
    pieceChartedSpace hφ hφi hr
  let : ∀ j, IsManifold (𝓡∂ (n + 1)) k (piece hφ hφi r j) :=
    pieceIsManifold hφ hφi hφd hk hr
  rw [contMDiff_iff_chartedSpaceOfIsOpenEmbedding (isOpenEmbedding_pieceMap hφ hφi r)
    (exists_pieceMap hφ hφi r) (pieceDeck hφ hφi hφd hr)]
  intro j
  cases j
  · exact contMDiff_subtypeVal
  · exact (𝓡∂ (n + 1)).contMDiff_subtypeVal_interior.comp
      ((isOpenEmbedding_interiorLift hφ hφi).contMDiff_subtypeVal_ballExteriorChartedSpace
        (isLocalDiffeomorph_interiorLift hφ hφi hφd).contMDiff hr)

/-- An ambient boundary point, viewed in the intrinsic boundary of the exterior. -/
private def ballExteriorAmbientBoundaryPoint (hφ : IsOpenEmbedding φ)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) (hr : 0 < r) :
    letI := ballExteriorWithBoundaryChartedSpace hφ hφi hr
    (𝓡∂ (n + 1)).boundary X → (𝓡∂ (n + 1)).boundary (ballExterior φ r) := by
  let := ballExteriorWithBoundaryChartedSpace hφ hφi hr
  intro x
  have hx : (x : X) ∈ ambientPiece (n := n) hφ r := by
    rintro ⟨v, _, hvx⟩
    exact ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (hvx ▸ hφi ⟨v, rfl⟩) x.property
  refine ⟨pieceMap hφ hφi r false ⟨x, hx⟩, ?_⟩
  rw [boundary_ballExteriorWithBoundaryChartedSpace (k := 0) hφ hφi hr]
  exact Or.inl x.property

@[simp]
private theorem coe_ballExteriorAmbientBoundaryPoint (hφ : IsOpenEmbedding φ)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) (hr : 0 < r)
    (x : (𝓡∂ (n + 1)).boundary X) :
    (ballExteriorAmbientBoundaryPoint hφ hφi hr x : X) = x :=
  rfl

/-- A round-sphere point, viewed in the intrinsic boundary of the exterior. -/
private def ballExteriorRadialBoundaryPoint {k : WithTop ℕ∞} [IsManifold (𝓡∂ (n + 1)) k X]
    (hφ : IsOpenEmbedding φ) (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (_hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ) (_hk : k ≤ ∞) (hr : 0 < r) :
    letI := ballExteriorWithBoundaryChartedSpace hφ hφi hr
    sphere (0 : E) 1 → (𝓡∂ (n + 1)).boundary (ballExterior φ r) := by
  let := ballExteriorWithBoundaryChartedSpace hφ hφi hr
  intro u
  let hb := (isOpenEmbedding_interiorLift hφ hφi).isBicollar_sphereBicollar hr
  let : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  let z : piece hφ hφi r true := (hb.sideBoundaryPoint (n := n)
    (preimage_sphereBicollar_ballExterior
      (isOpenEmbedding_interiorLift hφ hφi).injective hr)
    ((isOpenEmbedding_interiorLift hφ hφi).isOpen_ballExterior_sdiff_range hr) u :
    ballExterior (interiorLift φ hφi) r)
  refine ⟨pieceMap hφ hφi r true z, ?_⟩
  rw [boundary_ballExteriorWithBoundaryChartedSpace (k := k) hφ hφi hr]
  refine Or.inr ⟨r • (u : E), ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_eq_of_mem_sphere u, mul_one,
      Real.norm_of_nonneg hr.le]
  · exact congrArg (fun w : (𝓡∂ (n + 1)).interior X ↦ (w : X))
      (hb.coe_sideBoundaryPoint (n := n)
        (preimage_sphereBicollar_ballExterior
          (isOpenEmbedding_interiorLift hφ hφi).injective hr)
        ((isOpenEmbedding_interiorLift hφ hφi).isOpen_ballExterior_sdiff_range hr) u).symm

@[simp]
private theorem coe_ballExteriorRadialBoundaryPoint {k : WithTop ℕ∞} [IsManifold (𝓡∂ (n + 1)) k X]
    (hφ : IsOpenEmbedding φ) (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ) (hk : k ≤ ∞) (hr : 0 < r)
    (u : sphere (0 : E) 1) :
    (ballExteriorRadialBoundaryPoint hφ hφi hφd hk hr u : X) = φ (r • (u : E)) := by
  let hb := (isOpenEmbedding_interiorLift hφ hφi).isBicollar_sphereBicollar hr
  let : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  change (hb.sideBoundaryPoint (n := n)
    (preimage_sphereBicollar_ballExterior
      (isOpenEmbedding_interiorLift hφ hφi).injective hr)
    ((isOpenEmbedding_interiorLift hφ hφi).isOpen_ballExterior_sdiff_range hr) u : X) = _
  exact congrArg (fun w : (𝓡∂ (n + 1)).interior X ↦ (w : X))
    (hb.coe_sideBoundaryPoint (n := n)
        (preimage_sphereBicollar_ballExterior
          (isOpenEmbedding_interiorLift hφ hφi).injective hr)
        ((isOpenEmbedding_interiorLift hφ hφi).isOpen_ballExterior_sdiff_range hr) u)

/-- The two canonical maps from the ambient boundary and round sphere into the exterior boundary. -/
private def ballExteriorBoundarySumMap {k : WithTop ℕ∞} [IsManifold (𝓡∂ (n + 1)) k X]
    (hφ : IsOpenEmbedding φ) (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ) (hk : k ≤ ∞) (hr : 0 < r) :
    letI := ballExteriorWithBoundaryChartedSpace hφ hφi hr
    (↥((𝓡∂ (n + 1)).boundary X) ⊕ sphere (0 : E) 1) →
      (𝓡∂ (n + 1)).boundary (ballExterior φ r) :=
  Sum.elim (ballExteriorAmbientBoundaryPoint hφ hφi hr)
    (ballExteriorRadialBoundaryPoint hφ hφi hφd hk hr)

private theorem injective_ballExteriorBoundarySumMap {k : WithTop ℕ∞}
    [IsManifold (𝓡∂ (n + 1)) k X] (hφ : IsOpenEmbedding φ)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ) (hk : k ≤ ∞) (hr : 0 < r) :
    letI := ballExteriorWithBoundaryChartedSpace hφ hφi hr
    Function.Injective (ballExteriorBoundarySumMap hφ hφi hφd hk hr) := by
  let := ballExteriorWithBoundaryChartedSpace hφ hφi hr
  have hdisj (x : (𝓡∂ (n + 1)).boundary X) (u : sphere (0 : E) 1) :
      (x : X) ≠ φ (r • (u : E)) := by
    intro hx
    exact ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (hφi ⟨r • (u : E), rfl⟩) (hx ▸ x.property)
  rintro (x | x) (y | y) h
  · have h' := congrArg (fun q : (𝓡∂ (n + 1)).boundary (ballExterior φ r) ↦ (q : X)) h
    change (x : X) = (y : X) at h'
    exact congrArg Sum.inl (Subtype.ext h')
  · have h' := congrArg (fun q : (𝓡∂ (n + 1)).boundary (ballExterior φ r) ↦ (q : X)) h
    simp only [ballExteriorBoundarySumMap, Sum.elim_inl, Sum.elim_inr,
      coe_ballExteriorAmbientBoundaryPoint, coe_ballExteriorRadialBoundaryPoint] at h'
    exact (hdisj x y h').elim
  · have h' := congrArg (fun q : (𝓡∂ (n + 1)).boundary (ballExterior φ r) ↦ (q : X)) h
    simp only [ballExteriorBoundarySumMap, Sum.elim_inl, Sum.elim_inr] at h'
    rw [coe_ballExteriorAmbientBoundaryPoint, coe_ballExteriorRadialBoundaryPoint] at h'
    exact (hdisj y x h'.symm).elim
  · have h' := congrArg (fun q : (𝓡∂ (n + 1)).boundary (ballExterior φ r) ↦ (q : X)) h
    simp only [ballExteriorBoundarySumMap, Sum.elim_inr] at h'
    simp only [coe_ballExteriorRadialBoundaryPoint] at h'
    exact congrArg Sum.inr (Subtype.ext (smul_right_injective E hr.ne' (hφ.injective h')))

private theorem surjective_ballExteriorBoundarySumMap {k : WithTop ℕ∞}
    [IsManifold (𝓡∂ (n + 1)) k X] (hφ : IsOpenEmbedding φ)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ) (hk : k ≤ ∞) (hr : 0 < r) :
    letI := ballExteriorWithBoundaryChartedSpace hφ hφi hr
    Function.Surjective (ballExteriorBoundarySumMap hφ hφi hφd hk hr) := by
  let := ballExteriorWithBoundaryChartedSpace hφ hφi hr
  let : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  let : ChartedSpace (EuclideanHalfSpace (n + 1)) (ballExterior (interiorLift φ hφi) r) :=
    (isOpenEmbedding_interiorLift hφ hφi).ballExteriorChartedSpace hr
  intro q
  have hq : q.val ∈ Subtype.val ⁻¹'
      ((𝓡∂ (n + 1)).boundary X ∪ φ '' sphere 0 r) := by
    rw [← boundary_ballExteriorWithBoundaryChartedSpace (k := k) hφ hφi hr]
    exact q.property
  rcases hq with hx | ⟨v, hv, hvx⟩
  · exact ⟨Sum.inl ⟨q.val.val, hx⟩, by
      apply Subtype.ext
      apply Subtype.ext
      rfl⟩
  · have hqi : q.val.val ∈ (𝓡∂ (n + 1)).interior X := hφi ⟨v, hvx⟩
    have hqe0 : q.val.val ∉ φ '' ball 0 r := by
      simpa only [mem_ballExterior] using q.val.property
    have hqe : (⟨q.val.val, hqi⟩ : (𝓡∂ (n + 1)).interior X) ∈
        ballExterior (interiorLift φ hφi) r := by
      rw [mem_ballExterior]
      rintro ⟨w, hw, hwq⟩
      exact hqe0 ⟨w, hw, congrArg Subtype.val hwq⟩
    let y : (𝓡∂ (n + 1)).boundary (ballExterior (interiorLift φ hφi) r) :=
      ⟨⟨⟨q.val.val, hqi⟩, hqe⟩, by
        rw [(isOpenEmbedding_interiorLift hφ hφi).boundary_ballExteriorChartedSpace
          (n := n) hr]
        exact ⟨v, hv, Subtype.ext hvx⟩⟩
    have hy : (y : ballExterior (interiorLift φ hφi) r) ∈ Subtype.val ⁻¹'
        (interiorLift φ hφi '' sphere 0 r) := by
      rw [← (isOpenEmbedding_interiorLift hφ hφi).boundary_ballExteriorChartedSpace
        (n := n) hr]
      exact y.property
    rw [← range_smul_coe_sphere hr, ← range_comp'] at hy
    obtain ⟨u, hu⟩ := hy
    refine ⟨Sum.inr u, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    simp only [ballExteriorBoundarySumMap, Sum.elim_inr]
    rw [coe_ballExteriorRadialBoundaryPoint]
    exact congrArg (fun w : (𝓡∂ (n + 1)).interior X ↦ (w : X)) hu

private theorem bijective_ballExteriorBoundarySumMap {k : WithTop ℕ∞}
    [IsManifold (𝓡∂ (n + 1)) k X] (hφ : IsOpenEmbedding φ)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ) (hk : k ≤ ∞) (hr : 0 < r) :
    letI := ballExteriorWithBoundaryChartedSpace hφ hφi hr
    Function.Bijective (ballExteriorBoundarySumMap hφ hφi hφd hk hr) :=
  ⟨injective_ballExteriorBoundarySumMap hφ hφi hφd hk hr,
    surjective_ballExteriorBoundarySumMap hφ hφi hφd hk hr⟩

private theorem contMDiff_ballExteriorBoundarySumMap {k : WithTop ℕ∞}
    [IsManifold (𝓡∂ (n + 1)) k X] (hφ : IsOpenEmbedding φ)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ) (hk : k ≤ ∞) (hr : 0 < r) :
    letI := ballExteriorWithBoundaryChartedSpace hφ hφi hr
    ContMDiff (𝓡 n) (𝓡 n) k (ballExteriorBoundarySumMap hφ hφi hφd hk hr) := by
  let := ballExteriorWithBoundaryChartedSpace hφ hφi hr
  let : ∀ j, ChartedSpace (EuclideanHalfSpace (n + 1)) (piece hφ hφi r j) :=
    pieceChartedSpace hφ hφi hr
  apply ContMDiff.sumElim
  · apply TauCeti.contMDiff_iff_comp_subtypeVal_boundary.2
    have hmem (x : (𝓡∂ (n + 1)).boundary X) :
        (x : X) ∈ ambientPiece (n := n) hφ r := by
      rintro ⟨v, _, hvx⟩
      exact ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (hvx ▸ hφi ⟨v, rfl⟩) x.property
    have ha : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) k
        (fun x : (𝓡∂ (n + 1)).boundary X ↦ (⟨x, hmem x⟩ : ambientPiece (n := n) hφ r)) :=
      (TauCeti.ContMDiff.subtypeVal_comp_iff (ambientPiece (n := n) hφ r) _).1
        TauCeti.contMDiff_subtypeVal_boundary
    exact (contMDiff_pieceMap hφ hφi hφd hk hr false).comp ha
  · apply TauCeti.contMDiff_iff_comp_subtypeVal_boundary.2
    let hb := (isOpenEmbedding_interiorLift hφ hφi).isBicollar_sphereBicollar hr
    let : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
    let : ChartedSpace (EuclideanHalfSpace (n + 1)) (ballExterior (interiorLift φ hφi) r) :=
      (isOpenEmbedding_interiorLift hφ hφi).ballExteriorChartedSpace hr
    have hs : IsLocalDiffeomorph (𝓡 n) (𝓡 n) k (hb.sideBoundaryPoint (n := n)
        (preimage_sphereBicollar_ballExterior
          (isOpenEmbedding_interiorLift hφ hφi).injective hr)
        ((isOpenEmbedding_interiorLift hφ hφi).isOpen_ballExterior_sdiff_range hr)) := fun u ↦
      hb.isLocalDiffeomorphAt_sideBoundaryPoint
        (isLocalDiffeomorph_sphereBicollar
          (isLocalDiffeomorph_interiorLift hφ hφi hφd) hk hr.ne') _ _ u
    exact (contMDiff_pieceMap hφ hφi hφd hk hr true).comp
      (TauCeti.contMDiff_subtypeVal_boundary.comp hs.contMDiff)


def boundarySumInverse {k : WithTop ℕ∞} [IsManifold (𝓡∂ (n + 1)) k X]
    (hφ : IsOpenEmbedding φ) (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ) (hk : k ≤ ∞) (hr : 0 < r) :
    letI := ballExteriorWithBoundaryChartedSpace hφ hφi hr
    (𝓡∂ (n + 1)).boundary (ballExterior φ r) ≃
      (↥((𝓡∂ (n + 1)).boundary X) ⊕ sphere (0 : E) 1) :=
  (Equiv.ofBijective (ballExteriorBoundarySumMap hφ hφi hφd hk hr)
    (bijective_ballExteriorBoundarySumMap hφ hφi hφd hk hr)).symm

def boundaryPiece (hφ : IsOpenEmbedding φ)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) (hr : 0 < r) (j : Bool) :
    letI := ballExteriorWithBoundaryChartedSpace hφ hφi hr
    TopologicalSpace.Opens ↥((𝓡∂ (n + 1)).boundary (ballExterior φ r)) := by
  let := ballExteriorWithBoundaryChartedSpace hφ hφi hr
  exact ⟨Subtype.val ⁻¹' range (pieceMap hφ hφi r j),
    (isOpenEmbedding_pieceMap hφ hφi r j).isOpen_range.preimage continuous_subtypeVal⟩

private theorem isBoundaryPoint_piece_of_mem_range (hφ : IsOpenEmbedding φ)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) (hr : 0 < r)
    {j : Bool} [Nonempty (piece hφ hφi r j)]
    (q : boundaryPiece hφ hφi hr j)
    (hq : q.val.val ∈ range (pieceMap hφ hφi r j)) :
    letI := ballExteriorWithBoundaryChartedSpace hφ hφi hr
    letI : ∀ j, ChartedSpace (EuclideanHalfSpace (n + 1)) (piece hφ hφi r j) :=
      pieceChartedSpace hφ hφi hr
    (𝓡∂ (n + 1)).IsBoundaryPoint
      (((isOpenEmbedding_pieceMap hφ hφi r j).toOpenPartialHomeomorph _).symm q.val.val) := by
  let := ballExteriorWithBoundaryChartedSpace hφ hφi hr
  let : ∀ j, ChartedSpace (EuclideanHalfSpace (n + 1)) (piece hφ hφi r j) :=
    pieceChartedSpace hφ hφi hr
  have hright := (isOpenEmbedding_pieceMap hφ hφi r j).toOpenPartialHomeomorph_right_inv _ hq
  have hb := (isOpenEmbedding_pieceMap hφ hφi r j).toOpenPartialHomeomorph.isBoundaryPoint_iff
    (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) rfl
      (mem_univ (((isOpenEmbedding_pieceMap hφ hφi r j).toOpenPartialHomeomorph _).symm q.val.val))
  have hb' : (𝓡∂ (n + 1)).IsBoundaryPoint
      (pieceMap hφ hφi r j (((isOpenEmbedding_pieceMap hφ hφi r j).toOpenPartialHomeomorph _).symm
        q.val.val)) := hright.symm ▸ q.val.property
  exact hb.2 hb' 

def ambientSection (hφ : IsOpenEmbedding φ)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) (hr : 0 < r)
    (x : (𝓡∂ (n + 1)).boundary X) :
    letI := ballExteriorWithBoundaryChartedSpace hφ hφi hr
    boundaryPiece hφ hφi hr false → (𝓡∂ (n + 1)).boundary X := by
  let := ballExteriorWithBoundaryChartedSpace hφ hφi hr
  let : Nonempty (piece hφ hφi r false) := by
    refine ⟨⟨x, ?_⟩⟩
    rintro ⟨v, _, hvx⟩
    exact ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (hvx ▸ hφi ⟨v, rfl⟩) x.property
  intro q
  have hright := (isOpenEmbedding_pieceMap hφ hφi r false).toOpenPartialHomeomorph_right_inv
    _ q.property
  have hz := isBoundaryPoint_piece_of_mem_range hφ hφi hr q q.property
  have hz' := (𝓡∂ (n + 1)).isBoundaryPoint_iff_isBoundaryPoint_val.1 hz
  have hz'' : (pieceMap hφ hφi r false
      (((isOpenEmbedding_pieceMap hφ hφi r false).toOpenPartialHomeomorph _).symm q.val.val) : X) ∈
      (𝓡∂ (n + 1)).boundary X := hz'
  rw [hright] at hz''
  exact ⟨q.val.val, hz''⟩

private theorem contMDiff_ambientSection {k : WithTop ℕ∞} [IsManifold (𝓡∂ (n + 1)) k X]
    (hφ : IsOpenEmbedding φ) (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ) (hk : k ≤ ∞) (hr : 0 < r)
    (x : (𝓡∂ (n + 1)).boundary X) :
    letI := ballExteriorWithBoundaryChartedSpace hφ hφi hr
    ContMDiff (𝓡 n) (𝓡 n) k (ambientSection hφ hφi hr x) := by
  let := ballExteriorWithBoundaryChartedSpace hφ hφi hr
  apply TauCeti.contMDiff_iff_comp_subtypeVal_boundary.2
  simpa only [ambientSection, Function.comp_def] using
    contMDiff_subtypeVal_ballExteriorWithBoundaryChartedSpace hφ hφi hφd hk hr |>.comp
      (TauCeti.contMDiff_subtypeVal_boundary.comp contMDiff_subtypeVal)

theorem boundarySumInverse_eq_ambient {k : WithTop ℕ∞} [IsManifold (𝓡∂ (n + 1)) k X]
    (hφ : IsOpenEmbedding φ) (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ) (hk : k ≤ ∞) (hr : 0 < r)
    (x : (𝓡∂ (n + 1)).boundary X) (q : boundaryPiece hφ hφi hr false) :
    letI := ballExteriorWithBoundaryChartedSpace hφ hφi hr
    boundarySumInverse hφ hφi hφd hk hr q = Sum.inl (ambientSection hφ hφi hr x q) := by
  let := ballExteriorWithBoundaryChartedSpace hφ hφi hr
  let : Nonempty (piece hφ hφi r false) := by
    refine ⟨⟨x, ?_⟩⟩
    rintro ⟨v, _, hvx⟩
    exact ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (hvx ▸ hφi ⟨v, rfl⟩) x.property
  apply (bijective_ballExteriorBoundarySumMap hφ hφi hφd hk hr).injective
  calc
    ballExteriorBoundarySumMap hφ hφi hφd hk hr (boundarySumInverse hφ hφi hφd hk hr q) = q :=
      (Equiv.ofBijective (ballExteriorBoundarySumMap hφ hφi hφd hk hr)
        (bijective_ballExteriorBoundarySumMap hφ hφi hφd hk hr)).apply_symm_apply q
    _ = ballExteriorBoundarySumMap hφ hφi hφd hk hr (Sum.inl (ambientSection hφ hφi hr x q)) := by
      apply Subtype.ext
      let z := ((isOpenEmbedding_pieceMap hφ hφi r false).toOpenPartialHomeomorph _).symm
        q.val.val
      have hp : pieceMap hφ hφi r false z =
          ballExteriorAmbientBoundaryPoint hφ hφi hr (ambientSection hφ hφi hr x q) := by
        apply Subtype.ext
        exact congrArg (fun z : ballExterior φ r ↦ (z : X))
          ((isOpenEmbedding_pieceMap hφ hφi r false).toOpenPartialHomeomorph_right_inv
            _ q.property)
      exact (isOpenEmbedding_pieceMap hφ hφi r false).toOpenPartialHomeomorph_right_inv
        _ q.property |>.symm.trans hp

def radialSection {k : WithTop ℕ∞} [IsManifold (𝓡∂ (n + 1)) k X]
    (hφ : IsOpenEmbedding φ) (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (_hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ) (_hk : k ≤ ∞) (hr : 0 < r)
    (u : sphere (0 : E) 1) :
    letI := ballExteriorWithBoundaryChartedSpace hφ hφi hr
    boundaryPiece hφ hφi hr true → sphere (0 : E) 1 := by
  let := ballExteriorWithBoundaryChartedSpace hφ hφi hr
  let hb := (isOpenEmbedding_interiorLift hφ hφi).isBicollar_sphereBicollar hr
  let : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  let s := hb.sideBoundaryPoint (n := n)
    (preimage_sphereBicollar_ballExterior
      (isOpenEmbedding_interiorLift hφ hφi).injective hr)
    ((isOpenEmbedding_interiorLift hφ hφi).isOpen_ballExterior_sdiff_range hr)
  let : ∀ j, ChartedSpace (EuclideanHalfSpace (n + 1)) (piece hφ hφi r j) :=
    pieceChartedSpace hφ hφi hr
  let : ChartedSpace (EuclideanHalfSpace (n + 1)) (ballExterior (interiorLift φ hφi) r) :=
    (isOpenEmbedding_interiorLift hφ hφi).ballExteriorChartedSpace hr
  letI : Nonempty (sphere (0 : E) 1) := ⟨u⟩
  letI : Nonempty (piece hφ hφi r true) :=
    ⟨(s u : ballExterior (interiorLift φ hφi) r)⟩
  intro q
  let z := ((isOpenEmbedding_pieceMap hφ hφi r true).toOpenPartialHomeomorph _).symm q.val.val
  exact Function.invFunOn s univ ⟨z, isBoundaryPoint_piece_of_mem_range hφ hφi hr q q.property⟩

private theorem contMDiff_radialSection {k : WithTop ℕ∞} [IsManifold (𝓡∂ (n + 1)) k X]
    (hφ : IsOpenEmbedding φ) (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ) (hk : k ≤ ∞) (hr : 0 < r)
    (u : sphere (0 : E) 1) :
    letI := ballExteriorWithBoundaryChartedSpace hφ hφi hr
    ContMDiff (𝓡 n) (𝓡 n) k (radialSection hφ hφi hφd hk hr u) := by
  let := ballExteriorWithBoundaryChartedSpace hφ hφi hr
  let hb := (isOpenEmbedding_interiorLift hφ hφi).isBicollar_sphereBicollar hr
  let : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  let hC := preimage_sphereBicollar_ballExterior
    (isOpenEmbedding_interiorLift hφ hφi).injective hr
  let hCo := (isOpenEmbedding_interiorLift hφ hφi).isOpen_ballExterior_sdiff_range hr
  let s := hb.sideBoundaryPoint (n := n) hC hCo
  let : ∀ j, ChartedSpace (EuclideanHalfSpace (n + 1)) (piece hφ hφi r j) :=
    pieceChartedSpace hφ hφi hr
  let : ∀ j, IsManifold (𝓡∂ (n + 1)) k (piece hφ hφi r j) :=
    pieceIsManifold hφ hφi hφd hk hr
  let : ChartedSpace (EuclideanHalfSpace (n + 1)) (ballExterior (interiorLift φ hφi) r) :=
    (isOpenEmbedding_interiorLift hφ hφi).ballExteriorChartedSpace hr
  let : Nonempty (sphere (0 : E) 1) := ⟨u⟩
  let : Nonempty (piece hφ hφi r true) := ⟨(s u : ballExterior (interiorLift φ hφi) r)⟩
  have hbij : Function.Bijective s := by
    refine ⟨?_, ?_⟩
    · intro v w h
      refine Subtype.ext (smul_right_injective E hr.ne' (hφ.injective ?_))
      exact congrArg (fun q : (𝓡∂ (n + 1)).boundary
        (ballExterior (interiorLift φ hφi) r) ↦ q.val.val.val) h
    · intro y
      have hy : (y : ballExterior (interiorLift φ hφi) r) ∈ Subtype.val ⁻¹'
          range (fun v : sphere (0 : E) 1 ↦ interiorLift φ hφi (r • (v : E))) := by
        rw [← hb.boundary_sideChartedSpace (n := n) hC hCo]
        exact y.property
      obtain ⟨v, hv⟩ := hy
      exact ⟨v, Subtype.ext (Subtype.ext hv)⟩
  have hloc : IsLocalDiffeomorph (𝓡 n) (𝓡 n) k s := fun v ↦
    hb.isLocalDiffeomorphAt_sideBoundaryPoint
      (isLocalDiffeomorph_sphereBicollar
        (isLocalDiffeomorph_interiorLift hφ hφi hφd) hk hr.ne') _ _ v
  have hinv : ContMDiff (𝓡 n) (𝓡 n) k (Function.invFunOn s univ) := by
    simpa only [image_univ, hbij.surjective.range_eq, contMDiffOn_univ] using
      (hloc.isLocalDiffeomorphOn univ).contMDiffOn_invFunOn isOpen_univ hbij.injective.injOn
  have hT : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) k
      (fun q : boundaryPiece hφ hφi hr true ↦
        ((isOpenEmbedding_pieceMap hφ hφi r true).toOpenPartialHomeomorph _).symm q.val.val) :=
    (contMDiffOn_symm_chartedSpaceOfIsOpenEmbedding (isOpenEmbedding_pieceMap hφ hφi r)
      (exists_pieceMap hφ hφi r) (pieceDeck hφ hφi hφd hr) true).comp_contMDiff
        (TauCeti.contMDiff_subtypeVal_boundary.comp contMDiff_subtypeVal) (fun q ↦ q.property)
  simpa only [radialSection, Function.comp_def] using
    hinv.comp (TauCeti.contMDiff_iff_comp_subtypeVal_boundary.2 hT)

theorem boundarySumInverse_eq_radial {k : WithTop ℕ∞} [IsManifold (𝓡∂ (n + 1)) k X]
    (hφ : IsOpenEmbedding φ) (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ) (hk : k ≤ ∞) (hr : 0 < r)
    (u : sphere (0 : E) 1) (q : boundaryPiece hφ hφi hr true) :
    letI := ballExteriorWithBoundaryChartedSpace hφ hφi hr
    boundarySumInverse hφ hφi hφd hk hr q = Sum.inr (radialSection hφ hφi hφd hk hr u q) := by
  let := ballExteriorWithBoundaryChartedSpace hφ hφi hr
  let hb := (isOpenEmbedding_interiorLift hφ hφi).isBicollar_sphereBicollar hr
  let : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  let s := hb.sideBoundaryPoint (n := n)
    (preimage_sphereBicollar_ballExterior
      (isOpenEmbedding_interiorLift hφ hφi).injective hr)
    ((isOpenEmbedding_interiorLift hφ hφi).isOpen_ballExterior_sdiff_range hr)
  let : Nonempty (sphere (0 : E) 1) := ⟨u⟩
  let : Nonempty (piece hφ hφi r true) :=
    ⟨(s u : ballExterior (interiorLift φ hφi) r)⟩
  let : ChartedSpace (EuclideanHalfSpace (n + 1)) (ballExterior (interiorLift φ hφi) r) :=
    (isOpenEmbedding_interiorLift hφ hφi).ballExteriorChartedSpace hr
  apply (bijective_ballExteriorBoundarySumMap hφ hφi hφd hk hr).injective
  calc
    ballExteriorBoundarySumMap hφ hφi hφd hk hr (boundarySumInverse hφ hφi hφd hk hr q) = q :=
      (Equiv.ofBijective (ballExteriorBoundarySumMap hφ hφi hφd hk hr)
        (bijective_ballExteriorBoundarySumMap hφ hφi hφd hk hr)).apply_symm_apply q
    _ = ballExteriorBoundarySumMap hφ hφi hφd hk hr
        (Sum.inr (radialSection hφ hφi hφd hk hr u q)) := by
      apply Subtype.ext
      let z := ((isOpenEmbedding_pieceMap hφ hφi r true).toOpenPartialHomeomorph _).symm q.val.val
      have hz := isBoundaryPoint_piece_of_mem_range hφ hφi hr q q.property
      obtain ⟨v, hv⟩ : ∃ v, s v = ⟨z, hz⟩ := by
        have hz' : z ∈ (𝓡∂ (n + 1)).boundary (ballExterior (interiorLift φ hφi) r) := hz
        rw [hb.boundary_sideChartedSpace (n := n)
          (preimage_sphereBicollar_ballExterior
            (isOpenEmbedding_interiorLift hφ hφi).injective hr)
          ((isOpenEmbedding_interiorLift hφ hφi).isOpen_ballExterior_sdiff_range hr)] at hz'
        obtain ⟨v, hv⟩ := hz'
        exact ⟨v, Subtype.ext (Subtype.ext hv)⟩
      have hp : pieceMap hφ hφi r true z =
          ballExteriorRadialBoundaryPoint hφ hφi hφd hk hr
            (radialSection hφ hφi hφd hk hr u q) := by
        apply Subtype.ext
        exact congrArg (fun z : (𝓡∂ (n + 1)).boundary (ballExterior (interiorLift φ hφi) r) ↦
          z.val.val.val) (Function.invFunOn_eq (f := s) ⟨v, mem_univ _, hv⟩).symm
      exact (isOpenEmbedding_pieceMap hφ hφi r true).toOpenPartialHomeomorph_right_inv
        _ q.property |>.symm.trans hp

/-- **The boundary of a ball exterior in a manifold with nonempty boundary.** It is the disjoint
union of the ambient boundary and the radial round sphere, with the two canonical inclusions. -/
def ballExteriorBoundarySumDiffeomorph {k : WithTop ℕ∞} [IsManifold (𝓡∂ (n + 1)) k X]
    (hX : Nonempty ((𝓡∂ (n + 1)).boundary X)) (hφ : IsOpenEmbedding φ)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ) (hk : k ≤ ∞) (hr : 0 < r) :
    letI := ballExteriorWithBoundaryChartedSpace hφ hφi hr
    (𝓡∂ (n + 1)).boundary (ballExterior φ r) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯
      (↥((𝓡∂ (n + 1)).boundary X) ⊕ Metric.sphere (0 : E) 1) := by
  let := ballExteriorWithBoundaryChartedSpace hφ hφi hr
  let : Nonempty ((𝓡∂ (n + 1)).boundary X) := hX
  refine ⟨boundarySumInverse hφ hφi hφd hk hr, ?_,
    contMDiff_ballExteriorBoundarySumMap hφ hφi hφd hk hr⟩
  intro q
  obtain ⟨x | u, rfl⟩ := (bijective_ballExteriorBoundarySumMap hφ hφi hφd hk hr).surjective q
  · have hx : (x : X) ∈ ambientPiece (n := n) hφ r := by
      rintro ⟨v, _, hvx⟩
      exact ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (hvx ▸ hφi ⟨v, rfl⟩) x.property
    let q0 : boundaryPiece hφ hφi hr false :=
      ⟨ballExteriorBoundarySumMap hφ hφi hφd hk hr (Sum.inl x),
        (mem_range_self (f := pieceMap hφ hφi r false) ⟨x, hx⟩)⟩
    have h := (ContMDiff.inl (M := (𝓡∂ (n + 1)).boundary X) (M' := sphere (0 : E) 1)).comp
      (contMDiff_ambientSection hφ hφi hφd hk hr x) |>.contMDiffAt (x := q0) |>.extend_subtypeVal
        (fun _ : (𝓡∂ (n + 1)).boundary (ballExterior φ r) ↦ Sum.inl x)
    have hEq : boundarySumInverse hφ hφi hφd hk hr =ᶠ[
        𝓝 (ballExteriorBoundarySumMap hφ hφi hφd hk hr (Sum.inl x))]
        Subtype.val.extend (Sum.inl ∘ ambientSection hφ hφi hr x)
          (fun _ : (𝓡∂ (n + 1)).boundary (ballExterior φ r) ↦ Sum.inl x) := by
      filter_upwards [(boundaryPiece hφ hφi hr false).isOpen.mem_nhds q0.property] with q hq
      rw [boundarySumInverse_eq_ambient hφ hφi hφd hk hr x ⟨q, hq⟩]
      exact (Subtype.val_injective.extend_apply (Sum.inl ∘ ambientSection hφ hφi hr x)
        (fun _ : (𝓡∂ (n + 1)).boundary (ballExterior φ r) ↦ Sum.inl x) ⟨q, hq⟩).symm
    exact h.congr_of_eventuallyEq hEq
  · let q0 : boundaryPiece hφ hφi hr true :=
      ⟨ballExteriorBoundarySumMap hφ hφi hφd hk hr (Sum.inr u), by
        change _ ∈ range (pieceMap hφ hφi r true)
        rw [range_pieceMap_true]
        exact hφi ⟨r • (u : E), rfl⟩⟩
    have h := (ContMDiff.inr (M := (𝓡∂ (n + 1)).boundary X) (M' := sphere (0 : E) 1)).comp
      (contMDiff_radialSection hφ hφi hφd hk hr u) |>.contMDiffAt (x := q0) |>.extend_subtypeVal
        (fun _ : (𝓡∂ (n + 1)).boundary (ballExterior φ r) ↦ Sum.inr u)
    have hEq : boundarySumInverse hφ hφi hφd hk hr =ᶠ[
        𝓝 (ballExteriorBoundarySumMap hφ hφi hφd hk hr (Sum.inr u))]
        Subtype.val.extend (Sum.inr ∘ radialSection hφ hφi hφd hk hr u)
          (fun _ : (𝓡∂ (n + 1)).boundary (ballExterior φ r) ↦ Sum.inr u) := by
      filter_upwards [(boundaryPiece hφ hφi hr true).isOpen.mem_nhds q0.property] with q hq
      rw [boundarySumInverse_eq_radial hφ hφi hφd hk hr u ⟨q, hq⟩]
      exact (Subtype.val_injective.extend_apply (Sum.inr ∘ radialSection hφ hφi hφd hk hr u)
        (fun _ : (𝓡∂ (n + 1)).boundary (ballExterior φ r) ↦ Sum.inr u) ⟨q, hq⟩).symm
    exact h.congr_of_eventuallyEq hEq

/-- On the left summand, the inverse is the original ambient boundary point. -/
@[simp]
theorem ballExteriorBoundarySumDiffeomorph_symm_apply_inl {k : WithTop ℕ∞}
    [IsManifold (𝓡∂ (n + 1)) k X] (hX : Nonempty ((𝓡∂ (n + 1)).boundary X))
    (hφ : IsOpenEmbedding φ) (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ) (hk : k ≤ ∞) (hr : 0 < r)
    (x : (𝓡∂ (n + 1)).boundary X) :
    letI := ballExteriorWithBoundaryChartedSpace hφ hφi hr
    ((ballExteriorBoundarySumDiffeomorph hX hφ hφi hφd hk hr).symm (Sum.inl x) : X) = x := by
  let := ballExteriorWithBoundaryChartedSpace hφ hφi hr
  change ((Equiv.ofBijective (ballExteriorBoundarySumMap hφ hφi hφd hk hr)
    (bijective_ballExteriorBoundarySumMap hφ hφi hφd hk hr)) (Sum.inl x) : X) = x
  have h := congrArg (fun q : (𝓡∂ (n + 1)).boundary (ballExterior φ r) ↦ (q : X))
    (Equiv.ofBijective_apply (ballExteriorBoundarySumMap hφ hφi hφd hk hr)
      (bijective_ballExteriorBoundarySumMap hφ hφi hφd hk hr) (Sum.inl x))
  exact h.trans (coe_ballExteriorAmbientBoundaryPoint hφ hφi hr x)

/-- On the right summand, the inverse is the radial point `φ (r • u)`. -/
@[simp]
theorem ballExteriorBoundarySumDiffeomorph_symm_apply_inr {k : WithTop ℕ∞}
    [IsManifold (𝓡∂ (n + 1)) k X] (hX : Nonempty ((𝓡∂ (n + 1)).boundary X))
    (hφ : IsOpenEmbedding φ) (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ) (hk : k ≤ ∞) (hr : 0 < r)
    (u : sphere (0 : E) 1) :
    letI := ballExteriorWithBoundaryChartedSpace hφ hφi hr
    ((ballExteriorBoundarySumDiffeomorph hX hφ hφi hφd hk hr).symm (Sum.inr u) : X) =
      φ (r • (u : E)) := by
  let := ballExteriorWithBoundaryChartedSpace hφ hφi hr
  change ((Equiv.ofBijective (ballExteriorBoundarySumMap hφ hφi hφd hk hr)
    (bijective_ballExteriorBoundarySumMap hφ hφi hφd hk hr)) (Sum.inr u) : X) = φ (r • (u : E))
  have h := congrArg (fun q : (𝓡∂ (n + 1)).boundary (ballExterior φ r) ↦ (q : X))
    (Equiv.ofBijective_apply (ballExteriorBoundarySumMap hφ hφi hφd hk hr)
      (bijective_ballExteriorBoundarySumMap hφ hφi hφd hk hr) (Sum.inr u))
  exact h.trans (coe_ballExteriorRadialBoundaryPoint hφ hφi hφd hk hr u)


/-- Forward characterization on the ambient open piece. -/
theorem ballExteriorBoundarySumDiffeomorph_apply_ambient {k : WithTop ℕ∞}
    [IsManifold (𝓡∂ (n + 1)) k X] (hφ : IsOpenEmbedding φ)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ) (hk : k ≤ ∞) (hr : 0 < r)
    (x : (𝓡∂ (n + 1)).boundary X) (q : boundaryPiece hφ hφi hr false) :
    letI := ballExteriorWithBoundaryChartedSpace hφ hφi hr
    ballExteriorBoundarySumDiffeomorph hX hφ hφi hφd hk hr q =
      Sum.inl (ambientSection hφ hφi hr x q) :=
  boundarySumInverse_eq_ambient hφ hφi hφd hk hr x q

/-- Forward characterization on the radial open piece. -/
theorem ballExteriorBoundarySumDiffeomorph_apply_radial {k : WithTop ℕ∞}
    [IsManifold (𝓡∂ (n + 1)) k X] (hφ : IsOpenEmbedding φ)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ) (hk : k ≤ ∞) (hr : 0 < r)
    (u : sphere (0 : E) 1) (q : boundaryPiece hφ hφi hr true) :
    letI := ballExteriorWithBoundaryChartedSpace hφ hφi hr
    ballExteriorBoundarySumDiffeomorph hX hφ hφi hφd hk hr q =
      Sum.inr (radialSection hφ hφi hφd hk hr u q) :=
  boundarySumInverse_eq_radial hφ hφi hφd hk hr u q

/-- The round-sphere component is nonempty. -/
theorem nonempty_ballExteriorBoundarySum_right {k : WithTop ℕ∞} [IsManifold (𝓡∂ (n + 1)) k X]
    (_hX : Nonempty ((𝓡∂ (n + 1)).boundary X)) (hφ : IsOpenEmbedding φ)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (_hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ) (_hk : k ≤ ∞) (hr : 0 < r) :
    letI := ballExteriorWithBoundaryChartedSpace hφ hφi hr
    Nonempty (sphere (0 : E) 1) := by
  let := ballExteriorWithBoundaryChartedSpace hφ hφi hr
  let : Nontrivial E := Module.nontrivial_of_finrank_eq_succ (R := ℝ) (M := E) (n := n)
    (by simpa using Fact.out)
  let : NontrivialTopology E := .of_exists_norm_ne_zero (by
    simpa only [norm_ne_zero_iff] using (exists_ne (0 : E)))
  exact TauCeti.instNonemptySphere 0

omit [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = n + 1)] [T2Space X] in
/-- The two summands are nonempty whenever the ambient boundary is nonempty. -/
theorem nonempty_ballExteriorBoundarySum {k : WithTop ℕ∞} [IsManifold (𝓡∂ (n + 1)) k X]
    (hX : Nonempty ((𝓡∂ (n + 1)).boundary X)) :
    Nonempty ((𝓡∂ (n + 1)).boundary X ⊕ sphere (0 : E) 1) := by
  exact hX.elim fun x ↦ ⟨Sum.inl x⟩

/-- The ambient and radial components have no common ambient value. -/
theorem ballExteriorBoundarySumDiffeomorph_symm_inl_ne_inr {k : WithTop ℕ∞}
    [IsManifold (𝓡∂ (n + 1)) k X] (hX : Nonempty ((𝓡∂ (n + 1)).boundary X))
    (hφ : IsOpenEmbedding φ) (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ) (hk : k ≤ ∞) (hr : 0 < r)
    (x : (𝓡∂ (n + 1)).boundary X) (u : sphere (0 : E) 1) :
    letI := ballExteriorWithBoundaryChartedSpace hφ hφi hr
    ((ballExteriorBoundarySumDiffeomorph hX hφ hφi hφd hk hr).symm (Sum.inl x) : X) ≠
      φ (r • (u : E)) := by
  let := ballExteriorWithBoundaryChartedSpace hφ hφi hr
  rw [ballExteriorBoundarySumDiffeomorph_symm_apply_inl]
  intro hx
  exact ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1
    (hφi ⟨r • (u : E), rfl⟩) (hx ▸ x.property)


end TauCeti
