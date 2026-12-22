/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.BallExterior
public import TauCeti.Geometry.Manifold.LocallyFlat.Smooth
import TauCeti.Geometry.Manifold.Immersion.Interior
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Immersion.ModelChange
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import all TauCeti.Geometry.Manifold.Boundary.BicollarSide
import all TauCeti.Geometry.Manifold.Boundary.BallExterior

/-!
# The exterior of a smooth coordinate ball is smoothly embedded

The inclusion of `TauCeti.ballExterior φ r` into its boundaryless ambient manifold is a `C^k`
smooth embedding. Its source is the half-space model `𝓡∂ (n + 1)`, so the corresponding local
flatness statement is relative: the image is flattened onto
`Set.range (𝓡∂ (n + 1)) ×ˢ {0}`, not onto a boundaryless Euclidean space.

At boundary points, the radial collar chart writes the inclusion as the sphere bicollar composed
with the standard half-line inclusion. At interior points, it is an ambient chart composed with
the inverse of `EuclideanHalfSpace.interiorEmbedding`. Both arguments work at every regularity,
including `k = 0`.

## Main results

* `Topology.IsOpenEmbedding.isSmoothEmbedding_subtypeVal_ballExteriorChartedSpace`: the inclusion
  is a smooth embedding.
* `Topology.IsOpenEmbedding.isSliceEmbedding_subtypeVal_ballExteriorChartedSpace`: the
  specialization of `TauCeti.IsSliceEmbedding.of_isSmoothEmbedding`, with slice
  `Set.range (𝓡∂ (n + 1)) ×ˢ {0}`. The ambient boundary is empty, while the intrinsic
  boundary is the sphere; no equality between those different sets is asserted.
* `TauCeti.isSmoothEmbedding_subtypeVal_ballExterior_id_euclidean_zero` and
  `TauCeti.nonempty_ballExterior_id_euclidean`: a concrete identity-chart example and an explicit
  point of its exterior.
-/

public section

noncomputable section

open Set Metric Topology Manifold
open scoped Manifold ContDiff

namespace TauCeti

private theorem isImmersionAtOfComplement_modelWithCorners
    {𝕜 E H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) (k : ℕ∞ω) (x : H) :
    IsImmersionAtOfComplement PUnit I 𝓘(𝕜, E) k I x :=
  .mk_of_continuousAt_of_extChartAt I.continuous.continuousAt (.prodUnique ..)
    (by simp [Function.comp_def, chartAt_self_eq])

private theorem isImmersionAt_of_isLocalDiffeomorphAt_of_isInteriorPoint
    {𝕜 E H G M N : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E]
    [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E G}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
    {k : ℕ∞ω} [IsManifold I k M] [IsManifold J k N]
    {g : M → N} {x : M} (hg : IsLocalDiffeomorphAt I J k g x)
    (hx : I.IsInteriorPoint x) (hgx : J.IsInteriorPoint (g x)) :
    IsImmersionAt I J k g x := by
  have hsource : IsLocalDiffeomorphAt 𝓘(𝕜, E) I k (extChartAt I x).symm
      (extChartAt I x x) := isLocalDiffeomorphAt_extChartAt_symm
    ((ModelWithCorners.isInteriorPoint_iff (I := I)).mp hx)
  have htarget : IsLocalDiffeomorphAt J 𝓘(𝕜, E) k (extChartAt J (g x)) (g x) :=
    isLocalDiffeomorphAt_extChartAt (mem_extChartAt_source (g x))
      ((ModelWithCorners.isInteriorPoint_iff (I := J)).mp hgx)
  have hcomp : IsLocalDiffeomorphAt I 𝓘(𝕜, E) k (extChartAt J (g x) ∘ g) x :=
    IsLocalDiffeomorphAt.comp (hf := hg) (hg := htarget)
  have hw : IsLocalDiffeomorphAt 𝓘(𝕜, E) 𝓘(𝕜, E) k
      (writtenInExtChartAt I J x g) (extChartAt I x x) := by
    have h : IsLocalDiffeomorphAt 𝓘(𝕜, E) 𝓘(𝕜, E) k
        ((extChartAt J (g x) ∘ g) ∘ (extChartAt I x).symm) (extChartAt I x x) :=
      IsLocalDiffeomorphAt.comp (hf := hsource) (hg := by rwa [extChartAt_to_inv])
    exact h
  have hi : IsImmersionAt 𝓘(𝕜, E) 𝓘(𝕜, E) k
      (writtenInExtChartAt I J x g) (extChartAt I x x) := by
    have h := isImmersionAt_comp_isLocalDiffeomorphAt (f := @id E) hw
      ((Manifold.IsImmersion.id (I := 𝓘(𝕜, E)) (M := E) (n := k)).isImmersionAt _)
    simpa only [Function.id_comp] using h
  exact (IsImmersionAtOfComplement.of_writtenInExtChartAt_of_isInteriorPoint
    hg.contMDiffAt.continuousAt hx hgx hi.isImmersionAtOfComplement_complement).isImmersionAt


section BallExterior

variable {E X : Type*} [NormedAddCommGroup E] [TopologicalSpace X]
  {φ : E → X} {r : ℝ} {n : ℕ} [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = n + 1)] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) X]

private def sphereBicollarCoord (φ : E → X) (r : ℝ)
    (q : sphere (0 : E) 1 × EuclideanSpace ℝ (Fin 1)) : X :=
  sphereBicollar φ r (q.1, (PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ) q.2)

omit [T2Space X] in
private theorem isLocalDiffeomorph_sphereBicollarCoord {k : WithTop ℕ∞}
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡 (n + 1)) k φ) (hk : k ≤ ∞) (hr : r ≠ 0) :
    IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) (𝓡 (n + 1)) k
      (sphereBicollarCoord φ r) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have : IsManifold (𝓡 n) k (sphere (0 : E) 1) := .of_le le_top
  let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ
  have he : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ) k e := fun q => by
    simpa using (e.toPartialDiffeomorph (n := k)).isLocalDiffeomorphAt _ _ _
      (x := q) (by simp)
  have hp := IsLocalDiffeomorph.prodMap
    (Diffeomorph.refl (𝓡 n) (sphere (0 : E) 1) k).isLocalDiffeomorph he
  exact fun q => IsLocalDiffeomorphAt.comp (hf := hp q)
    (hg := isLocalDiffeomorph_sphereBicollar hφd hk hr _)

omit [T2Space X] in
private theorem injective_sphereBicollarCoord (hφ : IsOpenEmbedding φ) (hr : 0 < r) :
    Function.Injective (sphereBicollarCoord φ r) := by
  let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ
  have hb := (hφ.isBicollar_sphereBicollar hr).isOpenEmbedding.injective
  intro q q' hqq'
  have h := hb hqq'
  have h1 : q.1 = q'.1 := congrArg (fun z : sphere (0 : E) 1 × ℝ => z.1) h
  have h2 : q.2 = q'.2 := e.injective (congrArg (fun z : sphere (0 : E) 1 × ℝ => z.2) h)
  exact Prod.ext h1 h2

omit [T2Space X] in
private theorem isImmersionAt_sphereBicollar_normalCoord {k : WithTop ℕ∞}
    [IsManifold (𝓡 (n + 1)) k X] (hφ : IsOpenEmbedding φ)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡 (n + 1)) k φ) (hk : k ≤ ∞) (hr : 0 < r)
    (p : sphere (0 : E) 1 × EuclideanHalfSpace 1) :
    IsImmersionAt ((𝓡 n).prod (𝓡∂ 1)) (𝓡 (n + 1)) k
      (fun q : sphere (0 : E) 1 × EuclideanHalfSpace 1 ↦
        sphereBicollar φ r (q.1, q.2.val 0)) p := by
  let ν : sphere (0 : E) 1 × EuclideanHalfSpace 1 →
      sphere (0 : E) 1 × EuclideanSpace ℝ (Fin 1) := Prod.map id (𝓡∂ 1)
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have : IsManifold (𝓡 n) k (sphere (0 : E) 1) := .of_le le_top
  have hid : IsImmersionAtOfComplement PUnit.{1} (𝓡 n) (𝓡 n) k id p.1 :=
    IsImmersionOfComplement.id p.1
  have hnormal : IsImmersionAtOfComplement PUnit.{1} (𝓡∂ 1)
      𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) k (𝓡∂ 1) p.2 :=
    isImmersionAtOfComplement_modelWithCorners (𝓡∂ 1) k p.2
  have hν : IsImmersionAt ((𝓡 n).prod (𝓡∂ 1))
      ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) k ν p :=
    (hid.prodMap hnormal).isImmersionAt
  let hb := isLocalDiffeomorph_sphereBicollarCoord hφd hk hr.ne'
  let D := hb.diffeomorphOfInjective (injective_sphereBicollarCoord hφ hr)
  have hB : EuclideanHalfSpace.collarAmbientEquiv n ''
      range ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) = range (𝓡 (n + 1)) := by
    rw [((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))).range_eq_univ,
      (𝓡 (n + 1)).range_eq_univ]
    exact image_univ_of_surjective (EuclideanHalfSpace.collarAmbientEquiv n).surjective
  have hiD := isImmersionAt_diffeomorph_comp_of_image_range_eq
    (EuclideanHalfSpace.collarAmbientEquiv n) hB D le_rfl hν
  have hi := isImmersionAt_isLocalDiffeomorphAt_comp
    (k := Subtype.val) (f := D ∘ ν) (isLocalDiffeomorph_subtype_val _) hiD
  refine hi.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  simp only [Function.comp_apply, D, IsLocalDiffeomorph.coe_diffeomorphOfInjective_apply]
  rfl

omit [T2Space X] in
private theorem isImmersionAt_sphereBicollar_collarChart_symm {k : WithTop ℕ∞}
    [IsManifold (𝓡 (n + 1)) k X] (hφ : IsOpenEmbedding φ)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡 (n + 1)) k φ) (hk : k ≤ ∞) (hr : 0 < r)
    (y : sphere (0 : E) 1) (z : EuclideanHalfSpace (n + 1))
    (hz : z ∈ (IsBicollar.collarChart (preimage_sphereBicollar_ballExterior hφ.injective hr)
      (hφ.isBicollar_sphereBicollar hr) y).target) :
    IsImmersionAt (𝓡∂ (n + 1)) (𝓡 (n + 1)) k
      (Subtype.val ∘ (IsBicollar.collarChart
        (preimage_sphereBicollar_ballExterior hφ.injective hr)
        (hφ.isBicollar_sphereBicollar hr) y).symm) z := by
  let hb := hφ.isBicollar_sphereBicollar hr
  let hC := preimage_sphereBicollar_ballExterior hφ.injective hr
  let cd := EuclideanHalfSpace.collarDiffeomorph (k := k) n
  let ψ := chartAt (EuclideanSpace ℝ (Fin n)) y
  let σ : EuclideanSpace ℝ (Fin n) × EuclideanHalfSpace 1 →
      sphere (0 : E) 1 × EuclideanHalfSpace 1 := Prod.map ψ.symm id
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have : IsManifold (𝓡 n) k (sphere (0 : E) 1) := .of_le le_top
  have hz1 : (cd.symm z).1 ∈ ψ.target := IsBicollar.mem_collarChart_target hb hC y hz
  have hψ : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) k ψ.symm (cd.symm z).1 :=
    ψ.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y) hz1
  have hσ : IsLocalDiffeomorphAt ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) k σ
      (cd.symm z) := hψ.prodMap
    ((Diffeomorph.refl (𝓡∂ 1) _ k).isLocalDiffeomorph (cd.symm z).2)
  have hi := isImmersionAt_comp_isLocalDiffeomorphAt hσ
    (isImmersionAt_sphereBicollar_normalCoord hφ hφd hk hr (σ (cd.symm z)))
  let A := (EuclideanHalfSpace.exists_continuousLinearEquiv_image_range_prod n).choose
  have hA := (EuclideanHalfSpace.exists_continuousLinearEquiv_image_range_prod n).choose_spec
  have hA' : A.symm '' range (𝓡∂ (n + 1)) = range ((𝓡 n).prod (𝓡∂ 1)) := by
    rw [← hA, ← image_comp]
    simp [A]
  have hi' := isImmersionAt_comp_diffeomorph_of_image_range_eq A.symm hA' cd.symm le_rfl hi
  refine hi'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
  simp only [Function.comp_apply, IsBicollar.collarChart_symm_apply,
    IsBicollar.coe_collarPiece, cd, σ, ψ, Prod.map, id_eq,
    EuclideanHalfSpace.collarDiffeomorph_symm_apply_fst,
    EuclideanHalfSpace.collarDiffeomorph_symm_apply_snd_apply_zero]


private theorem isImmersionAt_subtypeVal_ballExterior_of_mem_range {k : WithTop ℕ∞}
    [IsManifold (𝓡 (n + 1)) k X] (hφ : IsOpenEmbedding φ)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡 (n + 1)) k φ) (hk : k ≤ ∞) (hr : 0 < r)
    {x : ballExterior φ r}
    (hx : (x : X) ∈ range fun u : sphere (0 : E) 1 ↦ φ (r • (u : E))) :
    letI := hφ.ballExteriorChartedSpace (n := n) hr
    IsImmersionAt (𝓡∂ (n + 1)) (𝓡 (n + 1)) k Subtype.val x := by
  let := hφ.ballExteriorChartedSpace (n := n) hr
  let := hφ.isManifold_ballExteriorChartedSpace hφd hk hr
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have hCo : IsOpen (ballExterior φ r \
      range fun u : sphere (0 : E) 1 ↦ φ (r • (u : E))) := by
    rw [range_comp' φ, range_smul_coe_sphere hr, ballExterior_sdiff_image_sphere]
    exact ((isCompact_closedBall 0 r).image hφ.continuous).isClosed.isOpen_compl
  let hb := hφ.isBicollar_sphereBicollar hr
  let hC := preimage_sphereBicollar_ballExterior hφ.injective hr
  let y := hx.choose
  have hy : (x : X) = φ (r • (y : E)) := hx.choose_spec.symm
  let e := IsBicollar.collarChart (n := n) hC hb y
  have hxs : x ∈ e.source := (IsBicollar.collarChart_spec (n := n) hb hC y hy).1
  have hchart : chartAt (EuclideanHalfSpace (n + 1)) x = e := by
    change (hφ.ballExteriorChartedSpace (n := n) hr).chartAt x = e
    unfold Topology.IsOpenEmbedding.ballExteriorChartedSpace
    change IsBicollar.sideChart hb hC hCo x = e
    rw [IsBicollar.sideChart, dite_eq_left hx]
  have hz : e x ∈ e.target := e.map_source hxs
  have hi := isImmersionAt_sphereBicollar_collarChart_symm hφ hφd hk hr y (e x) hz
  have heAtlas : e ∈ IsManifold.maximalAtlas (𝓡∂ (n + 1)) k (ballExterior φ r) := by
    rw [← hchart]
    exact IsManifold.chart_mem_maximalAtlas x
  have he := e.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas heAtlas hz
  have hi' := (isImmersionAt_comp_isLocalDiffeomorphAt_iff he).1 hi
  rwa [e.left_inv hxs] at hi'


omit [Fact (Module.finrank ℝ E = n + 1)] [T2Space X] in
private theorem isImmersionAt_ballExterior_interiorChart_symm {k : WithTop ℕ∞}
    [IsManifold (𝓡 (n + 1)) k X] {x : ballExterior φ r}
    (hx : (x : X) ∉ range fun u : sphere (0 : E) 1 ↦ φ (r • (u : E)))
    (hCo : IsOpen (ballExterior φ r \ range fun u : sphere (0 : E) 1 ↦ φ (r • (u : E))))
    (hz : IsBicollar.interiorChart (n := n) hCo x hx x ∈
      (IsBicollar.interiorChart (n := n) hCo x hx).target) :
    IsImmersionAt (𝓡∂ (n + 1)) (𝓡 (n + 1)) k
      (Subtype.val ∘ (IsBicollar.interiorChart (n := n) hCo x hx).symm)
      (IsBicollar.interiorChart (n := n) hCo x hx x) := by
  let e := IsBicollar.interiorChart (n := n) hCo x hx
  obtain ⟨hz0, hzt, -⟩ := IsBicollar.mem_interiorChart_target hCo x hx hz
  let Θ := (EuclideanHalfSpace.isOpenEmbedding_interiorEmbedding n).toOpenPartialHomeomorph
    (EuclideanHalfSpace.interiorEmbedding n)
  let ψ := chartAt (EuclideanSpace ℝ (Fin (n + 1))) (x : X)
  let g := ψ.symm ∘ Θ.symm
  have hΘ : ContMDiffOn (𝓡 (n + 1)) (𝓡∂ (n + 1)) k Θ Θ.source :=
    EuclideanHalfSpace.contMDiff_interiorEmbedding n |>.contMDiffOn
  have hΘs : ContMDiffOn (𝓡∂ (n + 1)) (𝓡 (n + 1)) k Θ.symm Θ.target :=
    EuclideanHalfSpace.contMDiffOn_interiorEmbedding_symm_target n
  have hzΘ : e x ∈ Θ.target := by
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_target,
      EuclideanHalfSpace.range_interiorEmbedding]
    exact hz0
  have hΘd : IsLocalDiffeomorphAt (𝓡∂ (n + 1)) (𝓡 (n + 1)) k Θ.symm (e x) :=
    Θ.isLocalDiffeomorphAt_symm_of_contMDiffOn hΘ hΘs hzΘ
  have hψ : IsLocalDiffeomorphAt (𝓡 (n + 1)) (𝓡 (n + 1)) k ψ.symm (Θ.symm (e x)) :=
    ψ.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (x : X)) hzt
  have hg : IsLocalDiffeomorphAt (𝓡∂ (n + 1)) (𝓡 (n + 1)) k g (e x) :=
    IsLocalDiffeomorphAt.comp (hf := hΘd) (hg := hψ)
  have hzi : (𝓡∂ (n + 1)).IsInteriorPoint (e x) := by
    rw [ModelWithCorners.IsInteriorPoint, interior_range_modelWithCornersEuclideanHalfSpace]
    exact hz0
  have hi := isImmersionAt_of_isLocalDiffeomorphAt_of_isInteriorPoint hg hzi
    BoundarylessManifold.isInteriorPoint
  have hieq : (Subtype.val ∘ e.symm) =ᶠ[𝓝 (e x)] g := by
    refine Filter.eventually_of_mem (e.open_target.mem_nhds hz) fun w hw => ?_
    exact (IsBicollar.mem_interiorChart_target hCo x hx hw).2.2
  exact hi.congr_of_eventuallyEq hieq.symm

private theorem isImmersionAt_subtypeVal_ballExterior_of_notMem_range {k : WithTop ℕ∞}
    [IsManifold (𝓡 (n + 1)) k X] (hφ : IsOpenEmbedding φ)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡 (n + 1)) k φ) (hk : k ≤ ∞) (hr : 0 < r)
    {x : ballExterior φ r}
    (hx : (x : X) ∉ range fun u : sphere (0 : E) 1 ↦ φ (r • (u : E))) :
    letI := hφ.ballExteriorChartedSpace (n := n) hr
    IsImmersionAt (𝓡∂ (n + 1)) (𝓡 (n + 1)) k Subtype.val x := by
  let := hφ.ballExteriorChartedSpace (n := n) hr
  let := hφ.isManifold_ballExteriorChartedSpace hφd hk hr
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have hCo : IsOpen (ballExterior φ r \
      range fun u : sphere (0 : E) 1 ↦ φ (r • (u : E))) := by
    rw [range_comp' φ, range_smul_coe_sphere hr, ballExterior_sdiff_image_sphere]
    exact ((isCompact_closedBall 0 r).image hφ.continuous).isClosed.isOpen_compl
  let e := IsBicollar.interiorChart (n := n) hCo x hx
  have hxs : x ∈ e.source := (IsBicollar.interiorChart_spec hCo x hx).1
  have hz : e x ∈ e.target := e.map_source hxs
  have hchart : chartAt (EuclideanHalfSpace (n + 1)) x = e := by
    change (hφ.ballExteriorChartedSpace (n := n) hr).chartAt x = e
    unfold Topology.IsOpenEmbedding.ballExteriorChartedSpace
    change IsBicollar.sideChart (hφ.isBicollar_sphereBicollar hr)
      (preimage_sphereBicollar_ballExterior hφ.injective hr) hCo x = e
    rw [IsBicollar.sideChart, dite_eq_right hx]
  have hi := isImmersionAt_ballExterior_interiorChart_symm (k := k) hx hCo hz
  have heAtlas : e ∈ IsManifold.maximalAtlas (𝓡∂ (n + 1)) k (ballExterior φ r) := by
    rw [← hchart]
    exact IsManifold.chart_mem_maximalAtlas x
  have he := e.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas heAtlas hz
  have hi' := (isImmersionAt_comp_isLocalDiffeomorphAt_iff he).1 hi
  rwa [e.left_inv hxs] at hi'



end BallExterior


end TauCeti

namespace Topology.IsOpenEmbedding

variable {E X : Type*} [NormedAddCommGroup E] [TopologicalSpace X]
  {φ : E → X} {r : ℝ} {n : ℕ} [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = n + 1)] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) X]

/-- The inclusion of the exterior of a smooth coordinate ball into its boundaryless ambient
manifold is a `C^k` smooth embedding, with its intrinsic half-space manifold structure. -/
theorem isSmoothEmbedding_subtypeVal_ballExteriorChartedSpace {k : WithTop ℕ∞}
    [IsManifold (𝓡 (n + 1)) k X] (hφ : IsOpenEmbedding φ)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡 (n + 1)) k φ) (hk : k ≤ ∞) (hr : 0 < r) :
    letI := hφ.ballExteriorChartedSpace (n := n) hr
    Manifold.IsSmoothEmbedding (𝓡∂ (n + 1)) (𝓡 (n + 1)) k
      (Subtype.val : TauCeti.ballExterior φ r → X) := by
  let := hφ.ballExteriorChartedSpace (n := n) hr
  let := hφ.isManifold_ballExteriorChartedSpace hφd hk hr
  refine ⟨?_, IsEmbedding.subtypeVal⟩
  rw [TauCeti.isImmersion_iff_forall_isImmersionAt]
  intro x
  by_cases hx : (x : X) ∈ range fun u : sphere (0 : E) 1 ↦ φ (r • (u : E))
  · exact TauCeti.isImmersionAt_subtypeVal_ballExterior_of_mem_range hφ hφd hk hr hx
  · exact TauCeti.isImmersionAt_subtypeVal_ballExterior_of_notMem_range hφ hφd hk hr hx

/-- The ball-exterior inclusion has the relative slice normal form for a source with boundary.
The ambient model is boundaryless; the slice is cut down to the range of the half-space source
model. In particular, this does not identify the intrinsic boundary sphere with the empty
preimage of the ambient boundary. -/
theorem isSliceEmbedding_subtypeVal_ballExteriorChartedSpace {k : WithTop ℕ∞}
    [IsManifold (𝓡 (n + 1)) k X] (hφ : IsOpenEmbedding φ)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡 (n + 1)) k φ) (hk : k ≤ ∞) (hr : 0 < r) :
    letI := hφ.ballExteriorChartedSpace (n := n) hr
    let h := hφ.isSmoothEmbedding_subtypeVal_ballExteriorChartedSpace hφd hk hr
    TauCeti.IsSliceEmbedding (Set.range (𝓡∂ (n + 1)) ×ˢ
      ({0} : Set h.isImmersion.complement)) (Subtype.val : TauCeti.ballExterior φ r → X) := by
  let := hφ.ballExteriorChartedSpace (n := n) hr
  exact TauCeti.IsSliceEmbedding.of_isSmoothEmbedding
    (hφ.isSmoothEmbedding_subtypeVal_ballExteriorChartedSpace hφd hk hr)

end Topology.IsOpenEmbedding


namespace TauCeti

/-- The exterior of the unit ball in Euclidean space is nonempty; the vector of norm two in
any coordinate direction is a witness. -/
theorem nonempty_ballExterior_id_euclidean (n : ℕ) :
    Nonempty (ballExterior (id : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  let v : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 2
  have hnorm : ‖v‖ = 2 := by norm_num [v, PiLp.norm_single]
  have hv : v ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
    rw [mem_ball, dist_zero_right, hnorm]
    norm_num
  refine ⟨⟨v, ?_⟩⟩
  rw [ballExterior_id]
  exact hv

/-- Concrete non-vacuity check: the identity coordinate chart on Euclidean space, at `C^0`
regularity and radius one, satisfies the hypotheses and gives a smooth embedding of its ball
exterior. -/
theorem isSmoothEmbedding_subtypeVal_ballExterior_id_euclidean_zero (n : ℕ) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
    let hφ : IsOpenEmbedding (id : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1))) := IsOpenEmbedding.id
    letI := hφ.ballExteriorChartedSpace (n := n) (r := 1) zero_lt_one
    Manifold.IsSmoothEmbedding (𝓡∂ (n + 1)) (𝓡 (n + 1)) 0
      (Subtype.val : ballExterior (id : EuclideanSpace ℝ (Fin (n + 1)) →
        EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  let hφ : IsOpenEmbedding (id : EuclideanSpace ℝ (Fin (n + 1)) →
    EuclideanSpace ℝ (Fin (n + 1))) := IsOpenEmbedding.id
  let := hφ.ballExteriorChartedSpace (n := n) (r := 1) zero_lt_one
  exact hφ.isSmoothEmbedding_subtypeVal_ballExteriorChartedSpace
    (Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) _ 0).isLocalDiffeomorph
    (by simp) zero_lt_one

end TauCeti
