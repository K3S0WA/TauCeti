/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Bordism.Relative.Basic
public import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Geometry.Manifold.Bordism.Relative.Sublevel
import TauCeti.Geometry.Manifold.Boundary.Collar.Existence
import TauCeti.Geometry.Manifold.Boundary.Collar.Extend
import TauCeti.Geometry.Manifold.Gluing.Boundary.Double.Basic
import TauCeti.Geometry.Manifold.Gluing.Boundary.RegularValue
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Sum
import TauCeti.Geometry.Manifold.SmoothEmbedding.CodimensionZero
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The rounded cylinder

Homotopic relative cycles are relatively bordant (`TauCeti.RelBordism.nonempty_of_homotopy`). In
particular there is a relative bordism from a relative cycle to itself
(`TauCeti.RelBordism.nonempty_refl`).

The cylinder `M × [-1, 1]` on a manifold `M` with boundary has corners along `∂M × {-1, 1}`. Instead
of rounding them we cut out a manifold with smooth boundary near the cylinder. The manifold `M` lies
with codimension zero in a closed manifold `P`, its double, which has a retraction `ρ` onto `M` and
a smooth function `β ≥ 0` which is zero near `M`, such that `ρ` sends the points of `{β ≤ 1}`
outside `M` to `∂M` (`TauCeti.RelBordismCycle.exists_closed_hull`). The bordism is the sublevel
`τ² + β y ≤ 1` in `P × ℝ`. Its boundary contains `M × {-1, 1}`, and `ρ` sends the rest to `∂M`.
The construction allows different cycles at the two ends
(`TauCeti.RelBordism.nonempty_of_rounded_cylinder`).

## Main results

* `TauCeti.RelBordismCycle.exists_depth_push`: a smooth function on a relative cycle `M` which
  detects a collar of `∂M`, and a homotopy which pushes this collar to `∂M`.
* `TauCeti.RelBordismCycle.exists_closed_hull`: the closed manifold `P` around `M`.
* `TauCeti.RelBordism.nonempty_of_rounded_cylinder`: a sublevel in `P × ℝ` as a relative bordism.
* `TauCeti.RelBordism.nonempty_of_homotopy`: homotopic relative cycles are relatively bordant.

## References

* P. E. Conner, E. E. Floyd, *Differentiable Periodic Maps*, Springer (1964), Chapter I, §4.
-/

public section

open Function Set Topology Manifold
open scoped Manifold ContDiff

universe u v

namespace TauCeti

variable {X : Type v} [TopologicalSpace X] {A : Set X}

/-- Two maps on `M` which agree on `∂M` define a map on the double of `M`. -/
private theorem BoundaryDouble.exists_continuousMap {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {Y : Type*} [TopologicalSpace Y] (f g : C(M, Y))
    (h : ∀ x ∈ (𝓡∂ (n + 1)).boundary M, f x = g x) :
    ∃ F : C(BoundaryDouble n M, Y), (∀ x, F (inl x) = f x) ∧ ∀ x, F (inr x) = g x := by
  let F := BoundaryPushout.desc (Homeomorph.refl _) f g fun x ↦ h x x.property
  exact ⟨F,
    fun x ↦ (congrArg F (congrFun inl_eq_pushout_inl x)).trans (BoundaryPushout.desc_inl ..),
    fun x ↦ (congrArg F (congrFun inr_eq_pushout_inr x)).trans (BoundaryPushout.desc_inr ..)⟩

namespace RelBordismCycle

/-- **A depth function and a push to the boundary.** A relative cycle `M` has a smooth function
`α ≥ 0`, which vanishes near `∂M` and has regular value `1`, and a homotopy `R` of maps `M → M`,
constant on `∂M`, which starts at the identity and ends at a map sending `{α ≤ 1}` to `∂M`. -/
theorem exists_depth_push : ∀ {n : ℕ} (s : RelBordismCycle.{u} n X A),
    ∃ (α : s.M → ℝ) (R : C(unitInterval × s.M, s.M)), ContMDiff (borderedModel n) 𝓘(ℝ) ∞ α ∧
      (∀ x, 0 ≤ α x) ∧ IsRegularValue (borderedModel n) 𝓘(ℝ) α 1 ∧
      (∀ x ∈ (borderedModel n).boundary s.M, α =ᶠ[𝓝 x] 0) ∧ (∀ x, R (0, x) = x) ∧
      (∀ u, ∀ x ∈ (borderedModel n).boundary s.M, R (u, x) = x) ∧
      ∀ x, α x ≤ 1 → R (1, x) ∈ (borderedModel n).boundary s.M
  | 0, s => by
    have hb : (borderedModel 0).boundary s.M = ∅ :=
      ModelWithCorners.Boundaryless.boundary_eq_empty
    exact ⟨fun _ ↦ 2, .snd, contMDiff_const, fun _ ↦ zero_le_two,
      isRegularValue_iff.2 fun _ h ↦ by norm_num at h, by simp [hb], fun _ ↦ rfl, by simp [hb],
      fun _ h ↦ by norm_num at h⟩
  | n + 1, s => by
    have : CompactSpace ↥((𝓡∂ (n + 1)).boundary s.M) := isCompact_iff_compactSpace.1
      ((𝓡∂ (n + 1)).isClosed_boundary_of_finiteDimensional s.M).isCompact
    obtain ⟨C⟩ := nonempty_smoothCollar (n := n) (M := s.M)
    obtain ⟨α, hα, hα0, hα1, hαb, hαC, -⟩ := C.exists_contMDiff_isRegularValue_one
    obtain ⟨R, hR0, hRb, hR1⟩ := C.isCollar.exists_homotopy_push
    refine ⟨α, R, hα, hα0, hα1, hαb, hR0, fun u x hx ↦ hRb u ⟨x, hx⟩, fun x hx ↦ ?_⟩
    obtain ⟨p, rfl, hp⟩ := hαC x hx
    have h := hR1 p.1 (EuclideanHalfSpace.homeomorphNormalIioOpens 1 p.2) (by simpa using hp)
    simp only [comp_apply, Prod.map_apply, id_eq, Homeomorph.symm_apply_apply] at h
    exact mem_of_eq_of_mem h p.1.property

/-- **A closed manifold around a relative cycle.** A relative cycle `M` lies with codimension zero
in a closed manifold `P`, with a retraction `ρ` onto `M` and a smooth function `β ≥ 0`, equal to `0`
near `M` and with regular value `1`, such that `ρ` sends the points of `{β ≤ 1}` outside `M` to
`∂M`. -/
theorem exists_closed_hull : ∀ {n : ℕ} (s : RelBordismCycle.{u} n X A),
    ∃ (P : Type u) (_ : TopologicalSpace P) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) P)
      (_ : IsManifold (𝓡 n) ∞ P) (_ : CompactSpace P) (_ : T2Space P)
      (j : s.M → P) (β : P → ℝ) (ρ : C(P, s.M)),
      IsSmoothEmbedding (borderedModel n) (𝓡 n) ∞ j ∧ ContMDiff (𝓡 n) 𝓘(ℝ) ∞ β ∧ (∀ z, 0 ≤ β z) ∧
      IsRegularValue (𝓡 n) 𝓘(ℝ) β 1 ∧ (∀ x, ∀ᶠ z in 𝓝 (j x), β z = 0) ∧ (∀ x, ρ (j x) = x) ∧
      ∀ z ∉ range j, β z ≤ 1 → ρ z ∈ (borderedModel n).boundary s.M
  | 0, s => ⟨s.M, _, inferInstance, inferInstance, inferInstance, inferInstance, id, fun _ ↦ 0,
      .id _, .id, contMDiff_const, fun _ ↦ le_rfl, isRegularValue_iff.2 fun _ h ↦ by norm_num at h,
      fun _ ↦ .of_forall fun _ ↦ rfl, fun _ ↦ rfl, fun z hz ↦ (hz ⟨z, rfl⟩).elim⟩
  | n + 1, s => by
    obtain ⟨α, R, hαs, hα0, hα1, hα, -, hRb, hR1⟩ := s.exists_depth_push
    obtain ⟨c⟩ := nonempty_smoothCollar (n := n) (M := s.M)
    let := c.doubleChartedSpace
    have := c.isManifold_double
    let inl : s.M → BoundaryDouble n s.M := BoundaryDouble.inl
    let inr : s.M → BoundaryDouble n s.M := BoundaryDouble.inr
    have hl : IsSmoothEmbedding (𝓡∂ (n + 1)) (𝓡 (n + 1)) ∞ inl :=
      c.isSmoothEmbedding_double_inl (by simp)
    have hr : IsSmoothEmbedding (𝓡∂ (n + 1)) (𝓡 (n + 1)) ∞ inr :=
      c.isSmoothEmbedding_double_inr (by simp)
    obtain ⟨ρ, hρl, hρr⟩ := BoundaryDouble.exists_continuousMap (n := n) (.id s.M)
      (R.comp (.prodMk (.const s.M 1) (.id s.M))) fun x hx ↦ (hRb 1 x hx).symm
    have hβ (x) : extend inr α 0 (inr x) = α x := hr.isEmbedding.injective.extend_apply _ _ x
    refine ⟨BoundaryDouble n s.M, _, _, ‹_›, inferInstance, inferInstance, inl, extend inr α 0, ρ,
      hl, hr.contMDiff_extend_zero (by simp) rfl hαs hα, fun z ↦ ?_,
      hr.isRegularValue_extend_zero (by simp) rfl hα one_ne_zero hα1, fun x ↦ ?_, hρl,
      fun z hz h1 ↦ ?_⟩
    · by_cases hz : z ∈ range inr
      · obtain ⟨x, rfl⟩ := hz
        exact (hα0 x).trans_eq (hβ x).symm
      · rw [extend_apply' α (0 : BoundaryDouble n s.M → ℝ) z hz, Pi.zero_apply]
    · refine hr.eventually_extend_eq_zero hα ?_
      rintro ⟨y, hy, h⟩
      exact (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ (n + 1))).ne_of_mem hy
        (BoundaryDouble.inl_eq_inr_iff.1 h.symm).2 (BoundaryDouble.inl_eq_inr_iff.1 h.symm).1.symm
    · obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := BoundaryDouble.range_inl_union_range_inr.ge (mem_univ z)
      · exact (hz ⟨x, rfl⟩).elim
      · rw [hρr]
        exact hR1 x ((hβ x).symm.trans_le h1)

end RelBordismCycle

/-- The function `(y, τ) ↦ τ² + β y - 1` has the regular value `0` if `β` has the regular value
`1`. -/
private theorem isRegularValue_sq_add {n : ℕ} {P : Type*} [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) P] {β : P → ℝ} (hβ : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ β)
    (hβ1 : IsRegularValue (𝓡 n) 𝓘(ℝ) β 1) :
    IsRegularValue ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ) (fun p : P × ℝ ↦ p.2 ^ 2 + β p.1 - 1) 0 := by
  have hf : ContMDiff ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ fun p : P × ℝ ↦ p.2 ^ 2 + β p.1 - 1 :=
    ((contMDiff_snd.pow 2).add (hβ.comp contMDiff_fst)).sub contMDiff_const
  refine isRegularValue_iff.2 fun ⟨y, τ⟩ hp ↦ ?_
  by_cases hτ : τ = 0
  · subst hτ
    refine IsRegularPoint.of_comp (g := fun y : P ↦ (y, (0 : ℝ))) (K := 𝓡 n) (p := y) ?_
      (hf.mdifferentiableAt (by simp)) ((contMDiff_id.prodMk contMDiff_const :
        ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ)) ∞ _).mdifferentiableAt (by simp))
    refine ((isRegularPoint_sub_const (1 : ℝ) (β y)).comp
      (hβ1.isRegularPoint (x := y) ?_)).congr_of_eventuallyEq (.of_forall fun y ↦ by simp)
    simpa [sub_eq_zero] using hp
  · refine IsRegularPoint.of_comp (g := fun τ : ℝ ↦ (y, τ)) (K := 𝓘(ℝ)) (p := τ) ?_
      (hf.mdifferentiableAt (by simp)) ((contMDiff_const.prodMk contMDiff_id :
        ContMDiff 𝓘(ℝ) ((𝓡 n).prod 𝓘(ℝ)) ∞ _).mdifferentiableAt (by simp))
    have hd : HasDerivAt (fun τ : ℝ ↦ τ ^ 2 + β y - 1) (2 * τ) τ := by
      simpa using ((hasDerivAt_pow 2 τ).add_const (β y)).sub_const 1
    rw [isRegularPoint_iff_surjective_fderiv, comp_def, hd.hasFDerivAt.fderiv]
    exact fun v ↦ ⟨v / (2 * τ), by simp [field]⟩

/-- The two halves `τ = ∓ √(1 - β y)` of the hypersurface `τ² + β y = 1` over the open set
`{β < 1}`. -/
private noncomputable def roundedEnds {P : Type*} (β : P → ℝ) :
    {y | β y < 1} ⊕ {y | β y < 1} → P × ℝ :=
  Sum.elim (fun y ↦ (y, -√(1 - β y))) fun y ↦ (y, √(1 - β y))

private theorem roundedEnds_mem {P : Type*} {β : P → ℝ} (z) :
    (roundedEnds β z).2 ^ 2 + β (roundedEnds β z).1 - 1 = 0 := by
  rcases z with z | z <;>
  simp [roundedEnds, Real.sq_sqrt (sub_pos.2 z.property).le]

private theorem injective_roundedEnds {P : Type*} (β : P → ℝ) : Injective (roundedEnds β) := by
  refine Injective.sumElim (fun y z h ↦ Subtype.ext (congrArg Prod.fst h))
    (fun y z h ↦ Subtype.ext (congrArg Prod.fst h)) fun y z h ↦ ?_
  have h' : -√(1 - β y) = √(1 - β z) := congrArg Prod.snd h
  linarith [Real.sqrt_pos.2 (sub_pos.2 y.property), Real.sqrt_nonneg (1 - β z)]

/-- The two halves are immersed. -/
private theorem contMDiff_roundedEnds {n : ℕ} {P : Type*} [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) P] {β : P → ℝ}
    (hβ : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ β) (V : TopologicalSpace.Opens P) (hV : ∀ y : V, β y < 1) :
    ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ)) ∞
        (Sum.elim (fun y ↦ (y, -√(1 - β y))) fun y ↦ (y, √(1 - β y)) : V ⊕ V → P × ℝ) ∧
      ∀ z, Injective (mfderiv (𝓡 n) ((𝓡 n).prod 𝓘(ℝ))
        (Sum.elim (fun y ↦ (y, -√(1 - β y))) fun y ↦ (y, √(1 - β y)) : V ⊕ V → P × ℝ) z) := by
  have hv : ContMDiff (𝓡 n) (𝓡 n) ∞ (Subtype.val : V → P) := contMDiff_subtypeVal
  have h : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ fun y : V ↦ √(1 - β y) := fun y ↦
    (Real.contDiffAt_sqrt (sub_pos.2 (hV y)).ne').contMDiffAt.comp y
      (contMDiff_const.sub (hβ.comp hv) y)
  have hκ := (hv.prodMk h.neg).sumElim (hv.prodMk h)
  refine ⟨hκ, fun z ↦ ?_⟩
  refine .of_comp (f := mfderiv ((𝓡 n).prod 𝓘(ℝ)) (𝓡 n) Prod.fst _) ?_
  rw [← ContinuousLinearMap.coe_comp, ← mfderiv_comp z mdifferentiableAt_fst
    (hκ.mdifferentiableAt (by simp))]
  have hl : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (Sum.elim Subtype.val Subtype.val : V ⊕ V → P) :=
    (isLocalDiffeomorph_subtype_val).sumElim isLocalDiffeomorph_subtype_val
  have he : (Prod.fst ∘ Sum.elim (fun y ↦ (y, -√(1 - β y))) fun y ↦ (y, √(1 - β y)) : V ⊕ V → P) =
      Sum.elim Subtype.val Subtype.val := funext (Sum.rec (fun _ ↦ rfl) fun _ ↦ rfl)
  rw [he]
  exact ((hl z).mfderivToContinuousLinearEquiv (by simp)).injective

namespace RelBordism

variable {n : ℕ} {s t : RelBordismCycle.{u} n X A}

/-- **The rounded cylinder.** Let `P` be a closed manifold and `β` a smooth function on it with
regular value `1`. The rounded cylinder is the compact manifold `{τ² + β y ≤ 1}` in `P × ℝ`. If two
relative cycles are embedded, with codimension zero, in the open set `{β < 1}`, then they lie in the
lower half and in the upper half of its boundary. A map from `P × ℝ` to `X`, compatible with the
maps of the cycles, makes it a relative bordism, if the rest of the boundary goes to `A`. -/
theorem nonempty_of_rounded_cylinder {P : Type u} [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) P] [IsManifold (𝓡 n) ∞ P] [CompactSpace P] [T2Space P]
    {β : P → ℝ} (hβ : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ β) (hβ1 : IsRegularValue (𝓡 n) 𝓘(ℝ) β 1)
    {i₀ : s.M → P} {i₁ : t.M → P}
    (hi₀ : IsSmoothEmbedding (borderedModel n) (𝓡 n) ∞ i₀)
    (hi₁ : IsSmoothEmbedding (borderedModel n) (𝓡 n) ∞ i₁) (h₀ : ∀ x, β (i₀ x) < 1)
    (h₁ : ∀ x, β (i₁ x) < 1) (F : C(P × ℝ, X)) (hF₀ : ∀ x, F (i₀ x, -√(1 - β (i₀ x))) = s.f x)
    (hF₁ : ∀ x, F (i₁ x, √(1 - β (i₁ x))) = t.f x)
    (hA : ∀ y τ, τ ^ 2 + β y = 1 → (∀ x, (i₀ x, -√(1 - β (i₀ x))) ≠ (y, τ)) →
      (∀ x, (i₁ x, √(1 - β (i₁ x))) ≠ (y, τ)) → F (y, τ) ∈ A) : Nonempty (RelBordism s t) := by
  have hf : ContMDiff ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ fun p : P × ℝ ↦ p.2 ^ 2 + β p.1 - 1 :=
    ((contMDiff_snd.pow 2).add (hβ.comp contMDiff_fst)).sub contMDiff_const
  have hc : IsCompact {p : P × ℝ | p.2 ^ 2 + β p.1 - 1 ≤ 0} := by
    obtain ⟨m, hm⟩ := (isCompact_range hβ.continuous).bddBelow
    refine (isCompact_univ.prod (isCompact_Icc (a := -(1 + |m|)) (b := 1 + |m|))).of_isClosed_subset
      (isClosed_le hf.continuous continuous_const) fun p hp ↦ ⟨mem_univ _, ?_⟩
    rw [mem_ofPred_eq] at hp
    exact abs_le.1 (abs_le_of_sq_le_sq (by
      nlinarith [hm (mem_range_self p.1), neg_abs_le m, abs_nonneg m]) (by positivity))
  let V : TopologicalSpace.Opens P := ⟨{y | β y < 1}, isOpen_lt hβ.continuous continuous_const⟩
  have hι := s.isSmoothEmbedding_sumMap t
    (isSmoothEmbedding_subtypeVal_comp_iff (g := fun x ↦ (⟨i₀ x, h₀ x⟩ : V)).1 hi₀)
    (isSmoothEmbedding_subtypeVal_comp_iff (g := fun x ↦ (⟨i₁ x, h₁ x⟩ : V)).1 hi₁)
  have hκ := contMDiff_roundedEnds hβ V fun y ↦ y.property
  refine nonempty_of_sublevel (by simp) hf (isRegularValue_sq_add hβ hβ1) hc hι hκ.1 hκ.2
    ((injective_roundedEnds β).comp hι.isEmbedding.injective)
    (fun _ ↦ .of_forall roundedEnds_mem) (F.comp (.subtypeVal _)) ?_ ?_
  · rintro (x | x) _
    exacts [hF₀ x, hF₁ x]
  · rintro ⟨y, τ⟩ hp hp'
    exact hA y τ (sub_eq_zero.1 hp) (fun x hx ↦ hp' ⟨.inl x, hx⟩) fun x hx ↦ hp' ⟨.inr x, hx⟩

/-- **Homotopic relative cycles are relatively bordant**, by the rounded cylinder. The homotopy has
to be a homotopy of maps of pairs. -/
theorem nonempty_of_homotopy (h : s.M ≃ₘ^∞⟮borderedModel n, borderedModel n⟯ t.M)
    (H : s.f.Homotopy (t.f.comp ⟨h, h.continuous⟩))
    (hH : ∀ τ : unitInterval, ∀ x ∈ (borderedModel n).boundary s.M, H (τ, x) ∈ A) :
    Nonempty (RelBordism s t) := by
  obtain ⟨P, _, _, _, _, _, j, β, ρ, hj, hβ, -, hβ1, hjβ, hρ, hρ'⟩ := s.exists_closed_hull
  have hjβ' (x) : β (j x) = 0 := (hjβ x).self_of_nhds
  let F : C(P × ℝ, X) := H.toContinuousMap.comp
    ⟨fun p ↦ (projIcc 0 1 zero_le_one ((p.2 + 1) / 2), ρ p.1), by fun_prop⟩
  have hF (y : P) (τ : ℝ) : F (y, τ) = H (projIcc 0 1 zero_le_one ((τ + 1) / 2), ρ y) := rfl
  refine nonempty_of_rounded_cylinder hβ hβ1 hj (isSmoothEmbedding_comp_diffeomorph h.symm hj)
    (fun x ↦ (hjβ' x).trans_lt one_pos) (fun x ↦ (hjβ' _).trans_lt one_pos) F (fun x ↦ ?_)
    (fun x ↦ ?_) fun y τ hp h₀ h₁ ↦ ?_
  · rw [hF, hjβ', projIcc_of_le_left _ (by norm_num), hρ]
    exact H.apply_zero _
  · rw [hF, comp_apply, hjβ', projIcc_of_right_le _ (by norm_num), hρ]
    exact (H.apply_one _).trans (congrArg t.f (h.apply_symm_apply x))
  · refine hH _ _ (hρ' y ?_ (by nlinarith))
    rintro ⟨x, rfl⟩
    rw [hjβ'] at hp
    rcases (sq_eq_sq_iff_eq_or_eq_neg (b := (1 : ℝ))).1 (by linarith : τ ^ 2 = 1 ^ 2) with rfl | rfl
    · exact h₁ (h x) (by simp [hjβ'])
    · exact h₀ x (by simp [hjβ'])

/-- A diffeomorphism of relative cycles over `X` gives a relative bordism. -/
theorem nonempty_of_diffeomorph (h : s.M ≃ₘ^∞⟮borderedModel n, borderedModel n⟯ t.M)
    (hf : ∀ x, t.f (h x) = s.f x) : Nonempty (RelBordism s t) := by
  have H : s.f = t.f.comp ⟨h, h.continuous⟩ := ContinuousMap.ext fun x ↦ (hf x).symm
  exact nonempty_of_homotopy h (.cast (.refl s.f) rfl H) fun _ _ hx ↦ s.mapsTo_boundary hx

variable (s) in
/-- There is a relative bordism from a relative cycle to itself. -/
theorem nonempty_refl : Nonempty (RelBordism s s) :=
  nonempty_of_diffeomorph (.refl _ _ _) fun _ ↦ rfl

end RelBordism

end TauCeti
