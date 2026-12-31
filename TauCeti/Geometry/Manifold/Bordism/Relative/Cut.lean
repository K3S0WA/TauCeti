/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Bordism.Relative.Trans
import TauCeti.Geometry.Manifold.Bordism.Relative.Cylinder
import TauCeti.Geometry.Manifold.Bordism.Relative.Sublevel
import TauCeti.Geometry.Manifold.Boundary.Collar.Existence
import TauCeti.Geometry.Manifold.Boundary.Collar.Extend
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.SmoothEmbedding
import TauCeti.Geometry.Manifold.Sard.Countable
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Cutting relative cycles and relative bordisms

Let the space `X` be the union of the interiors of two subsets `A` and `B`. These are the two
geometric facts behind excision, the isomorphism from the bordism groups of the pair `(B, A ∩ B)` to
those of `(X, A)`. In Lean the subset `A ∩ B` of the space `B` is the preimage of `A` in `B`.

* `TauCeti.RelBordismCycle.exists_relBordant_map`: every relative cycle for `(X, A)` is relatively
  bordant to one for `(B, A ∩ B)`.
* `TauCeti.RelBordism.relBordant_of_mapsTo_interior`: two relative cycles for `(B, A ∩ B)` which go
  to the interior of `B`, and are relatively bordant for `(X, A)`, are relatively bordant for
  `(B, A ∩ B)`.

In both cases the manifold is cut along a regular level of a smooth function which is zero near the
part outside the interior of `B`, and which separates it from the part outside the interior of `A`.

## References

* P. E. Conner, E. E. Floyd, *Differentiable Periodic Maps*, Springer (1964), Chapter I,
  (5.7), p. 13, for excision of oriented bordism groups.
-/

open Function Manifold Module Set Topology TopologicalSpace
open scoped ContDiff

universe u v

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

variable {n : ℕ} {X : Type v} [TopologicalSpace X] {A B : Set X}

/-- A regular sublevel in a manifold without boundary is a manifold with boundary, in every
dimension including zero. It is smoothly embedded, and its boundary lies in the level. -/
private theorem exists_chartedSpace_sublevel {P : Type u} [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) P] [IsManifold (𝓡 n) ∞ P] {f : P → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f) (hreg : IsRegularValue (𝓡 n) 𝓘(ℝ) f 0) :
    ∃ (_ : ChartedSpace (BorderedModelSpace n) {p | f p ≤ 0})
      (_ : IsManifold (borderedModel n) ∞ {p | f p ≤ 0}),
      IsSmoothEmbedding (borderedModel n) (𝓡 n) ∞ (Subtype.val : {p | f p ≤ 0} → P) ∧
      ∀ p ∈ (borderedModel n).boundary {p | f p ≤ 0}, f p = 0 := by
  cases n with
  | zero =>
    have hreg' := isRegularValue_iff_notMem_range_of_subsingleton.1 hreg
    have ho : IsOpen {p | f p ≤ 0} := by
      convert isOpen_lt hf.continuous continuous_const using 3 with p
      exact ⟨fun h ↦ h.lt_of_ne fun h' ↦ hreg' ⟨p, h'⟩, le_of_lt⟩
    let U : Opens P := ⟨_, ho⟩
    refine ⟨inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 0)) U),
      inferInstanceAs (IsManifold (𝓡 0) ∞ U), (IsSmoothEmbedding.id (M := P)).comp_subtypeVal U,
      fun p hp ↦ ?_⟩
    exact absurd (ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡 0) (M := U) ▸ hp :
      p ∈ (∅ : Set U)) (notMem_empty p)
  | succ n =>
    exact ⟨_, isManifold_scalarRegularSublevel hreg finrank_euclideanSpace_fin ENat.LEInfty.out hf,
      isSmoothEmbedding_subtypeVal_scalarRegularSublevel hreg finrank_euclideanSpace_fin
        ENat.LEInfty.out hf,
      fun p hp ↦ (boundary_scalarRegularSublevel hreg finrank_euclideanSpace_fin
        ENat.LEInfty.out hf).le hp⟩

/-- The value `c` is regular for `γ` exactly if `0` is regular for `c - γ`. -/
private theorem isRegularValue_const_sub {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {γ : M → ℝ} {c : ℝ} (h : IsRegularValue I 𝓘(ℝ) γ c) :
    IsRegularValue I 𝓘(ℝ) (fun x ↦ c - γ x) 0 := by
  refine isRegularValue_iff.2 fun x hx ↦ ?_
  have h2 : IsRegularPoint 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ ↦ c - t) (γ x) := by
    rw [isRegularPoint_iff_surjective_fderiv]
    exact fun v ↦ ⟨-v, by simp⟩
  exact h2.comp (h.isRegularPoint (sub_eq_zero.1 hx).symm)

/-- **Cutting off a collar.** A compact manifold `W` with boundary has a map `ρ : W → W` with the
following property. For every smooth function `v : W → [0, 1]` there is a smooth function `f` on the
interior of `W`, with regular value `0`, such that `{f ≤ 0}` is compact and `v > 0` on it. Where
`v = 1` the level `{f = 0}` is a copy `κ` of the boundary, pushed into the interior, and `ρ` pushes
it back. -/
private theorem exists_push_cut (W : Type*) [TopologicalSpace W] [CompactSpace W] [T2Space W]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) W] [IsManifold (𝓡∂ (n + 1)) ∞ W] :
    ∃ ρ : C(W, W), ∀ v : W → ℝ, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ v → (∀ x, v x ∈ Icc 0 1) →
      ∃ (f : ↥((𝓡∂ (n + 1)).interior W) → ℝ)
        (κ : ↥((𝓡∂ (n + 1)).boundary W) → ↥((𝓡∂ (n + 1)).interior W)),
        ContMDiff (𝓡 (n + 1)) 𝓘(ℝ) ∞ f ∧ IsRegularValue (𝓡 (n + 1)) 𝓘(ℝ) f 0 ∧
        IsCompact {p | f p ≤ 0} ∧ ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ κ ∧
        (∀ z, Injective (mfderiv (𝓡 n) (𝓡 (n + 1)) κ z)) ∧ Injective κ ∧
        (∀ p, f p ≤ 0 → 0 < v p) ∧ (∀ z, v (κ z) = 1 → f (κ z) = 0) ∧
        (∀ p, f p = 0 → v p = 1 → p ∈ range κ) ∧ ∀ z, ρ (κ z) = z := by
  have := isManifold_boundary (n := n) (k := ∞) W
  have : CompactSpace ↥((𝓡∂ (n + 1)).boundary W) := isCompact_iff_compactSpace.1
    ((𝓡∂ (n + 1)).isClosed_boundary_of_finiteDimensional W).isCompact
  have : SecondCountableTopology (EuclideanHalfSpace (n + 1)) :=
    IsEmbedding.subtypeVal.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace (n + 1)) W
  obtain ⟨C⟩ := nonempty_smoothCollar (n := n) (M := W)
  obtain ⟨α, hαs, hα0, -, hα, -, hαc⟩ := C.exists_contMDiff_isRegularValue_one
  obtain ⟨R, -, -, hR1⟩ := C.isCollar.exists_homotopy_push
  refine ⟨R.comp (.prodMk (.const _ 1) (.id _)), fun v hvs hv ↦ ?_⟩
  have hval := (𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior (M := W) (n := ∞)
  have hγ : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ) ∞ fun p : ↥((𝓡∂ (n + 1)).interior W) ↦ α p * v p :=
    (hαs.mul hvs).comp hval.contMDiff
  obtain ⟨c, hc, hreg⟩ := exists_mem_Ioo_forall_isRegularValue_of_contMDiffOn (ι := Unit)
    (fun _ ↦ hγ.continuous) (fun _ ↦ hγ.contMDiffOn) one_lt_two
  have hc' : c ∈ Ico (1 : ℝ) 2 := ⟨hc.1.le, hc.2⟩
  let q : normalIioOpens 1 := (homeomorphNormalIioOpens 1).symm
    ⟨c / 8, by linarith [hc.1], by linarith [hc.2]⟩
  have hq : (q : EuclideanHalfSpace 1).val 0 = c / 8 := val_zero_homeomorphNormalIioOpens_symm _
  let κ (z : ↥((𝓡∂ (n + 1)).boundary W)) : ↥((𝓡∂ (n + 1)).interior W) :=
    ⟨C (z, q), (C.apply_mem_interior_iff (z, q)).2 (by rw [hq]; linarith [hc.1])⟩
  have hκ := C.contMDiff_lift_slice q hval (κ := κ)
    ((C.continuous.comp (by fun_prop : Continuous fun z ↦ (z, q))).subtype_mk _) fun _ ↦ rfl
  refine ⟨fun p ↦ c - α p * v p, κ, contMDiff_const.sub hγ, isRegularValue_const_sub (hreg ()), ?_,
    hκ.1, hκ.2, fun z z' h ↦ congrArg Prod.fst (C.injective (congrArg Subtype.val h)),
    fun p hp ↦ ?_, fun z hz ↦ ?_, fun p hp hp' ↦ ?_, fun z ↦ ?_⟩
  · refine IsInducing.subtypeVal.isCompact_preimage' (K := {x | c - α x * v x ≤ 0})
      (isClosed_le (continuous_const.sub (hαs.mul hvs).continuous) continuous_const).isCompact
      fun x hx ↦ ⟨⟨x, ?_⟩, rfl⟩
    by_contra hx'
    rw [← mem_compl_iff, ModelWithCorners.compl_interior] at hx'
    have hx0 : α x = 0 := (hα x hx').self_of_nhds
    rw [mem_ofPred_eq, hx0] at hx
    linarith [hc.1]
  · by_contra! h
    nlinarith [hα0 p, hc.1, (hv p).1]
  · beta_reduce
    rw [hz, (hαc c hc' _).2 ⟨(z, q), rfl, hq⟩, mul_one, sub_self]
  · beta_reduce at hp
    rw [hp', mul_one, sub_eq_zero] at hp
    obtain ⟨⟨z, q'⟩, hz, hq'⟩ := (hαc c hc' p).1 hp.symm
    have hqq : q' = q := (homeomorphNormalIioOpens 1).injective
      (Subtype.ext (by simpa using hq'.trans hq.symm))
    subst hqq
    exact ⟨z, Subtype.ext hz⟩
  · simpa using hR1 z (homeomorphNormalIioOpens 1 q) (by simp [q]; linarith [hc.2])

public section

/-- **Cutting a cycle.** If `X` is the union of the interiors of `A` and `B`, every relative cycle
for `(X, A)` is relatively bordant to one for `(B, A ∩ B)`. -/
theorem RelBordismCycle.exists_relBordant_map (h : interior A ∪ interior B = univ)
    (s : RelBordismCycle.{u} n X A) :
    ∃ t : RelBordismCycle.{u} n B (Subtype.val ⁻¹' A),
      RelBordant s (t.map (.subtypeVal _) fun _ hx ↦ hx) := by
  obtain ⟨P, _, _, _, _, _, j, β, ρ, hj, hβ, hβ0, hβ1, hjβ, hρ, hρ'⟩ := s.exists_closed_hull
  let G : C(P, X) := s.f.comp ρ
  obtain ⟨v, hv0, hv1, hv⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 n) (n := ⊤)
    (isOpen_interior.isClosed_compl.preimage G.continuous : IsClosed (G ⁻¹' (interior B)ᶜ))
    (isOpen_interior.isClosed_compl.preimage G.continuous : IsClosed (G ⁻¹' (interior A)ᶜ))
    (disjoint_left.2 fun z hz hz' ↦ (h.ge (mem_univ (G z))).elim hz' hz)
  have hvB {z} (hz : 0 < v z) : G z ∈ interior B := by_contra fun h' ↦ hz.ne' (hv0 h')
  have hvA {z} (hz : v z < 1) : G z ∈ A := interior_subset (by_contra fun h' ↦ hz.ne (hv1 h'))
  have hγ : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ fun z ↦ (2 - β z) * v z :=
    (contMDiff_const.sub hβ).mul v.contMDiff
  obtain ⟨c, ⟨hc1, hc2⟩, hc⟩ := exists_mem_Ioo_forall_isRegularValue_of_contMDiffOn (ι := Unit)
    (fun _ ↦ hγ.continuous) (fun _ ↦ hγ.contMDiffOn) one_lt_two
  obtain ⟨_, _, hTi, hTb⟩ := exists_chartedSpace_sublevel (contMDiff_const.sub hγ)
    (isRegularValue_const_sub (hc ()))
  have hT (z) (hz : c - (2 - β z) * v z ≤ 0) : 0 < v z ∧ β z < 1 := by
    have h0 := hv z
    have h1 := hβ0 z
    exact ⟨by nlinarith [h0.1], by nlinarith [h0.1, h0.2]⟩
  -- the points outside `s.M` go to `A`
  have hout {z} (hz : z ∉ range j) (h1 : β z ≤ 1) : G z ∈ A := s.mapsTo_boundary (hρ' z hz h1)
  let t : RelBordismCycle.{u} n B (Subtype.val ⁻¹' A) :=
    { M := {z | c - (2 - β z) * v z ≤ 0}
      compactSpace := isCompact_iff_compactSpace.1
        (isClosed_le (continuous_const.sub hγ.continuous) continuous_const).isCompact
      f := ⟨fun z ↦ ⟨G z, interior_subset (hvB (hT z z.property).1)⟩, by fun_prop⟩
      mapsTo_boundary := fun z hz ↦ by
        by_cases hzj : z.val ∈ range j
        · obtain ⟨x, hx⟩ := hzj
          have hz' := hTb z hz
          rw [← hx, (hjβ x).self_of_nhds] at hz'
          exact hvA (z := z) (hx ▸ by linarith)
        · exact hout hzj (hT z z.property).2.le }
  refine ⟨t, RelBordism.relBordant (Classical.choice ?_)⟩
  refine RelBordism.nonempty_of_rounded_cylinder hβ hβ1 hj hTi
    (fun x ↦ (hjβ x).self_of_nhds.trans_lt one_pos) (fun z : t.M ↦ (hT z.val z.property).2)
    (G.comp .fst) (fun x ↦ congrArg s.f (hρ x)) (fun _ ↦ rfl) fun y τ hp h₀ h₁ ↦ ?_
  by_cases hy : y ∈ range j
  · obtain ⟨x, rfl⟩ := hy
    have hx := (hjβ x).self_of_nhds
    rw [hx] at hp
    refine hvA (z := j x) (not_le.1 fun h1 ↦ ?_)
    rcases (sq_eq_sq_iff_eq_or_eq_neg (b := (1 : ℝ))).1 (by linarith : τ ^ 2 = 1 ^ 2) with rfl | rfl
    · have hxT : c - (2 - β (j x)) * v (j x) ≤ 0 := by rw [hx]; linarith
      exact h₁ ⟨j x, hxT⟩ (by simp [hx])
    · exact h₀ x (by simp [hx])
  · exact hout (z := y) hy (by nlinarith)

/-- **Cutting a relative bordism.** Let `X` be the union of the interiors of `A` and `B`. If two
relative cycles for `(B, A ∩ B)` go to the interior of `B` and are relatively bordant for `(X, A)`,
they are relatively bordant for `(B, A ∩ B)`. -/
theorem RelBordism.relBordant_of_mapsTo_interior (h : interior A ∪ interior B = univ)
    {s t : RelBordismCycle.{u} n B (Subtype.val ⁻¹' A)} (hs : ∀ x, (s.f x : X) ∈ interior B)
    (ht : ∀ x, (t.f x : X) ∈ interior B)
    (b : RelBordism (s.map (B := A) (.subtypeVal _) fun _ hx ↦ hx)
      (t.map (.subtypeVal _) fun _ hx ↦ hx)) : RelBordant s t := by
  have := isManifold_boundary (n := n) (k := ∞) b.W
  obtain ⟨ρ, hρ⟩ := exists_push_cut (n := n) b.W
  let G : C(b.W, X) := b.F.comp ρ
  have hι := b.isSmoothEmbedding_incl.isEmbedding
  have hFι (x) : b.F (b.incl x) = (s.sum t).f x := by
    rcases x with x | x
    exacts [b.F_inl x, b.F_inr x]
  -- the points over the two cycles
  let K : Set b.W := ρ ⁻¹' range (Subtype.val ∘ b.incl)
  have hK : IsClosed K := (isCompact_range
    (continuous_subtypeVal.comp hι.continuous)).isClosed.preimage ρ.continuous
  have hKB {z} (hz : z ∈ K) : G z ∈ interior B := by
    obtain ⟨x, hx⟩ := hz
    rw [show G z = _ from (congrArg b.F hx).symm.trans (hFι x)]
    rcases x with x | x
    exacts [hs x, ht x]
  obtain ⟨v, hv0, hv1, hv⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡∂ (n + 1)) (n := ⊤)
    (isOpen_interior.isClosed_compl.preimage G.continuous : IsClosed (G ⁻¹' (interior B)ᶜ))
    ((isOpen_interior.isClosed_compl.preimage G.continuous :
      IsClosed (G ⁻¹' (interior A)ᶜ)).union hK)
    (disjoint_left.2 fun z hz hz' ↦ hz'.elim
      (fun hz' ↦ (h.ge (mem_univ (G z))).elim hz' hz) fun hz' ↦ hz (hKB hz'))
  obtain ⟨f, κ, hf, hreg, hc, hκ, hκ', hκi, hfv, hκf, hfκ, hρκ⟩ := hρ v v.contMDiff hv
  have hB (p) (hp : f p ≤ 0) : G p ∈ interior B := by_contra fun hz' ↦
    (hfv p hp).ne' (hv0.self_of_nhdsSet p hz')
  refine relBordant_iff.2 <| nonempty_of_sublevel (J := 𝓡 (n + 1)) (by simp) hf hreg hc
    b.isSmoothEmbedding_incl hκ hκ' (hκi.comp hι.injective) (fun x ↦ ?_)
    ⟨fun p ↦ ⟨G p, interior_subset (hB p p.property)⟩, by fun_prop⟩
    (fun x _ ↦ Subtype.ext ((congrArg b.F (hρκ _)).trans (hFι x))) fun p hp hp' ↦ ?_
  · have hx : (κ (b.incl x) : b.W) ∈ G ⁻¹' (interior A)ᶜ ∪ K := .inr ⟨x, (hρκ _).symm⟩
    filter_upwards [(continuous_subtypeVal.comp hκ.continuous).continuousAt.eventually
      (hv1.filter_mono (nhds_le_nhdsSet hx))] with z hz using hκf z hz
  · replace hp' : p ∉ range (κ ∘ b.incl) := hp'
    by_contra hzA
    replace hzA : G p ∉ A := hzA
    have h1 : v p = 1 := hv1.self_of_nhdsSet p (.inl fun h ↦ hzA (interior_subset h))
    obtain ⟨w, rfl⟩ := hfκ p hp h1
    refine hzA (mem_of_eq_of_mem (congrArg b.F (hρκ w)) (b.F_mem w fun ⟨x, hx⟩ ↦ hp' ⟨x, ?_⟩))
    exact congrArg κ hx

end

end TauCeti
