module

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

public import TauCeti.Geometry.Manifold.TubularNeighborhood.Uniqueness
public import Mathlib.Topology.Order.IntermediateValue

/-!
# A countermodel to uniqueness from the bare tubular-neighborhood interface

A modified total-space topology has the standard open sets and one additional isolated point.
Identity and reflection remain tubular neighbourhoods on the real interval `(-1,1)`, but every
fibrewise-linear comparison is the identity. The intermediate-value theorem then rules out a
corrected comparison isotopy between identity and reflection. Additional smooth or bundle-topology
hypotheses are therefore necessary for a general positive uniqueness theorem.
-/

public section

noncomputable section

open Set Function Topology Bundle Filter

namespace TauCeti.TubularInterfaceObstruction

/-- Add one isolated point to a `T1` topology, leaving all old open sets open. -/
@[instance_reducible] def isolatedPointTopology {X : Type*} [t : TopologicalSpace X]
    [T1Space X] (p : X) :
    TopologicalSpace X where
  IsOpen s := @IsOpen X t (s \ {p})
  isOpen_univ := by
    have h : @IsOpen X t ({p}ᶜ) := (isClosed_singleton (x := p)).isOpen_compl
    convert h using 1
    ext x
    simp
  isOpen_inter s t' hs ht := by
    rw [show (s ∩ t') \ {p} = (s \ {p}) ∩ (t' \ {p}) by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      tauto]
    exact hs.inter ht
  isOpen_sUnion S hS := by
    rw [Set.sUnion_eq_iUnion, Set.iUnion_sdiff]
    exact isOpen_iUnion fun i => hS i.val i.property

/-- The old topology is contained in the topology with an isolated point. -/
theorem isOpen_isolatedPointTopology_of_isOpen {X : Type*} [t : TopologicalSpace X]
    [T1Space X] {p : X} {s : Set X} (hs : @IsOpen X t s) :
    (isolatedPointTopology p).IsOpen s := by
  change @IsOpen X t (s \ {p})
  exact hs.inter (isClosed_singleton (x := p)).isOpen_compl

/-- The added point really is open as a singleton. -/
theorem isOpen_singleton_isolatedPointTopology {X : Type*} [t : TopologicalSpace X]
    [T1Space X] (p : X) : (isolatedPointTopology p).IsOpen {p} := by
  change @IsOpen X t ({p} \ {p})
  rw [Set.sdiff_self]
  exact isOpen_empty

/-- No other real singleton is open in the modified topology. -/
theorem eq_of_isOpen_singleton_isolatedPointTopology {p q : ℝ}
    (hq : (isolatedPointTopology p).IsOpen {q}) : q = p := by
  by_contra hqp
  have hs : IsOpen ({q} : Set ℝ) := by
    have hd : IsOpen ({q} \ {p}) := hq
    have hpq : p ∉ ({q} : Set ℝ) := by simpa using (Ne.symm hqp)
    rwa [Set.sdiff_singleton_eq_self hpq] at hd
  exact not_isOpen_singleton q hs

/-- On an old open set avoiding the added point, subtype inclusion remains an open embedding. -/
theorem isOpenEmbedding_subtypeVal_isolatedPointTopology {p : ℝ}
    {U : Set ℝ} (hU : IsOpen U) (hp : p ∉ U) :
    @IsOpenEmbedding U ℝ (TopologicalSpace.induced Subtype.val (isolatedPointTopology p))
      (inferInstance : TopologicalSpace ℝ) Subtype.val := by
  let _ : TopologicalSpace U := TopologicalSpace.induced Subtype.val (isolatedPointTopology p)
  refine .of_continuous_injective_isOpenMap ?_ Subtype.val_injective ?_
  · rw [continuous_def]
    intro O hO
    exact ⟨U ∩ O, isOpen_isolatedPointTopology_of_isOpen (hU.inter hO), by
      ext x
      simp⟩
  · intro S hS
    obtain ⟨O, hO, rfl⟩ := (isOpen_induced_iff (t := isolatedPointTopology p)
      (f := (Subtype.val : U → ℝ))).mp hS
    rw [Subtype.image_preimage_coe]
    have heq : U ∩ O = U ∩ (O \ {p}) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hxU, hxO⟩
        exact ⟨hxU, hxO, fun hxp => hp (hxp ▸ hxU)⟩
      · rintro ⟨hxU, hxO, -⟩
        exact ⟨hxU, hxO⟩
    rw [heq]
    exact hU.inter hO

/-- A map into the modified topology is continuous if its values avoid the added point and it is
continuous into the old topology. -/
theorem continuous_to_isolatedPointTopology {X : Type*} [TopologicalSpace X]
    {p : ℝ} {k : X → ℝ} (hk : Continuous k)
    (hp : ∀ x, k x ≠ p) : @Continuous X ℝ _ (isolatedPointTopology p) k := by
  rw [continuous_def]
  intro O hO
  have heq : k ⁻¹' O = k ⁻¹' (O \ {p}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_singleton_iff]
    simp [hp x]
  rw [heq]
  exact (continuous_def.mp hk) (O \ {p}) hO


/-- The trivial real-line fibre family over a one-point base. -/
abbrev RealLineFiber := Bundle.Trivial PUnit.{1} ℝ

/-- Its total space. -/
abbrev RealLineTotal := TotalSpace ℝ RealLineFiber

/-- The modified real topology with `2` isolated. -/
abbrev RealCustomTopology : TopologicalSpace ℝ := isolatedPointTopology 2

/-- The equivalence from the trivial total space to the real coordinate. -/
@[expose] def realLineEquiv : RealLineTotal ≃ ℝ :=
  (Bundle.TotalSpace.toProd PUnit.{1} ℝ).trans (Equiv.punitProd ℝ)

/-- The total-space topology induced by the coordinate equivalence. -/
abbrev RealLineTopology : TopologicalSpace RealLineTotal :=
  TopologicalSpace.induced realLineEquiv RealCustomTopology

/-- The coordinate equivalence as a homeomorphism for the modified topologies. -/
@[expose] def realLineCustomHomeomorph :
    @Homeomorph RealLineTotal ℝ RealLineTopology RealCustomTopology :=
  @Equiv.toHomeomorphOfIsInducing RealLineTotal ℝ RealLineTopology RealCustomTopology
    realLineEquiv
    (@Topology.IsInducing.mk RealLineTotal ℝ RealLineTopology RealCustomTopology realLineEquiv rfl)

local instance realLineTopologicalSpace : TopologicalSpace RealLineTotal := RealLineTopology

@[simp] theorem realLineCustomHomeomorph_apply (p : RealLineTotal) :
    realLineCustomHomeomorph p = p.snd := by
  unfold realLineCustomHomeomorph realLineEquiv
  rfl

@[simp] theorem realLineCustomHomeomorph_symm_apply (x : ℝ) :
    @Homeomorph.symm RealLineTotal ℝ RealLineTopology RealCustomTopology
      realLineCustomHomeomorph x = TotalSpace.mk' (E := RealLineFiber) ℝ PUnit.unit x := by
  unfold realLineCustomHomeomorph realLineEquiv
  rfl

/-- The common tubular domain, written in the real coordinate as `(-1,1)`. -/
def customDomain : Set RealLineTotal := realLineCustomHomeomorph ⁻¹' Set.Ioo (-1) 1

/-- The common core at the origin. -/
def customCore : PUnit.{1} → ℝ := fun _ => 0

/-- The domain in the modified total space is identified with the real interval. -/
@[expose] def customDomainHomeomorph :
    @Homeomorph customDomain (Set.Ioo (-1 : ℝ) 1)
      (TopologicalSpace.induced Subtype.val RealLineTopology)
      (TopologicalSpace.induced Subtype.val RealCustomTopology) :=
  @Homeomorph.subtype RealLineTotal ℝ RealLineTopology RealCustomTopology
    (fun x => x ∈ customDomain) (fun x => x ∈ Set.Ioo (-1 : ℝ) 1)
    realLineCustomHomeomorph (fun _ => by simp [customDomain])

/-- The coordinate identification is an open embedding into the standard real line. -/
theorem isOpenEmbedding_customCoordinate :
    @IsOpenEmbedding customDomain ℝ (TopologicalSpace.induced Subtype.val RealLineTopology)
      (inferInstance : TopologicalSpace ℝ) (fun u => realLineCustomHomeomorph u.val) := by
  have hinc := isOpenEmbedding_subtypeVal_isolatedPointTopology
    (p := (2 : ℝ)) (U := Set.Ioo (-1) 1) isOpen_Ioo (by norm_num)
  convert @Topology.IsOpenEmbedding.comp customDomain (Set.Ioo (-1 : ℝ) 1) ℝ _ _
      (TopologicalSpace.induced Subtype.val RealLineTopology)
      (TopologicalSpace.induced Subtype.val RealCustomTopology)
      (inferInstance : TopologicalSpace ℝ) hinc
      (@Homeomorph.isOpenEmbedding customDomain (Set.Ioo (-1 : ℝ) 1)
        (TopologicalSpace.induced Subtype.val RealLineTopology)
        (TopologicalSpace.induced Subtype.val RealCustomTopology) customDomainHomeomorph) using 1
  funext u
  rfl

/-- The real coordinate is standard-continuous on the tubular domain. -/
theorem continuous_custom_coordinate :
    Continuous (fun u : customDomain => realLineCustomHomeomorph u.val) := by
  exact @Topology.IsOpenEmbedding.continuous customDomain ℝ
    (fun u => realLineCustomHomeomorph u.val)
    (TopologicalSpace.induced Subtype.val RealLineTopology)
    (inferInstance : TopologicalSpace ℝ) isOpenEmbedding_customCoordinate

/-- Radial contraction is continuous into the modified real topology. -/
theorem continuous_custom_radial :
    @Continuous (Icc (0 : ℝ) 1 × customDomain) ℝ _ RealCustomTopology
      (fun p => realLineCustomHomeomorph
        (TotalSpace.mk' ℝ p.2.val.proj ((p.1 : ℝ) • p.2.val.snd))) := by
  have hk : Continuous (fun p : Icc (0 : ℝ) 1 × customDomain =>
      (p.1 : ℝ) • p.2.val.snd) := by
    apply Continuous.smul (continuous_subtypeVal.comp continuous_fst)
    simpa [Function.comp_def] using continuous_custom_coordinate.comp continuous_snd
  simp only [realLineCustomHomeomorph_apply]
  apply continuous_to_isolatedPointTopology hk
  intro p
  have ht : |(p.1 : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg p.1.property.1]
    exact p.1.property.2
  have hv : |p.2.val.snd| < 1 := by
    rw [abs_lt]
    exact p.2.property
  have hprod : |(p.1 : ℝ) * p.2.val.snd| < 1 := by
    rw [abs_mul]
    calc
      |(p.1 : ℝ)| * |p.2.val.snd| ≤ 1 * |p.2.val.snd| :=
        mul_le_mul_of_nonneg_right ht (abs_nonneg _)
      _ < 1 := by simpa using hv
  rw [smul_eq_mul]
  have hlt : (p.1 : ℝ) * p.2.val.snd < 1 := lt_of_abs_lt hprod
  linarith

/-- Identity and every ambient homeomorphism fixing zero give tubular neighbourhoods on the common
modified domain. -/
theorem isTubularNeighborhood_custom (k : ℝ ≃ₜ ℝ) (hk : k 0 = 0) :
    IsTubularNeighborhood customCore customDomain
      (fun u => k (realLineCustomHomeomorph u.val)) where
  isOpen := by
    change IsOpen (realLineCustomHomeomorph ⁻¹' Set.Ioo (-1 : ℝ) 1)
    exact (@Homeomorph.isOpen_preimage RealLineTotal ℝ RealLineTopology RealCustomTopology
      realLineCustomHomeomorph (Set.Ioo (-1 : ℝ) 1)).2
      (isOpen_isolatedPointTopology_of_isOpen (p := (2 : ℝ)) isOpen_Ioo)
  zero_mem x := by
    change realLineCustomHomeomorph (zeroSection ℝ RealLineFiber x) ∈ Set.Ioo (-1 : ℝ) 1
    simp [zeroSection]
  fiberwise_starConvex x := by
    have hx : {v : RealLineFiber x | (⟨x, v⟩ : RealLineTotal) ∈ customDomain} =
        Set.Ioo (-1 : ℝ) 1 := by
      cases x
      ext v
      simp [customDomain]
    rw [hx]
    exact (convex_Ioo _ _).starConvex (by norm_num)
  isOpenEmbedding := by
    exact k.isOpenEmbedding.comp isOpenEmbedding_customCoordinate
  isEmbedding_f := IsEmbedding.of_subsingleton _
  map_zeroSection x := by
    change k (realLineCustomHomeomorph (zeroSection ℝ RealLineFiber x)) = customCore x
    rw [show realLineCustomHomeomorph (zeroSection ℝ RealLineFiber x) = 0 by
      rw [realLineCustomHomeomorph_apply]
      rfl, hk]
    rfl
  continuous_radial := by
    simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using
      @Continuous.comp (Icc (0 : ℝ) 1 × customDomain) ℝ RealLineTotal _ RealCustomTopology
        RealLineTopology _ _
        (@Homeomorph.continuous ℝ RealLineTotal RealCustomTopology RealLineTopology
          (@Homeomorph.symm RealLineTotal ℝ RealLineTopology RealCustomTopology
            realLineCustomHomeomorph)) continuous_custom_radial

/-- The identity identification on the modified trivial line is tubular. -/
theorem isTubularNeighborhood_customIdentity :
    IsTubularNeighborhood customCore customDomain
      (fun u => realLineCustomHomeomorph u.val) :=
  isTubularNeighborhood_custom (Homeomorph.refl ℝ) rfl

/-- The reflected identification on the modified trivial line is tubular. -/
theorem isTubularNeighborhood_customReflection :
    IsTubularNeighborhood customCore customDomain
      (fun u => -realLineCustomHomeomorph u.val) :=
  isTubularNeighborhood_custom (Homeomorph.neg ℝ) (by simp)


/-- Conjugate a total-space comparison to the modified real coordinate. -/
@[expose] def customRealHomeomorph (Φ : FiberwiseLinearHomeomorph ℝ RealLineFiber) :
    @Homeomorph ℝ ℝ RealCustomTopology RealCustomTopology :=
  @Homeomorph.trans ℝ RealLineTotal ℝ RealCustomTopology RealLineTopology RealCustomTopology
    (@Homeomorph.symm RealLineTotal ℝ RealLineTopology RealCustomTopology realLineCustomHomeomorph)
    (@Homeomorph.trans RealLineTotal RealLineTotal ℝ RealLineTopology RealLineTopology
      RealCustomTopology Φ.toHomeomorph realLineCustomHomeomorph)

/-- In coordinates, comparison is exactly its fibre-linear map. -/
theorem customRealHomeomorph_apply (Φ : FiberwiseLinearHomeomorph ℝ RealLineFiber)
    (x : PUnit.{1}) (v : ℝ) : customRealHomeomorph Φ v = Φ.linear x v := by
  cases x
  simp only [customRealHomeomorph, Homeomorph.trans_apply, realLineCustomHomeomorph_symm_apply]
  rw [Φ.apply_eq, realLineCustomHomeomorph_apply]

/-- Every comparison fixes the unique isolated point `2`. -/
theorem customRealHomeomorph_two (Φ : FiberwiseLinearHomeomorph ℝ RealLineFiber) :
    customRealHomeomorph Φ 2 = 2 := by
  have hopen : @IsOpen ℝ RealCustomTopology {customRealHomeomorph Φ 2} := by
    rw [← Set.image_singleton]
    exact (@Homeomorph.isOpenMap ℝ ℝ RealCustomTopology RealCustomTopology
      (customRealHomeomorph Φ)) {2} (isOpen_singleton_isolatedPointTopology (2 : ℝ))
  exact eq_of_isOpen_singleton_isolatedPointTopology hopen

/-- The fibre-linear map of every comparison is the identity. -/
theorem linear_apply_of_customComparison (Φ : FiberwiseLinearHomeomorph ℝ RealLineFiber)
    (x : PUnit.{1}) (v : ℝ) : Φ.linear x v = v := by
  cases x
  have h2 : Φ.linear PUnit.unit (2 : ℝ) = 2 := by
    rw [← customRealHomeomorph_apply Φ PUnit.unit]
    exact customRealHomeomorph_two Φ
  have h : (2 : ℝ) • Φ.linear PUnit.unit 1 = 2 := by
    rw [← (Φ.linear PUnit.unit).map_smul]
    norm_num [h2]
  have h1 : Φ.linear PUnit.unit (1 : ℝ) = 1 := by
    have h' : (2 : ℝ) * Φ.linear PUnit.unit 1 = 2 := by
      simpa only [smul_eq_mul] using h
    nlinarith
  calc
    Φ.linear PUnit.unit v = Φ.linear PUnit.unit (v • (1 : ℝ)) := by simp
    _ = v • Φ.linear PUnit.unit 1 := (Φ.linear PUnit.unit).map_smul _ _
    _ = v := by rw [h1]; simp

/-- Every fibrewise-linear comparison is the identity on the modified total space. -/
theorem customComparison_apply (Φ : FiberwiseLinearHomeomorph ℝ RealLineFiber)
    (p : RealLineTotal) : Φ.toHomeomorph p = p := by
  rw [Φ.apply_eq]
  refine TotalSpace.ext (x := (⟨p.proj, Φ.linear p.proj p.snd⟩ : RealLineTotal)) (y := p) rfl ?_
  simp only [linear_apply_of_customComparison]
  rfl


/-- The bare topological tubular interface does not imply corrected uniqueness: identity and
reflection on this model cannot satisfy its endpoint law on any common domain. -/
theorem no_customCorrectedIsotopy {U : Set RealLineTotal}
    (I : TubularIsotopyLinearComparison customCore U
      (fun u => realLineCustomHomeomorph u.val)
      (fun u => -realLineCustomHomeomorph u.val)) : False := by
  let V : Set ℝ := realLineCustomHomeomorph '' U
  have hV : @IsOpen ℝ RealCustomTopology V :=
    (@Homeomorph.isOpen_image RealLineTotal ℝ RealLineTopology RealCustomTopology
      realLineCustomHomeomorph U).2 (I.isTubularIsotopy.slice 0).isOpen
  have h0V : (0 : ℝ) ∈ V := by
    refine ⟨zeroSection ℝ RealLineFiber PUnit.unit,
      (I.isTubularIsotopy.slice 0).zero_mem PUnit.unit, ?_⟩
    simp [realLineCustomHomeomorph_apply, zeroSection]
  have hVstd : IsOpen (V \ {(2 : ℝ)}) := hV
  obtain ⟨ε, hε, hball⟩ := (Metric.isOpen_iff.mp hVstd) 0 ⟨h0V, by norm_num⟩
  have hvball : (ε / 2 : ℝ) ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (half_pos hε).le]
    exact half_lt_self hε
  have hv : (ε / 2 : ℝ) ∈ V \ {(2 : ℝ)} := hball hvball
  rcases hv.1 with ⟨u, huU, hu⟩
  let u' : U := ⟨u, huU⟩
  have hu' : realLineCustomHomeomorph u'.val = ε / 2 := hu
  have hrestrict : I.comparison.restrict I.mapsTo u' = u' := by
    apply Subtype.ext
    exact customComparison_apply I.comparison u
  have h0 : I.H (0, u') = ε / 2 := (I.endpoint_zero u').trans hu'
  have h1 : I.H (1, u') = -(ε / 2) := by
    rw [I.endpoint_one, hrestrict, hu']
  let γ : unitInterval → ℝ := fun t => I.H (t, u')
  have hγ : Continuous γ := by
    simpa only [γ, Function.comp_def, id_eq] using I.isTubularIsotopy.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hz : (0 : ℝ) ∈ Icc (γ 1) (γ 0) := by
    rw [show γ 0 = ε / 2 from h0, show γ 1 = -(ε / 2) from h1]
    exact ⟨by linarith, by linarith⟩
  have hzrange : (0 : ℝ) ∈ range γ :=
    intermediate_value_univ (1 : unitInterval) (0 : unitInterval) hγ hz
  obtain ⟨t, ht⟩ := hzrange
  let T := I.isTubularIsotopy.slice t
  let z : U := ⟨zeroSection ℝ RealLineFiber PUnit.unit, T.zero_mem PUnit.unit⟩
  have hz0 : I.H (t, z) = 0 := T.map_zeroSection PUnit.unit
  have ht0 : I.H (t, u') = 0 := ht
  have heq : u' = z := T.isOpenEmbedding.injective (ht0.trans hz0.symm)
  have hv0 : (ε / 2 : ℝ) = 0 := by
    have hc := congrArg (fun w : U => realLineCustomHomeomorph w.val) heq
    rw [hu'] at hc
    simpa [z, zeroSection] using hc
  linarith

end TauCeti.TubularInterfaceObstruction
