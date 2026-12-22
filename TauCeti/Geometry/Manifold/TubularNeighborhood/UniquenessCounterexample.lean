/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.TubularNeighborhood.Basic
public import TauCeti.Topology.Compactness.Normed
public import Mathlib.Topology.FiberBundle.Constructions
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.UnitInterval

/-!
# The reflection obstruction to literal tubular-neighborhood uniqueness

Hirsch's uniqueness theorem compares two tubular neighborhoods by an isotopy **and** a
vector-bundle isomorphism. The linear comparison is essential: identity and reflection of a real
line are tubular neighborhoods of the origin, but they are not joined by an isotopy fixing the
origin whose endpoints are literally these two maps.

This file formalizes that obstruction with time-dependent domains. The total time--space domain is
open, every time slice carries `TauCeti.IsTubularNeighborhood`, the identification is jointly
continuous, and both endpoint domains equal a common domain `W`. Compactness of the time interval
supplies a nonzero vertical path in every slice. Injectivity and the zero-section law imply that
the identification is nonzero along this path, while the endpoint values have opposite signs,
contradicting the intermediate value theorem.

Thus a formalization of Hirsch's theorem must include the linear comparison at an endpoint (or an
additional hypothesis putting the transition in the identity isotopy class). Merely shrinking to a
common domain does not remove the reflection obstruction. Openness of the total domain is used;
requiring only open slices would define a weaker, nonstandard notion of isotopy of open charts.

## Main declarations

* `TauCeti.TubularNeighborhoodIsotopy`: identification isotopies on a common endpoint domain.
* `TauCeti.isTubularNeighborhood_trivialLine` and
  `TauCeti.isTubularNeighborhood_trivialLine_reflection`: the two tubular models.
* `TauCeti.no_trivialLine_reflection_tubularNeighborhoodIsotopy`: the nonexistence result.

## References

* M. W. Hirsch, *Differential Topology*, Springer GTM 33 (1976), Chapter 4, Theorem 5.3,
  pages 111--113.
* Reinhard Schultz, *The Isotopy Extension Theorem*, pages 5--6, for the reflection example and
  the statement including the vector-bundle isomorphism:
  https://math.ucr.edu/~res/math260s10/isotopyextension.pdf
-/

public section

noncomputable section

open Set Function Topology Bundle

namespace TauCeti

/-- No open-domain isotopy through injective real-line maps fixing zero joins
`id` and `-id`, even with time-dependent domains. -/
theorem no_line_reflection_isotopy (D : Set (unitInterval × ℝ)) (H : unitInterval × ℝ → ℝ)
    (hD : IsOpen D) (hmem : ∀ t, (t, 0) ∈ D) (hH : ContinuousOn H D)
    (hinj : ∀ t, Injective (fun x : {x // (t, x) ∈ D} ↦ H (t, x.val)))
    (hzero : ∀ t, H (t, 0) = 0) (hzero_end : ∀ x, (0, x) ∈ D → H (0, x) = x)
    (hone_end : ∀ x, (1, x) ∈ D → H (1, x) = -x) : False := by
  obtain ⟨δ, hδ, hδD⟩ := isCompact_univ.exists_pos_forall_norm_lt
    (Q := fun (x : ℝ) (t : unitInterval) ↦ (t, x) ∈ D) fun t _ ↦
      (hD.preimage continuous_swap).mem_nhds (hmem t)
  let a := δ / 2
  have ha : 0 < a := half_pos hδ
  have haδ : ‖a‖ < δ := by
    rw [Real.norm_eq_abs, abs_of_pos ha]
    exact half_lt_self hδ
  have hamem (t : unitInterval) : (t, a) ∈ D := hδD haδ t (mem_univ t)
  let u : unitInterval → D := fun t ↦ ⟨(t, a), hamem t⟩
  have hu : Continuous u := (continuous_id.prodMk continuous_const).subtype_mk _
  let q : unitInterval → ℝ := fun t ↦ H (u t)
  have hq : Continuous q :=
    hH.comp_continuous (continuous_subtypeVal.comp hu) fun t ↦ (u t).property
  have hq0 : q 0 = a := hzero_end a (hamem 0)
  have hq1 : q 1 = -a := hone_end a (hamem 1)
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge (c := 0) hq
    ⟨1, by rw [hq1]; exact neg_nonpos.mpr ha.le⟩ ⟨0, by rw [hq0]; exact ha.le⟩
  have heq : (⟨a, hamem t⟩ : {x // (t, x) ∈ D}) = ⟨0, hmem t⟩ :=
    hinj t (ht.trans (hzero t).symm)
  exact ha.ne' (congrArg Subtype.val heq)

variable {B F N : Type*} {E : B → Type*}
variable [TopologicalSpace B] [TopologicalSpace (TotalSpace F E)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace N]

/-- An isotopy of tubular identification data on a common endpoint domain.
The total domain is open and all slices are tubular neighborhoods of the same core. -/
structure TubularNeighborhoodIsotopy (f : B → N) (W : Set (TotalSpace F E))
    (toFun₀ toFun₁ : W → N) where
  /-- The time--space domain of the identification isotopy. -/
  domain : Set (unitInterval × TotalSpace F E)
  /-- The total domain is open, so the isotopy is one of open charts. -/
  isOpen_domain : IsOpen domain
  /-- The time-dependent identification, extended arbitrarily off its domain. -/
  toFun : unitInterval × TotalSpace F E → N
  /-- The identification is jointly continuous on its total domain. -/
  continuousOn_toFun : ContinuousOn toFun domain
  /-- The initial slice is the common endpoint domain. -/
  zero_domain : ∀ p, (0, p) ∈ domain ↔ p ∈ W
  /-- The final slice is the same common endpoint domain. -/
  one_domain : ∀ p, (1, p) ∈ domain ↔ p ∈ W
  /-- Every time slice carries tubular-neighborhood data for the fixed core. -/
  isTubularNeighborhood (t : unitInterval) :
    IsTubularNeighborhood f {p | (t, p) ∈ domain} fun u ↦ toFun (t, u.val)
  /-- The initial identification is the prescribed restriction to the common domain. -/
  map_zero (u : W) : toFun (0, u.val) = toFun₀ u
  /-- The final identification is the prescribed restriction to the common domain. -/
  map_one (u : W) : toFun (1, u.val) = toFun₁ u

/-- The total space of the trivial real line over a point, identified with `ℝ`. -/
noncomputable def trivialLineHomeomorph : TotalSpace ℝ (Trivial Unit ℝ) ≃ₜ ℝ :=
  (Trivial.homeomorphProd Unit ℝ).trans (Homeomorph.uniqueProd Unit ℝ)

@[simp] theorem trivialLineHomeomorph_apply (p : TotalSpace ℝ (Trivial Unit ℝ)) :
    trivialLineHomeomorph p = p.snd := by
  rfl

@[simp] theorem trivialLineHomeomorph_symm_apply (x : ℝ) :
    trivialLineHomeomorph.symm x = (⟨(), x⟩ : TotalSpace ℝ (Trivial Unit ℝ)) := by
  apply trivialLineHomeomorph.injective
  rfl

/-- Any homeomorphism of the trivial line total space with `ℝ` sending the zero
section to zero is tubular-neighborhood data for the point core. -/
theorem isTubularNeighborhood_trivialLineHomeomorph
    (e : TotalSpace ℝ (Trivial Unit ℝ) ≃ₜ ℝ)
    (he : ∀ x, e (zeroSection ℝ (Trivial Unit ℝ) x) = 0) :
    IsTubularNeighborhood (fun _ : Unit ↦ (0 : ℝ)) Set.univ
      (fun u : (Set.univ : Set (TotalSpace ℝ (Trivial Unit ℝ))) ↦ e u.val) where
  isOpen := isOpen_univ
  zero_mem _ := mem_univ _
  fiberwise_starConvex _ := by simpa using starConvex_univ (𝕜 := ℝ) (0 : ℝ)
  isOpenEmbedding := e.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal
  isEmbedding_f := (IsInducing.of_subsingleton _).isEmbedding
  map_zeroSection x := by simpa using he x
  continuous_radial := by
    apply (Trivial.isInducing_toProd Unit ℝ).continuous_iff.2
    have h : Continuous (fun p : Icc (0 : ℝ) 1 ×
        (Set.univ : Set (TotalSpace ℝ (Trivial Unit ℝ))) ↦
        (p.2.val.proj, (p.1 : ℝ) • p.2.val.snd)) :=
      ((continuous_fst.comp (Trivial.isInducing_toProd Unit ℝ).continuous).comp
        (continuous_subtypeVal.comp continuous_snd)).prodMk
        ((continuous_subtypeVal.comp continuous_fst).smul
          ((continuous_snd.comp (Trivial.isInducing_toProd Unit ℝ).continuous).comp
            (continuous_subtypeVal.comp continuous_snd)))
    simpa only [Function.comp_def, TotalSpace.toProd, Equiv.coe_fn_mk] using h

/-- The identity identification of the trivial real line is tubular data. -/
theorem isTubularNeighborhood_trivialLine :
    IsTubularNeighborhood (fun _ : Unit ↦ (0 : ℝ)) Set.univ
      (fun u : (Set.univ : Set (TotalSpace ℝ (Trivial Unit ℝ))) ↦
        trivialLineHomeomorph u.val) :=
  isTubularNeighborhood_trivialLineHomeomorph trivialLineHomeomorph fun _ ↦ rfl

/-- Reflection of the trivial real line is tubular data for the same point core. -/
theorem isTubularNeighborhood_trivialLine_reflection :
    IsTubularNeighborhood (fun _ : Unit ↦ (0 : ℝ)) Set.univ
      (fun u : (Set.univ : Set (TotalSpace ℝ (Trivial Unit ℝ))) ↦
        -trivialLineHomeomorph u.val) := by
  let e := trivialLineHomeomorph.trans (Homeomorph.neg ℝ)
  apply isTubularNeighborhood_trivialLineHomeomorph e
  intro x
  change -trivialLineHomeomorph (zeroSection ℝ (Trivial Unit ℝ) x) = 0
  rw [show trivialLineHomeomorph (zeroSection ℝ (Trivial Unit ℝ) x) = 0 from rfl]
  exact neg_zero

/-- Identity and reflection of the trivial real line are not isotopic through
tubular-neighborhood data with literal endpoint restrictions. -/
theorem no_trivialLine_reflection_tubularNeighborhoodIsotopy
    {W : Set (TotalSpace ℝ (Trivial Unit ℝ))}
    (H : TubularNeighborhoodIsotopy (fun _ : Unit ↦ (0 : ℝ)) W
      (fun u ↦ trivialLineHomeomorph u.val)
      (fun u ↦ -trivialLineHomeomorph u.val)) : False := by
  let e := (Homeomorph.refl unitInterval).prodCongr trivialLineHomeomorph
  let D := e.symm ⁻¹' H.domain
  let K := H.toFun ∘ e.symm
  have he0 (t : unitInterval) : e.symm (t, 0) =
      (t, zeroSection ℝ (Trivial Unit ℝ) ()) := by
    apply Prod.ext rfl
    exact trivialLineHomeomorph.injective rfl
  have hmem (t : unitInterval) : (t, 0) ∈ D := by
    change e.symm (t, 0) ∈ H.domain
    rw [he0]
    exact (H.isTubularNeighborhood t).zero_mem ()
  have hK : ContinuousOn K D := H.continuousOn_toFun.comp e.symm.continuous.continuousOn
    fun _ hx ↦ hx
  have hinj (t : unitInterval) : Injective (fun x : {x // (t, x) ∈ D} ↦ K (t, x.val)) := by
    intro x y hxy
    let x' : {p // (t, p) ∈ H.domain} := ⟨trivialLineHomeomorph.symm x.val, x.property⟩
    let y' : {p // (t, p) ∈ H.domain} := ⟨trivialLineHomeomorph.symm y.val, y.property⟩
    have hxy' : x' = y' := (H.isTubularNeighborhood t).isOpenEmbedding.injective hxy
    apply Subtype.ext
    have hs := congrArg (fun u : {p // (t, p) ∈ H.domain} ↦ u.val) hxy'
    dsimp only [x', y'] at hs
    exact trivialLineHomeomorph.symm.injective hs
  refine no_line_reflection_isotopy D K (e.symm.isOpen_preimage.mpr H.isOpen_domain)
    hmem hK hinj (fun t ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · change H.toFun (e.symm (t, 0)) = 0
    rw [he0 t]
    exact (H.isTubularNeighborhood t).map_zeroSection ()
  · have hxW : trivialLineHomeomorph.symm x ∈ W := (H.zero_domain _).mp hx
    simpa [K, e] using H.map_zero ⟨trivialLineHomeomorph.symm x, hxW⟩
  · have hxW : trivialLineHomeomorph.symm x ∈ W := (H.one_domain _).mp hx
    simpa [K, e] using H.map_one ⟨trivialLineHomeomorph.symm x, hxW⟩

end TauCeti
