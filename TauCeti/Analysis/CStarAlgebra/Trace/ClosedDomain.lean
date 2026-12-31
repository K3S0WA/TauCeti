/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Ideal
public import TauCeti.Analysis.CStarAlgebra.Trace.Domain
import TauCeti.Analysis.CStarAlgebra.Hereditary.Ideal
import TauCeti.Analysis.CStarAlgebra.Trace.Density

/-!
# Reduction of a trace to its closed domain

Let `τ` be a trace on a C⋆-algebra `B` (`TauCeti.IsTrace`), possibly unbounded. The norm closure
`I_τ` of its domain `𝔪_τ` is a closed two-sided ideal, the *closed domain*
`TauCeti.IsTrace.closedDomain`, and all information about `τ` is contained in its restriction to
the C⋆-algebra `I_τ`:

* `τ(x) = ∞` for every positive `x ∉ I_τ` (`TauCeti.IsTrace.map_eq_top_of_notMem_closedDomain`),
  and `I_τ` is the smallest closed two-sided ideal with this property
  (`TauCeti.IsTrace.closedDomain_le_iff`);
* the restriction of `τ` to `I_τ` is a densely defined trace
  (`TauCeti.IsTrace.isDenselyDefined_comp_closedDomain`);
* `τ` is lower semicontinuous iff its restriction to `I_τ` is
  (`TauCeti.IsTrace.lowerSemicontinuousOn_comp_closedDomain_iff`).

So questions about a lower semicontinuous trace reduce to a densely defined one. The trace `τ`
itself is densely defined iff `I_τ = B` (`TauCeti.IsTrace.closedDomain_eq_top_iff`).

The first item is immediate, since a positive `x` with `τ(x) < ∞` lies in `𝔪_τ`. For the second,
`𝔪_τ` is dense in `I_τ` and contained in `𝔫_τ`, and a trace is densely defined as soon as its
square-integrable elements are dense. For the third, `τ` is constant equal to `∞` on the positive
elements of the open set `B ∖ I_τ`, so near a point of this set there is nothing to prove, and near
a point of `I_τ` only the values on `I_τ` matter.

## Main definitions

* `TauCeti.IsTrace.closedDomain`: the norm closure of the domain of a trace, as a two-sided ideal.

## References

* Jacques Dixmier, *Traces sur les C*-algèbres*, Ann. Inst. Fourier (Grenoble) 13 (1963),
  219–262.
-/

public section

open scoped ENNReal
open Filter Topology

namespace TauCeti.IsTrace

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {τ : B → ℝ≥0∞}

/-- The **closed domain** `I_τ` of a trace: the norm closure of its domain `𝔪_τ`, a closed
two-sided ideal. -/
def closedDomain (hτ : IsTrace τ) : TwoSidedIdeal B :=
  hτ.domainIdeal.topologicalClosure

/-- The carrier of `hτ.closedDomain` is the closure of `𝔪_τ`. -/
@[simp]
theorem coe_closedDomain (hτ : IsTrace τ) :
    (hτ.closedDomain : Set B) = closure (domain τ : Set B) := by
  rw [closedDomain, TwoSidedIdeal.coe_topologicalClosure, coe_domainIdeal]

/-- Membership in `hτ.closedDomain` is membership in the closure of `𝔪_τ`. -/
theorem mem_closedDomain (hτ : IsTrace τ) {x : B} :
    x ∈ hτ.closedDomain ↔ x ∈ closure (domain τ : Set B) := by
  rw [← SetLike.mem_coe, coe_closedDomain]

/-- The closed domain of a trace is closed. -/
instance isClosed_closedDomain (hτ : IsTrace τ) : IsClosed (hτ.closedDomain : Set B) :=
  hτ.domainIdeal.isClosed_topologicalClosure

/-- The domain `𝔪_τ` is contained in the closed domain. -/
theorem domain_subset_closedDomain (hτ : IsTrace τ) : (domain τ : Set B) ⊆ hτ.closedDomain :=
  hτ.coe_closedDomain ▸ subset_closure

/-- The square-integrable elements `𝔫_τ` are contained in the closed domain. -/
theorem sqIntegrable_subset_closedDomain (hτ : IsTrace τ) : sqIntegrable τ ⊆ hτ.closedDomain :=
  fun _ hx ↦ hτ.closedDomain.star_mul_self_mem_iff_of_isClosed.1
    (hτ.domain_subset_closedDomain (star_mul_self_mem_domain hx))

/-- A trace takes the value `∞` at every positive element outside its closed domain. -/
theorem map_eq_top_of_notMem_closedDomain (hτ : IsTrace τ) {x : B} (hx : 0 ≤ x)
    (hxI : x ∉ hτ.closedDomain) : τ x = ∞ := by
  by_contra h
  exact hxI <| hτ.domain_subset_closedDomain <| finitePart_subset_domain <|
    mem_finitePart.2 ⟨hx, lt_top_iff_ne_top.2 h⟩

/-- The closed domain is the smallest closed two-sided ideal such that the trace takes the value
`∞` at every positive element outside it. -/
theorem closedDomain_le_iff (hτ : IsTrace τ) {J : TwoSidedIdeal B} [hJ : IsClosed (J : Set B)] :
    hτ.closedDomain ≤ J ↔ ∀ x, 0 ≤ x → x ∉ J → τ x = ∞ := by
  refine ⟨fun h x hx hxJ ↦ hτ.map_eq_top_of_notMem_closedDomain hx (mt (@h x) hxJ), fun h ↦ ?_⟩
  refine (TwoSidedIdeal.topologicalClosure_le_iff _ _ hJ).2 fun x hx ↦ ?_
  have hle : domain τ ≤ J.toSubmodule := by
    rw [domain_def, Submodule.span_le]
    intro y hy
    by_contra hyJ
    exact (mem_finitePart.1 hy).2.ne (h y (mem_finitePart.1 hy).1 hyJ)
  exact hle (hτ.mem_domainIdeal.1 hx)

/-- A trace is densely defined iff its closed domain is the whole algebra. -/
theorem closedDomain_eq_top_iff (hτ : IsTrace τ) : hτ.closedDomain = ⊤ ↔ IsDenselyDefined τ := by
  rw [hτ.isDenselyDefined_iff_dense_domain, dense_iff_closure_eq, ← coe_closedDomain,
    ← SetLike.coe_set_eq, TwoSidedIdeal.coe_top]

/-- The restriction of a trace to its closed domain is densely defined. It is a trace by
`TauCeti.IsTrace.comp`. -/
theorem isDenselyDefined_comp_closedDomain (hτ : IsTrace τ) :
    IsDenselyDefined (τ ∘ hτ.closedDomain.starAlgHom) := by
  refine (hτ.comp _).isDenselyDefined_of_dense_sqIntegrable <|
    hτ.closedDomain.isometry_starAlgHom.isUniformInducing.isInducing.dense_iff.2 fun x ↦ ?_
  rw [TwoSidedIdeal.starAlgHom_apply]
  refine closure_mono (fun y hy ↦ ?_) (hτ.mem_closedDomain.1 x.property)
  refine ⟨⟨y, hτ.domain_subset_closedDomain hy⟩, mem_sqIntegrable.2 ?_, by simp⟩
  simpa using mem_sqIntegrable.1 (hτ.domain_subset_sqIntegrable hy)

/-- A trace is lower semicontinuous on `B₊` iff its restriction to its closed domain is lower
semicontinuous on the positive cone there. -/
theorem lowerSemicontinuousOn_comp_closedDomain_iff (hτ : IsTrace τ) :
    LowerSemicontinuousOn (τ ∘ hτ.closedDomain.starAlgHom) {x | 0 ≤ x} ↔
      LowerSemicontinuousOn τ {x | 0 ≤ x} := by
  simp only [TwoSidedIdeal.coe_starAlgHom]
  refine ⟨fun h x hx t ht ↦ ?_, fun h ↦ h.comp continuous_subtypeVal.continuousOn fun _ hx ↦ hx⟩
  by_cases hxI : x ∈ hτ.closedDomain
  · -- Near a point of `I_τ`, `τ > t` on `I_τ` by hypothesis and `τ = ∞` outside `I_τ`.
    have hev := eventually_nhdsWithin_iff.1 (h ⟨x, hxI⟩ hx t ht)
    rw [IsInducing.subtypeVal.nhds_eq_comap, eventually_comap] at hev
    filter_upwards [mem_nhdsWithin_of_mem_nhds hev, eventually_mem_nhdsWithin] with y hy hy₀
    by_cases hyI : y ∈ hτ.closedDomain
    · exact hy ⟨y, hyI⟩ rfl hy₀
    · exact (hτ.map_eq_top_of_notMem_closedDomain hy₀ hyI).symm ▸ ht.trans_le le_top
  · -- Outside the closed ideal `I_τ`, `τ = ∞`.
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (hτ.isClosed_closedDomain.isOpen_compl.mem_nhds hxI), eventually_mem_nhdsWithin] with y hy hy₀
    exact (hτ.map_eq_top_of_notMem_closedDomain hy₀ hy).symm ▸ ht.trans_le le_top

end TauCeti.IsTrace
