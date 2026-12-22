/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
public import TauCeti.Geometry.Manifold.Morse.Triad.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Vanishing
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.PartitionOfUnity.LocallyConstant
import TauCeti.Geometry.Manifold.Morse.Generic.Basic
import TauCeti.Geometry.Manifold.Morse.ScalarComposition
import TauCeti.Topology.Algebra.Ring.InjectiveAffine
import TauCeti.Geometry.Manifold.Boundary.DefiningFunction.Basic
import TauCeti.Geometry.Manifold.Boundary.Interior
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
public import TauCeti.Geometry.Manifold.ModelTransport.Interior
import TauCeti.Geometry.Manifold.Morse.Generic.Relative
import TauCeti.Geometry.Manifold.Morse.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
public import TauCeti.Geometry.Manifold.Morse.ModelTransport

/-!
# Separating critical values: the existence of excellent functions

A function is excellent (`TauCeti.IsExcellent`) when it is Morse on the interior and takes pairwise
distinct values at its critical points. This file shows that, on a compact manifold, any function
with finitely many critical points can be made injective on its critical set by an arbitrarily
small perturbation, without moving the critical points or changing the function near them other
than by adding a constant. Consequently excellent functions exist and are dense on compact
boundaryless manifolds, and excellent triad functions exist near any triad function which is Morse
on the interior.

**The perturbation.** Let `F` be the finite critical set of `f`, number its points by an injection
`a`, and choose a smooth function `ψ` equal to the constant `a q` near each critical point `q` and
to `0` near a prescribed closed set `C` disjoint from `F`
(`TauCeti.exists_contMDiffMap_eventually_eq_of_finite`). Consider `g_t = f + t • ψ`. Near `q` the
function `g_t` is `f` plus the constant `t * a q`, so `q` is still a critical point, nondegenerate
if it was, with value `f q + t * a q`. Away from a neighbourhood of `F` the function `f` has no
critical point, and on a compact manifold this is an open condition in the weak Whitney topology
(`TauCeti.isOpen_setOf_forall_mfderiv_eq_zero_imp_mem`), so for small `t` the function `g_t` has no
new critical point. For all small nonzero `t` the values `f q + t * a q` are pairwise distinct
(`TauCeti.eventually_nhdsNE_injective_add_mul`), and `t ↦ g_t` is continuous
(`ContMDiff.continuous_manifoldWeakWhitney`), so such a `t` can be chosen with `g_t` in any
neighbourhood of `f` (`ContMDiffMap.exists_injOn_criticalPoints_of_finite`). The perturbation
vanishes near `C`.

**Consequences.**

* On a compact boundaryless manifold, Morse functions are dense
  (`TauCeti.dense_setOf_isMorse`), so excellent functions are dense in the weak Whitney topology
  (`TauCeti.dense_setOf_isExcellent`), and in particular exist (`TauCeti.exists_isExcellent`).
* On a compact triad `(W; V₀, V₁)` with `∂W = V₀ ∪ V₁`, a triad function which is Morse on the
  interior has excellent triad functions arbitrarily close to it, equal to it near the boundary
  (`TauCeti.IsTriadFunction.exists_isTriadFunction_isExcellent`): the critical points of a triad
  function lie in the interior, so the perturbation can be chosen to vanish near the boundary, and
  having all critical values in `(0, 1)` is an open condition. So an excellent triad function
  exists as soon as a triad function which is Morse on the interior does.
* A closed manifold `X` is the triad `(X; ∅, ∅)`, and an increasing affine change of values maps
  an excellent function on `X` to one with values in `(0, 1)`, so `X` carries an excellent triad
  function (`TauCeti.exists_isTriadFunction_empty_isExcellent`).

## Main results

* `ContMDiffMap.exists_injOn_criticalPoints_of_finite`: on a compact manifold, a smooth function
  with finitely many critical points has arbitrarily close smooth functions with the same critical
  points, those nondegenerate for the function staying nondegenerate, injective on the critical
  set, and equal to the function near a given closed set free of critical points.
* `TauCeti.dense_setOf_isExcellent`: on a compact boundaryless manifold, excellent functions are
  dense in the weak Whitney topology.
* `TauCeti.exists_isExcellent`: a compact boundaryless manifold carries an excellent function.
* `TauCeti.IsTriadFunction.exists_isTriadFunction_isExcellent`: a triad function which is Morse on
  the interior can be approximated by excellent triad functions equal to it near the boundary.
* `TauCeti.exists_isTriadFunction_empty_isExcellent`: a closed manifold `X` carries an excellent
  triad function for the triad `(X; ∅, ∅)`.

## References

* J. Milnor, *Lectures on the h-cobordism theorem*, Princeton University Press, 1965, §2,
  Lemma 2.8 (a Morse function can be modified near its critical points to take distinct values
  there).
* J. Cerf, *La stratification naturelle des espaces de fonctions différentiables réelles et le
  théorème de la pseudo-isotopie*, Publ. Math. IHÉS 39 (1970), Chapter I (excellent functions form
  a dense open set).
-/

public section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology TauCeti.ManifoldWeakWhitney

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

namespace ContMDiffMap

omit [T2Space M] in
/-- Small multiples of `ψ` added to `f` stay in a given neighbourhood of `f` and create no
critical point outside a given open set containing those of `f`. -/
private theorem eventually_add_smul_mem_and_criticalPoints_subset (f ψ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯)
    {O : Set M} (hO : IsOpen O) (hfO : criticalPoints I f ⊆ O) {𝒰 : Set C^∞⟮I, M; 𝓘(ℝ), ℝ⟯}
    (h𝒰 : 𝒰 ∈ 𝓝 f) :
    ∀ᶠ t in 𝓝 (0 : ℝ), f + t • ψ ∈ 𝒰 ∧ criticalPoints I ⇑(f + t • ψ) ⊆ O := by
  have hG : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ fun z : ℝ × M ↦ (f + z.1 • ψ) z.2 :=
    (f.contMDiff.comp contMDiff_snd).add (contMDiff_fst.smul (ψ.contMDiff.comp contMDiff_snd))
  have hc : Continuous fun t : ℝ ↦ f + t • ψ :=
    ContMDiff.continuous_manifoldWeakWhitney (I' := 𝓘(ℝ)) hG
  -- Having all critical points in `O` is an open condition.
  have hopen := isOpen_setOf_forall_mfderiv_eq_zero_imp_mem (I := I) (J := 𝓘(ℝ)) (N := ℝ) (n := ∞)
    (by simp) hO
  have hfO' : f ∈ {h : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ | ∀ x, mfderiv I 𝓘(ℝ) h x = 0 → x ∈ O} :=
    fun x hx0 ↦ hfO (mem_criticalPoints_iff_mfderiv_eq_zero.2 hx0)
  have h := hc.tendsto 0
  rw [zero_smul, add_zero] at h
  filter_upwards [h.eventually (inter_mem h𝒰 (hopen.mem_nhds hfO'))] with t ht
  exact ⟨ht.1, fun x hx ↦ ht.2 x (mem_criticalPoints_iff_mfderiv_eq_zero.1 hx)⟩

/-- **Separating critical values.** On a compact manifold, let `f` be a smooth function with
finitely many critical points and `C` a closed set containing none of them. In every weak Whitney
neighbourhood of `f` there is a smooth function `g` with the same critical points as `f`, those
nondegenerate for `f` being nondegenerate for `g`, taking pairwise distinct values at them, and
equal to `f` near `C`. -/
theorem exists_injOn_criticalPoints_of_finite (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯)
    (hf : (criticalPoints I f).Finite) {C : Set M} (hC : IsClosed C)
    (hCf : Disjoint C (criticalPoints I f)) {𝒰 : Set C^∞⟮I, M; 𝓘(ℝ), ℝ⟯} (h𝒰 : 𝒰 ∈ 𝓝 f) :
    ∃ g ∈ 𝒰, criticalPoints I g = criticalPoints I f ∧
      (∀ x ∈ criticalPoints I f, IsManifoldNondegenerateCriticalPoint I f x →
        IsManifoldNondegenerateCriticalPoint I g x) ∧
      InjOn g (criticalPoints I g) ∧ tsupport (fun y ↦ g y - f y) ⊆ Cᶜ := by
  classical
  set F := criticalPoints I f
  have : Finite F := hf.to_subtype
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin F
  -- Number the critical points: `a` is injective on `F`.
  let a : M → ℝ := fun x ↦ if h : x ∈ F then ((e ⟨x, h⟩ : ℕ) : ℝ) else 0
  have ha (q : F) : a q = ((e q : ℕ) : ℝ) := by simp [a]
  have hainj : Injective fun q : F ↦ a q := fun p q h ↦
    e.injective (Fin.ext (Nat.cast_injective ((ha p).symm.trans (h.trans (ha q)))))
  -- A smooth `ψ`, equal to `0` near `C` and to `a q` on an open neighbourhood `O q` of each `q`.
  obtain ⟨ψ, hψC, hψF⟩ := exists_contMDiffMap_eventually_eq_of_finite I (n := ⊤) hf hC hCf a
  choose O hOψ hOo hqO using fun q : F ↦ (eventually_nhds_iff.1 (hψF q q.property))
  -- For suitable small `t`, `g = f + t • ψ` will do.
  obtain ⟨t, ⟨ht𝒰, htO⟩, htinj⟩ := ((eventually_nhdsWithin_of_eventually_nhds
    (eventually_add_smul_mem_and_criticalPoints_subset f ψ (isOpen_iUnion hOo)
      (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hqO _⟩) h𝒰)).and
    (eventually_nhdsNE_injective_add_mul (fun q : F ↦ f q) hainj)).exists
  -- On `O q`, `g` is `f` plus the constant `t * a q`.
  have hgO (q : F) {x : M} (hx : x ∈ O q) :
      ⇑(f + t • ψ) =ᶠ[𝓝 x] fun y ↦ f y + t * a q := by
    filter_upwards [(hOo q).mem_nhds hx] with y hy
    simp [hOψ q y hy]
  have hcrit : criticalPoints I ⇑(f + t • ψ) = F := by
    refine Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
    · obtain ⟨q, hq⟩ := mem_iUnion.1 (htO hx)
      rw [(hgO q hq).mem_criticalPoints_iff, mem_criticalPoints, TauCeti.mvfderiv_add_const]
        at hx
      exact mem_criticalPoints.2 hx
    · rw [(hgO ⟨x, hx⟩ (hqO _)).mem_criticalPoints_iff, mem_criticalPoints,
        TauCeti.mvfderiv_add_const]
      exact mem_criticalPoints.1 hx
  refine ⟨f + t • ψ, ht𝒰, hcrit, fun x hx hnd ↦ ?_, ?_, ?_⟩
  · -- Near `x`, `g` is `f` plus a constant, so `x` stays nondegenerate.
    refine IsManifoldNondegenerateCriticalPoint.congr_of_eventuallyEq ?_
      (hgO ⟨x, hx⟩ (hqO _)).symm
    rw [isManifoldNondegenerateCriticalPoint_iff] at hnd ⊢
    exact (isNondegenerateCriticalPoint_add_const_iff (f := f ∘ (extChartAt I x).symm) _).2 hnd
  · rw [hcrit]
    intro x hx y hy hxy
    have hval (q : F) : (f + t • ψ) q = f q + t * a q := (hgO q (hqO q)).self_of_nhds
    exact congrArg Subtype.val (htinj (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩)
      ((hval ⟨x, hx⟩).symm.trans (hxy.trans (hval ⟨y, hy⟩))))
  · intro x hx hxC
    refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hx
    filter_upwards [hψC.filter_mono (nhds_le_nhdsSet hxC)] with y hy
    simp [hy]

end ContMDiffMap

namespace TauCeti

/-- **Excellent triad functions near a Morse triad function.** Let `(M; V₀, V₁)` be a compact
triad with `∂M = V₀ ∪ V₁`, and `f` a triad function which is Morse on the interior. Every weak
Whitney neighbourhood of `f` contains an excellent triad function `g` equal to `f` near the
boundary. -/
theorem IsTriadFunction.exists_isTriadFunction_isExcellent {V₀ V₁ : Set M}
    (hV : I.boundary M = V₀ ∪ V₁) {f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯} (hf : IsTriadFunction I V₀ V₁ f)
    (hm : IsMorseOn I f (I.interior M)) {𝒰 : Set C^∞⟮I, M; 𝓘(ℝ), ℝ⟯} (h𝒰 : 𝒰 ∈ 𝓝 f) :
    ∃ g ∈ 𝒰, IsTriadFunction I V₀ V₁ g ∧ IsExcellent I g ∧
      tsupport (fun y ↦ g y - f y) ⊆ (I.boundary M)ᶜ := by
  have hfin : (criticalPoints I f).Finite :=
    hm.finite_criticalPoints_of_subset (f.contMDiff.of_le (by simp))
      hf.criticalPoints_subset_interior
  -- Having all critical values in `(0, 1)` is an open condition.
  have hopen := isOpen_setOf_forall_mfderiv_eq_zero_imp (I := I) (J := 𝓘(ℝ)) (n := ∞)
    (by simp) (isCompact_univ (X := M)) ((isOpen_Ioo (a := (0 : ℝ)) (b := 1)).preimage
      continuous_snd)
  have hf𝒲 : f ∈ {h : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ | ∀ x ∈ univ, mfderiv I 𝓘(ℝ) h x = 0 →
      (x, h x) ∈ Prod.snd ⁻¹' Ioo 0 1} := fun x _ hx ↦
    hf.mapsTo_criticalPoints_Ioo hV.ge (mem_criticalPoints_iff_mfderiv_eq_zero.2 hx)
  obtain ⟨g, ⟨hg𝒰, hg𝒲⟩, hcrit, hnd, hinj, hsupp⟩ :=
    ContMDiffMap.exists_injOn_criticalPoints_of_finite f hfin
      (I.isClosed_boundary (n := ∞) (by simp))
      (I.disjoint_interior_boundary.symm.mono_right hf.criticalPoints_subset_interior)
      (inter_mem h𝒰 (hopen.mem_nhds hf𝒲))
  have hgf {x : M} (hx : x ∈ I.boundary M) : g x = f x :=
    sub_eq_zero.1 (image_eq_zero_of_notMem_tsupport (f := fun y ↦ g y - f y) fun h ↦ hsupp h hx)
  refine ⟨g, hg𝒰, ?_, ⟨(isMorseOn_iff_criticalPoints_of_subset_interior subset_rfl).2
    ⟨g.contMDiff.contMDiffOn, fun x hx hc ↦ ?_⟩, hinj⟩, hsupp⟩
  · refine (isTriadFunction_iff_mapsTo_criticalPoints_Ioo hV g.contMDiff
      (fun x hx ↦ (hgf (hV ▸ Or.inl hx)).trans (hf.apply_eq_zero_iff.2 hx))
      (fun x hx ↦ (hgf (hV ▸ Or.inr hx)).trans (hf.apply_eq_one_iff.2 hx))).2 fun x hx ↦ ?_
    exact hg𝒲 x (mem_univ x) (mem_criticalPoints_iff_mfderiv_eq_zero.1 hx)
  · rw [hcrit] at hc
    exact hnd x hc (hm.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hx hc)

variable [I.Boundaryless]

omit [FiniteDimensional ℝ E] in
/-- **Excellent functions are dense.** On a compact boundaryless finite-dimensional Hausdorff
manifold, the smooth functions which are Morse and take pairwise distinct values at their critical
points are dense in the weak Whitney topology. -/
theorem dense_setOf_isExcellent : Dense {f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ | IsExcellent I f} := by
  rcases isEmpty_or_nonempty M with hM | hM
  · -- On the empty manifold every function is excellent.
    convert dense_univ using 1
    exact eq_univ_of_forall fun f ↦
      isExcellent_of_criticalPoints_eq_empty f.contMDiff (eq_empty_of_isEmpty _)
  have := FiniteDimensional.of_locallyCompact_manifold M I
  refine fun f ↦ mem_closure_iff_nhds.2 fun 𝒰 h𝒰 ↦ ?_
  obtain ⟨𝒱, h𝒱𝒰, h𝒱o, hf𝒱⟩ := mem_nhds_iff.1 h𝒰
  obtain ⟨f', hf'𝒱, hf'⟩ := (dense_setOf_isMorse (I := I) (M := M) (n := ⊤)).inter_open_nonempty
    𝒱 h𝒱o ⟨f, hf𝒱⟩
  obtain ⟨g, hg𝒱, hcrit, hnd, hinj, -⟩ :=
    ContMDiffMap.exists_injOn_criticalPoints_of_finite f'
      (IsMorse.finite_criticalPoints hf') isClosed_empty (empty_disjoint _) (h𝒱o.mem_nhds hf'𝒱)
  refine ⟨g, h𝒱𝒰 hg𝒱, isMorseOn_iff_criticalPoints.2 ⟨g.contMDiff.contMDiffOn, ?_⟩, hinj⟩
  intro x _ hx
  rw [hcrit] at hx
  exact hnd x hx (hf'.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hx)

omit [FiniteDimensional ℝ E] in
/-- **Excellent functions exist** on a compact boundaryless finite-dimensional Hausdorff manifold:
there is a smooth Morse function taking pairwise distinct values at its critical points. -/
theorem exists_isExcellent : ∃ f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯, IsExcellent I f :=
  dense_setOf_isExcellent.nonempty_iff.2 ⟨ContMDiffMap.const 0⟩

omit [FiniteDimensional ℝ E] in
/-- **Closed manifolds carry excellent triad functions.** A compact boundaryless
finite-dimensional Hausdorff manifold `X` is the triad `(X; ∅, ∅)`, and it carries an excellent
triad function for it: a smooth Morse function with values in `(0, 1)` taking pairwise distinct
values at its critical points. -/
theorem exists_isTriadFunction_empty_isExcellent :
    ∃ f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯, IsTriadFunction I ∅ ∅ f ∧ IsExcellent I f := by
  obtain ⟨g, hg⟩ := exists_isExcellent (I := I) (M := M)
  obtain ⟨A, hA⟩ := (isCompact_range g.contMDiff.continuous).isBounded.exists_norm_le
  -- The affine change of values `t ↦ (t + B) / (2 B)`, with `B = |A| + 1`, maps the values of
  -- `g` into `(0, 1)`.
  set B : ℝ := |A| + 1
  have hB : 0 < B := by positivity
  have hgB (x : M) : |g x| < B := by
    have hx := hA (g x) (mem_range_self x)
    rw [Real.norm_eq_abs] at hx
    exact hx.trans_lt ((le_abs_self A).trans_lt (lt_add_one _))
  let φ : ℝ → ℝ := fun t ↦ (2 * B)⁻¹ * t + 2⁻¹
  have hφ' (t : ℝ) : deriv φ t ≠ 0 := by simp [φ, hB.ne']
  have hφ : ContDiff ℝ ∞ φ := by fun_prop
  let f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ := ⟨φ ∘ g, hφ.contMDiff.comp g.contMDiff⟩
  have hcrit : criticalPoints I f = criticalPoints I g := ext fun x ↦
    mem_criticalPoints_scalar_comp_iff (g.contMDiff.mdifferentiableAt (by simp)) (hφ' _)
  have hf01 (x : M) : f x ∈ Ioo 0 1 := by
    have hx := abs_lt.1 (hgB x)
    have hfx : f x = (2 * B)⁻¹ * g x + 2⁻¹ := by simp [f, φ]
    rw [hfx]
    constructor
    · have : (2 * B)⁻¹ * (-B) < (2 * B)⁻¹ * g x := mul_lt_mul_of_pos_left hx.1 (by positivity)
      have h2 : (2 * B)⁻¹ * (-B) = -2⁻¹ := by field_simp
      linarith
    · have : (2 * B)⁻¹ * g x < (2 * B)⁻¹ * B := mul_lt_mul_of_pos_left hx.2 (by positivity)
      have h2 : (2 * B)⁻¹ * B = 2⁻¹ := by field_simp
      linarith
  refine ⟨f, (isTriadFunction_iff_mapsTo_criticalPoints_Ioo
    (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty]) f.contMDiff (by simp)
    (by simp)).2 fun x _ ↦ hf01 x, ?_, ?_⟩
  · exact (hg.isMorseOn_interior.scalar_comp (fun _ _ ↦ hφ.contDiffAt) fun _ _ ↦ hφ' _)
  · rw [hcrit]
    exact ((add_left_injective 2⁻¹).comp
      (mul_right_injective₀ (inv_ne_zero (mul_ne_zero two_ne_zero hB.ne')))).comp_injOn
        hg.injOn_criticalPoints

end TauCeti

/-!
# Existence on compact triads

The constructions below first make a triad function from a global boundary defining function,
then perturb it on a compact neighbourhood of its critical set inside the interior. No collar is
constructed or used. The empty-boundary case is transported from the rescaled boundaryless
existence theorem above.

## Main results

* `TauCeti.triadInterpolant`: interpolation between `a` and `1 - a`, with smoothness, endpoint and
  strict-value APIs.
* `TauCeti.exists_initial_isTriadFunction`: a compact triad modelled on a half-space carries a
  triad function, before any Morse approximation.
* `TauCeti.IsTriadFunction.exists_isTriadFunction_isMorseOn`: relative interior Morse approximation
  with the same exact ends and no boundary critical point.
* `TauCeti.exists_isTriadFunction_isMorseOn`: the unconditional initial Morse triad function.
* `TauCeti.exists_isTriadFunction_isExcellent`: the full excellent-function existence theorem for
  closed disjoint ends whose union is the boundary.
* `TauCeti.exists_isTriadFunction_isExcellent_finite`: the same witness with its finite critical
  set.
* `TauCeti.exists_isTriadFunction_empty_isExcellent_of_boundary_eq_empty`: the empty-boundary case,
  transported from the rescaled boundaryless existence theorem.
-/

namespace TauCeti

variable {M : Type*} [TopologicalSpace M]

/-- Linear interpolation between a function and its reflection in `1/2`. -/
@[expose] noncomputable def triadInterpolant (a χ : M → ℝ) : M → ℝ :=
  fun x ↦ (1 - χ x) * a x + χ x * (1 - a x)

omit [TopologicalSpace M] in
@[simp]
theorem triadInterpolant_apply (a χ : M → ℝ) (x : M) :
    triadInterpolant a χ x = (1 - χ x) * a x + χ x * (1 - a x) := rfl

omit [TopologicalSpace M] in
theorem triadInterpolant_of_zero (a χ : M → ℝ) (x : M) (hx : χ x = 0) :
    triadInterpolant a χ x = a x := by rw [triadInterpolant_apply, hx]; ring

omit [TopologicalSpace M] in
theorem triadInterpolant_of_one (a χ : M → ℝ) (x : M) (hx : χ x = 1) :
    triadInterpolant a χ x = 1 - a x := by rw [triadInterpolant_apply, hx]; ring

omit [TopologicalSpace M] in
theorem triadInterpolant_mem_Ioo {a χ : M → ℝ} {x : M}
    (ha : a x ∈ Ioo (0 : ℝ) 1) (hχ : χ x ∈ Icc (0 : ℝ) 1) :
    triadInterpolant a χ x ∈ Ioo 0 1 := by
  rcases hχ with ⟨hχ0, hχ1⟩
  by_cases h0 : χ x = 0
  · simpa [h0] using ha
  by_cases h1 : χ x = 1
  · simp [h1, ha.1, ha.2]
  have h0' : 0 < χ x := lt_of_le_of_ne hχ0 (Ne.symm h0)
  have h1' : χ x < 1 := lt_of_le_of_ne hχ1 h1
  rw [triadInterpolant_apply]
  constructor <;> nlinarith [mul_pos h0' ha.1, mul_pos (sub_pos.2 h1') ha.1,
    mul_pos h0' (sub_pos.2 ha.2), mul_pos (sub_pos.2 h1') (sub_pos.2 ha.2)]

theorem contMDiff_triadInterpolant {n : ℕ} {a χ : M → ℝ}
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {k : ℕ∞ω}
    (ha : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) k a)
    (hχ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) k χ) :
    ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) k (triadInterpolant a χ) := by
  exact ((contMDiff_const.sub hχ).mul ha).add (hχ.mul (contMDiff_const.sub ha))

variable {n : ℕ} [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]

/-- Every compact triad modelled on a half-space has a triad function. The two ends are closed,
disjoint, and their union is exactly the boundary; either may be empty. -/
theorem exists_initial_isTriadFunction {V₀ V₁ : Set M}
    (hV : (𝓡∂ (n + 1)).boundary M = V₀ ∪ V₁) (hV₀ : IsClosed V₀)
    (hV₁ : IsClosed V₁) (hd : Disjoint V₀ V₁) :
    ∃ f : C^∞⟮𝓡∂ (n + 1), M; 𝓘(ℝ), ℝ⟯,
      IsTriadFunction (𝓡∂ (n + 1)) V₀ V₁ f := by
  obtain ⟨ρ, hρ⟩ := exists_isBoundaryDefiningFunctionOn_univ (n := n) (M := M)
  obtain ⟨χ, hχ₀, hχ₁, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓡∂ (n + 1)) (n := ⊤) hV₀ hV₁ hd
  let a : M → ℝ := fun x ↦ ρ x / (1 + (ρ x)^2)
  have hρsmooth : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ ρ :=
    contMDiffOn_univ.1 hρ.contMDiffOn
  let f : C^∞⟮𝓡∂ (n + 1), M; 𝓘(ℝ), ℝ⟯ :=
    ⟨triadInterpolant a χ, contMDiff_triadInterpolant
      (hρsmooth.div₀ (contMDiff_const.add (hρsmooth.pow 2)) (fun x ↦ by positivity))
      χ.contMDiff⟩
  have ha0 {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M) : a x = 0 := by
    simp [a, hρ.eq_zero x (mem_univ x) hx]
  have ha_lt (x : M) : a x < 1 := by
    have hd : 0 < 1 + (ρ x)^2 := by positivity
    change ρ x / (1 + (ρ x)^2) < 1
    rw [div_lt_one hd]
    nlinarith [sq_nonneg (2 * ρ x - 1)]
  have ha_pos {x : M} (hx : x ∈ (𝓡∂ (n + 1)).interior M) : 0 < a x := by
    exact div_pos (hρ.pos x (mem_univ x) hx) (by positivity)
  have ha_noncritical {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M) :
      x ∉ criticalPoints (𝓡∂ (n + 1)) a := by
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 0 := hasDerivAt_id 0
    have hsq : HasDerivAt (fun t : ℝ ↦ t^2) 0 0 := by
      convert hid.pow 2 using 1
      norm_num
    have hden : HasDerivAt (fun t : ℝ ↦ 1 + t^2) 0 0 := by
      simpa using hsq.const_add 1
    have hφ : HasDerivAt (fun t : ℝ ↦ t / (1 + t^2)) 1 0 := by
      convert hid.div hden (by norm_num) using 1
      norm_num
    have hρ0 : ρ x = 0 := hρ.eq_zero x (mem_univ x) hx
    simp only [a]
    rw [show (fun x ↦ ρ x / (1 + (ρ x)^2)) =
      (fun t : ℝ ↦ t / (1 + t^2)) ∘ ρ from rfl]
    rw [mem_criticalPoints_scalar_comp_iff (hρsmooth.mdifferentiableAt (by simp))
      (by rw [hρ0, hφ.deriv]; exact one_ne_zero :
        deriv (fun t : ℝ ↦ t / (1 + t^2)) (ρ x) ≠ 0)]
    exact fun hc ↦ hρ.mvfderiv_ne_zero x (mem_univ x) hx (mem_criticalPoints.1 hc)
  have hnc {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M) :
      x ∉ criticalPoints (𝓡∂ (n + 1)) f := by
    rcases hV.le hx with hxV | hxV
    · have heq : f =ᶠ[𝓝 x] a := by
        filter_upwards [hχ₀.filter_mono (nhds_le_nhdsSet hxV)] with y hy
        exact triadInterpolant_of_zero a χ y hy
      rw [heq.mem_criticalPoints_iff]
      exact ha_noncritical hx
    · have heq : f =ᶠ[𝓝 x] fun y ↦ 1 - a y := by
        filter_upwards [hχ₁.filter_mono (nhds_le_nhdsSet hxV)] with y hy
        exact triadInterpolant_of_one a χ y hy
      rw [heq.mem_criticalPoints_iff]
      have hfun : (fun y ↦ 1 - a y) = (fun y ↦ -a y + 1) := by funext y; ring
      rw [hfun, mem_criticalPoints, TauCeti.mvfderiv_add_const]
      have hc : x ∉ criticalPoints (𝓡∂ (n + 1)) (-a) := by
        simpa only [criticalPoints_neg] using ha_noncritical hx
      exact fun h ↦ hc (mem_criticalPoints.2 h)
  have hmap : MapsTo f (criticalPoints (𝓡∂ (n + 1)) f) (Ioo 0 1) := by
    intro x hx
    have hi : x ∈ (𝓡∂ (n + 1)).interior M := by
      rcases (𝓡∂ (n + 1)).isInteriorPoint_or_isBoundaryPoint x with hi | hb
      · exact hi
      · exact (hnc hb hx).elim
    exact triadInterpolant_mem_Ioo ⟨ha_pos hi, ha_lt x⟩ (hχ x)
  refine ⟨f, (isTriadFunction_iff_mapsTo_criticalPoints_Ioo hV f.contMDiff ?_ ?_).2 hmap⟩
  · intro x hx
    change triadInterpolant a χ x = 0
    rw [triadInterpolant_of_zero a χ x (hχ₀.self_of_nhdsSet x hx),
      ha0 (hV.ge (Or.inl hx))]
  · intro x hx
    change triadInterpolant a χ x = 1
    rw [triadInterpolant_of_one a χ x (hχ₁.self_of_nhdsSet x hx),
      ha0 (hV.ge (Or.inr hx)), sub_zero]

end TauCeti


namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] in
private theorem nondegenerate_interior_iff {f : M → ℝ} (x : (𝓡∂ (n + 1)).interior M) :
    IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (f ∘ Subtype.val) x ↔ IsManifoldNondegenerateCriticalPoint (𝓡∂ (n + 1)) f x := by
  let z := extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) x x
  have hz : z ∈ (chartAt (EuclideanSpace ℝ (Fin (n + 1))) x).target := by
    simpa [z] using mem_extChartAt_target (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) x
  have heq : (f ∘ Subtype.val) ∘
      (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) x).symm =ᶠ[𝓝 z]
      f ∘ (extChartAt (𝓡∂ (n + 1)) (x : M)).symm := by
    filter_upwards [(chartAt (EuclideanSpace ℝ (Fin (n + 1))) x).open_target.mem_nhds hz]
      with v hv
    simp only [Function.comp_apply, extChartAt_coe_symm, modelWithCornersSelf_coe_symm, id_eq]
    rw [(𝓡∂ (n + 1)).coe_chartAt_interior_symm_apply x hv]
  rw [isManifoldNondegenerateCriticalPoint_iff, isManifoldNondegenerateCriticalPoint_iff]
  simpa only [z, (𝓡∂ (n + 1)).extChartAt_interior_apply] using
    heq.isNondegenerateCriticalPoint_iff

/-- A triad function can be approximated by one which is Morse on the interior. The approximation
has the same exact preimages of `0` and `1`, and still has no critical point on a neighbourhood of
the boundary. -/
theorem IsTriadFunction.exists_isTriadFunction_isMorseOn {V₀ V₁ : Set M}
    (hV : (𝓡∂ (n + 1)).boundary M = V₀ ∪ V₁)
    {f : C^∞⟮𝓡∂ (n + 1), M; 𝓘(ℝ), ℝ⟯}
    (hf : IsTriadFunction (𝓡∂ (n + 1)) V₀ V₁ f) :
    ∃ g : C^∞⟮𝓡∂ (n + 1), M; 𝓘(ℝ), ℝ⟯,
      IsTriadFunction (𝓡∂ (n + 1)) V₀ V₁ g ∧ IsMorseOn (𝓡∂ (n + 1)) g
        ((𝓡∂ (n + 1)).interior M) := by
  let f₀ : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))),
      (𝓡∂ (n + 1)).interior M; 𝓘(ℝ), ℝ⟯ :=
    ⟨f ∘ Subtype.val, hf.contMDiff.comp (𝓡∂ (n + 1)).contMDiff_subtypeVal_interior⟩
  obtain ⟨L, hL, hcritL, hLN⟩ := exists_compact_between hf.isCompact_criticalPoints
    ((𝓡∂ (n + 1)).isOpen_interior_of_finiteDimensional M) hf.criticalPoints_subset_interior
  let K : Set ((𝓡∂ (n + 1)).interior M) := Subtype.val ⁻¹' L
  have hKr : L ⊆ range (Subtype.val : (𝓡∂ (n + 1)).interior M → M) := by
    simpa only [Subtype.range_coe] using hLN
  have hKc : IsCompact K := Topology.IsInducing.subtypeVal.isCompact_preimage' hL hKr
  have hcritK : criticalPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) f₀ ⊆ interior K := by
    intro x hx
    have hxF : (x : M) ∈ criticalPoints (𝓡∂ (n + 1)) f :=
      (((𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior
        (n := ∞) x).mem_criticalPoints_comp_iff (by simp)).1 hx
    have hxL : (x : M) ∈ interior L := hcritL hxF
    change x ∈ interior (Subtype.val ⁻¹' L)
    rw [← ((𝓡∂ (n + 1)).isOpen_interior_of_finiteDimensional
      M).isOpenEmbedding_subtypeVal.isOpenMap.preimage_interior_eq_interior_preimage
        continuous_subtypeVal]
    exact hxL
  let C : Set ((𝓡∂ (n + 1)).interior M) := (interior K)ᶜ
  have hC : IsClosed C := isOpen_interior.isClosed_compl
  have hfKC : IsMorseOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) f₀ (K ∩ C) := by
    rw [isMorseOn_iff_criticalPoints]
    refine ⟨f₀.contMDiff.contMDiffOn, fun x hx hxc ↦ (hx.2 (hcritK hxc)).elim⟩
  have hfIoo (x : (𝓡∂ (n + 1)).interior M) : f₀ x ∈ Ioo (0 : ℝ) 1 := by
    have hnot : (x : M) ∉ V₀ ∪ V₁ := fun hxV ↦
      ((𝓡∂ (n + 1)).disjoint_interior_boundary).ne_of_mem x.property (hV.ge hxV) rfl
    exact ⟨lt_of_le_of_ne (hf.nonneg x) (Ne.symm fun e ↦
        hnot (Or.inl (hf.apply_eq_zero_iff.1 e))),
      lt_of_le_of_ne (hf.le_one x) (fun e ↦ hnot (Or.inr (hf.apply_eq_one_iff.1 e)))⟩
  let 𝒰 : Set C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))),
      (𝓡∂ (n + 1)).interior M; 𝓘(ℝ), ℝ⟯ := {g | MapsTo g K (Ioo 0 1)}
  have h𝒰 : 𝒰 ∈ 𝓝 f₀ :=
    ContMDiffMap.eventually_mapsTo hKc isOpen_Ioo (fun x _ ↦ hfIoo x)
  obtain ⟨g, hg𝒰, hgK, hgc, hgs⟩ := f₀.exists_isMorseOn_hasCompactSupport_sub_compl
    hKc hC hfKC h𝒰
  have hgsK : tsupport (fun y ↦ g y - f₀ y) ⊆ K := by
    refine hgs.trans ?_
    simp only [C, compl_compl]
    exact interior_subset
  have hgcritK : criticalPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) g ⊆ K := by
    intro x hx
    by_contra hxK
    have hsupp : x ∉ tsupport (fun y ↦ g y - f₀ y) := fun h ↦ hxK (hgsK h)
    have heq : (fun y ↦ g y - f₀ y) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hsupp
    have hgf : g =ᶠ[𝓝 x] f₀ := by
      filter_upwards [heq] with y hy
      exact sub_eq_zero.1 hy
    have hxF : x ∈ criticalPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) f₀ := by
      rw [← hgf.mem_criticalPoints_iff]
      exact hx
    exact hxK (interior_subset (hcritK hxF))
  have hgM : IsMorse 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) g := by
    rw [← isMorseOn_univ, isMorseOn_iff_criticalPoints]
    exact ⟨g.contMDiff.contMDiffOn, fun x _ hx ↦
      hgK.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints (hgcritK hx) hx⟩
  let D : M → ℝ := Function.extend Subtype.val (fun y ↦ g y - f₀ y) 0
  let F : M → ℝ := fun x ↦ f x + D x
  have hDsupp : tsupport D = Subtype.val '' tsupport (fun y ↦ g y - f₀ y) :=
    hgc.tsupport_extend_zero continuous_subtypeVal Subtype.val_injective
  have hFf {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M) : F =ᶠ[𝓝 x] f := by
    have hD0 : D =ᶠ[𝓝 x] 0 := by
      apply notMem_tsupport_iff_eventuallyEq.1
      rw [hDsupp]
      rintro ⟨y, -, rfl⟩
      exact ((𝓡∂ (n + 1)).disjoint_interior_boundary).ne_of_mem y.property hx rfl
    filter_upwards [hD0] with y hy
    simp [F, hy]
  have hFg : F ∘ Subtype.val = g := by
    funext x
    change f x + D x = g x
    rw [show D x = g x - f₀ x from Subtype.val_injective.extend_apply _ _ _]
    exact add_sub_cancel _ _
  have hFsmooth : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ F := by
    intro x
    rcases (𝓡∂ (n + 1)).isInteriorPoint_or_isBoundaryPoint x with hi | hb
    · let y : (𝓡∂ (n + 1)).interior M := ⟨x, hi⟩
      apply ((𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior y).contMDiffAt_comp_iff
        le_rfl |>.1
      rw [hFg]
      exact g.contMDiff.contMDiffAt
    · exact hf.contMDiff.contMDiffAt.congr_of_eventuallyEq (hFf hb)
  have hFnc {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M) :
      x ∉ criticalPoints (𝓡∂ (n + 1)) F := by
    rw [(hFf hx).mem_criticalPoints_iff]
    exact hf.notMem_criticalPoints hx
  have hcrit_comp {x : M} (hi : x ∈ (𝓡∂ (n + 1)).interior M)
      (y : (𝓡∂ (n + 1)).interior M) (hy : y = ⟨x, hi⟩)
      (hx : x ∈ criticalPoints (𝓡∂ (n + 1)) F) :
      y ∈ criticalPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) g := by
    subst y
    rw [← hFg]
    exact (((𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior
      (n := ∞) _).mem_criticalPoints_comp_iff (by simp)).2 hx
  have hFmap : MapsTo F (criticalPoints (𝓡∂ (n + 1)) F) (Ioo 0 1) := by
    intro x hx
    have hi : x ∈ (𝓡∂ (n + 1)).interior M := by
      rcases (𝓡∂ (n + 1)).isInteriorPoint_or_isBoundaryPoint x with hi | hb
      · exact hi
      · exact (hFnc hb hx).elim
    let y : (𝓡∂ (n + 1)).interior M := ⟨x, hi⟩
    have hy : y ∈ criticalPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) g :=
      hcrit_comp hi y rfl hx
    rw [show F x = g y from congrFun hFg y]
    exact hg𝒰 (hgcritK hy)
  have hFtriad : IsTriadFunction (𝓡∂ (n + 1)) V₀ V₁ F := by
    refine (isTriadFunction_iff_mapsTo_criticalPoints_Ioo hV hFsmooth ?_ ?_).2 hFmap
    · intro x hx
      rw [(hFf (hV.ge (Or.inl hx))).self_of_nhds]
      exact hf.apply_eq_zero_iff.2 hx
    · intro x hx
      rw [(hFf (hV.ge (Or.inr hx))).self_of_nhds]
      exact hf.apply_eq_one_iff.2 hx
  refine ⟨⟨F, hFsmooth⟩, hFtriad,
    (isMorseOn_iff_criticalPoints_of_subset_interior subset_rfl).2
      ⟨hFsmooth.contMDiffOn, fun x hi hxc ↦ ?_⟩⟩
  let y : (𝓡∂ (n + 1)).interior M := ⟨x, hi⟩
  apply (nondegenerate_interior_iff y).1
  change IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
    (F ∘ Subtype.val) y
  rw [hFg]
  exact hgM.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints (hcrit_comp hi y rfl hxc)

end TauCeti


namespace TauCeti

section EmptyBoundary

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

omit [FiniteDimensional ℝ E] in
/-- The empty-boundary case, by rescaling an excellent function on the vector-space atlas. -/
theorem exists_isTriadFunction_empty_isExcellent_of_boundary_eq_empty
    (hb : I.boundary M = ∅) :
    ∃ f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯, IsTriadFunction I ∅ ∅ f ∧ IsExcellent I f := by
  let _ : BoundarylessManifold I M := ModelWithCorners.Boundaryless.of_boundary_eq_empty hb
  let _ : ChartedSpace E (BoundarylessModel I M) := BoundarylessModel.interiorChartedSpace I
  obtain ⟨g, hgT, hgE⟩ := exists_isTriadFunction_empty_isExcellent
    (I := 𝓘(ℝ, E)) (M := BoundarylessModel I M)
  let f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ :=
    ⟨g ∘ BoundarylessModel.homeomorph I M, by
      rw [← BoundarylessModel.coe_interiorDiffeomorph]
      exact g.contMDiff.comp (BoundarylessModel.interiorDiffeomorph I ∞).contMDiff⟩
  have hfg : f ∘ (BoundarylessModel.homeomorph I M).symm = g := by
    funext x
    change g (BoundarylessModel.homeomorph I M ((BoundarylessModel.homeomorph I M).symm x)) = g x
    rw [Homeomorph.apply_symm_apply]
  refine ⟨f, ?_, ?_⟩
  · refine ⟨f.contMDiff, fun x ↦ hgT.mem_Icc _, ?_, ?_, ?_⟩
    · apply eq_empty_of_forall_notMem
      intro x hx
      exact hgT.apply_eq_zero_iff.1 (by simpa [f] using hx)
    · apply eq_empty_of_forall_notMem
      intro x hx
      exact hgT.apply_eq_one_iff.1 (by simpa [f] using hx)
    · rw [hb]
      exact disjoint_empty _
  · have hcrit (x : BoundarylessModel I M) :
        x ∈ criticalPoints 𝓘(ℝ, E) g ↔
          (BoundarylessModel.homeomorph I M).symm x ∈ criticalPoints I f := by
        rw [← hfg, mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero_of_isInteriorPoint
          (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, E))),
          mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero_of_isInteriorPoint
          (BoundarylessManifold.isInteriorPoint (I := I)), BoundarylessModel.interiorExtChartAt_eq,
          BoundarylessModel.coe_homeomorph_symm]
        rfl
    have hnd (x : BoundarylessModel I M) :
        IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) g x ↔
          IsManifoldNondegenerateCriticalPoint I f ((BoundarylessModel.homeomorph I M).symm x) := by
        rw [← hfg, isManifoldNondegenerateCriticalPoint_iff,
          isManifoldNondegenerateCriticalPoint_iff, BoundarylessModel.interiorExtChartAt_eq,
          BoundarylessModel.coe_homeomorph_symm]
        rfl
    refine ⟨?_, ?_⟩
    · rw [isMorseOn_iff_criticalPoints_of_subset_interior subset_rfl]
      refine ⟨f.contMDiff.contMDiffOn, fun x _ hxc ↦ ?_⟩
      have hy : BoundarylessModel.homeomorph I M x ∈ criticalPoints 𝓘(ℝ, E) g :=
        (hcrit _).2 (by rwa [BoundarylessModel.homeomorph_symm_apply,
          BoundarylessModel.homeomorph_apply])
      have hn := hgE.isMorseOn_interior.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
        (by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _) hy
      have h := (hnd (BoundarylessModel.homeomorph I M x)).1 hn
      rw [Homeomorph.symm_apply_apply] at h
      exact h
    · intro x hx y hy hxy
      have hx' : BoundarylessModel.homeomorph I M x ∈ criticalPoints 𝓘(ℝ, E) g :=
        (hcrit _).2 (by rwa [BoundarylessModel.homeomorph_symm_apply,
          BoundarylessModel.homeomorph_apply])
      have hy' : BoundarylessModel.homeomorph I M y ∈ criticalPoints 𝓘(ℝ, E) g :=
        (hcrit _).2 (by rwa [BoundarylessModel.homeomorph_symm_apply,
          BoundarylessModel.homeomorph_apply])
      apply (BoundarylessModel.homeomorph I M).injective
      exact hgE.injOn_criticalPoints hx' hy' (by simpa [f] using hxy)

end EmptyBoundary

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]

/-- Every compact triad modelled on a half-space has a Morse triad function, with the same closed,
disjoint-end hypotheses as `TauCeti.exists_initial_isTriadFunction`. -/
theorem exists_isTriadFunction_isMorseOn {V₀ V₁ : Set M}
    (hV : (𝓡∂ (n + 1)).boundary M = V₀ ∪ V₁) (hV₀ : IsClosed V₀)
    (hV₁ : IsClosed V₁) (hd : Disjoint V₀ V₁) :
    ∃ f : C^∞⟮𝓡∂ (n + 1), M; 𝓘(ℝ), ℝ⟯,
      IsTriadFunction (𝓡∂ (n + 1)) V₀ V₁ f ∧ IsMorseOn (𝓡∂ (n + 1)) f
        ((𝓡∂ (n + 1)).interior M) := by
  obtain ⟨f, hf⟩ := exists_initial_isTriadFunction hV hV₀ hV₁ hd
  exact hf.exists_isTriadFunction_isMorseOn hV

/-- **Excellent triad functions exist on every compact triad.** The empty-boundary case is proved
separately by transporting the rescaled boundaryless existence theorem. -/
theorem exists_isTriadFunction_isExcellent {V₀ V₁ : Set M}
    (hV : (𝓡∂ (n + 1)).boundary M = V₀ ∪ V₁) (hV₀ : IsClosed V₀)
    (hV₁ : IsClosed V₁) (hd : Disjoint V₀ V₁) :
    ∃ f : C^∞⟮𝓡∂ (n + 1), M; 𝓘(ℝ), ℝ⟯,
      IsTriadFunction (𝓡∂ (n + 1)) V₀ V₁ f ∧ IsExcellent (𝓡∂ (n + 1)) f := by
  by_cases hb : (𝓡∂ (n + 1)).boundary M = ∅
  · have hV₀' : V₀ = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      have hxU : x ∈ V₀ ∪ V₁ := Or.inl hx
      rw [← hV, hb] at hxU
      exact hxU
    have hV₁' : V₁ = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      have hxU : x ∈ V₀ ∪ V₁ := Or.inr hx
      rw [← hV, hb] at hxU
      exact hxU
    subst V₀
    subst V₁
    exact exists_isTriadFunction_empty_isExcellent_of_boundary_eq_empty hb
  · obtain ⟨f, hf, hm⟩ := exists_isTriadFunction_isMorseOn hV hV₀ hV₁ hd
    obtain ⟨g, -, hgT, hgE, -⟩ := hf.exists_isTriadFunction_isExcellent hV hm
      (𝒰 := univ) univ_mem
    exact ⟨g, hgT, hgE⟩

/-- Every compact triad carries an excellent triad function whose critical set is finite. -/
theorem exists_isTriadFunction_isExcellent_finite {V₀ V₁ : Set M}
    (hV : (𝓡∂ (n + 1)).boundary M = V₀ ∪ V₁) (hV₀ : IsClosed V₀)
    (hV₁ : IsClosed V₁) (hd : Disjoint V₀ V₁) :
    ∃ f : C^∞⟮𝓡∂ (n + 1), M; 𝓘(ℝ), ℝ⟯,
      IsTriadFunction (𝓡∂ (n + 1)) V₀ V₁ f ∧ IsExcellent (𝓡∂ (n + 1)) f ∧
        (criticalPoints (𝓡∂ (n + 1)) f).Finite := by
  obtain ⟨f, hf, he⟩ := exists_isTriadFunction_isExcellent hV hV₀ hV₁ hd
  exact ⟨f, hf, he, he.finite_criticalPoints (hf.contMDiff.of_le (by simp))
    hf.disjoint_criticalPoints_boundary⟩

end TauCeti
