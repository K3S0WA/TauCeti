import TauCeti.Geometry.Manifold.Morse.Triad.Existence
import TauCeti.Algebra.Order.Ring.Basic
import TauCeti.Topology.Algebra.Support

open Filter Function Set TauCeti
open scoped Manifold ContDiff Topology TauCeti.ManifoldWeakWhitney

namespace MorseTriadR3Consumer

section Interior

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  [TopologicalSpace N] [ChartedSpace H' N]

/-- The pointwise interior restriction equivalence is usable through an ordinary import. -/
theorem interior_contMDiffAt {n : WithTop ℕ∞} {f : M → N} {x : I.interior M}
    (hf : ContMDiffAt I J n f (x : M)) :
    ContMDiffAt 𝓘(𝕜, E) J n (f ∘ Subtype.val) x :=
  (I.contMDiffAt_comp_subtypeVal_interior_iff (J := J) (n := n) (f := f) (x := x)).2 hf

/-- The global interior restriction equivalence is usable through an ordinary import. -/
theorem interior_contMDiff {n : WithTop ℕ∞} {f : M → N}
    (hf : ContMDiffOn I J n f (I.interior M)) :
    ContMDiff 𝓘(𝕜, E) J n (f ∘ (Subtype.val : I.interior M → M)) :=
  (I.contMDiff_comp_subtypeVal_interior_iff (J := J) (n := n) (f := f)).2 hf

/-- Extension by zero needs no manifold-regularity instance. -/
theorem extend_zero [Zero N] {n : WithTop ℕ∞} {g : I.interior M → N}
    (hg : ContMDiff 𝓘(𝕜, E) J n g) (hs : tsupport (Subtype.val.extend g 0) ⊆ I.interior M) :
    ContMDiff I J n (Subtype.val.extend g 0) :=
  ContMDiff.extend_zero_of_tsupport_subset_interior I hg hs

end Interior

section Scalar

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Constant subtraction preserves critical points through the ordinary public import. -/
theorem translation_criticalPoints (c : ℝ) (f : M → ℝ) :
    criticalPoints I (fun x ↦ c - f x) = criticalPoints I f :=
  TauCeti.criticalPoints_const_sub c f

/-- The ordered-ring zero characterization instantiates on the real line. -/
theorem ordered_zero {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (1 - a) * r + a * (1 - r) = 0 ↔ a = 0 ∧ r = 0 :=
  TauCeti.one_sub_mul_add_mul_one_sub_eq_zero_iff ha0 ha1 hr0 hr1

/-- The ordered-ring one characterization instantiates on the real line. -/
theorem ordered_one {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (1 - a) * r + a * (1 - r) = 1 ↔ a = 1 ∧ r = 0 :=
  TauCeti.one_sub_mul_add_mul_one_sub_eq_one_iff ha0 ha1 hr0 hr1

end Scalar

section Replacement

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

omit [FiniteDimensional ℝ E] in
/-- The eventual-equality triad replacement theorem is directly applicable. -/
theorem triad_replacement {V₀ V₁ : Set M} {f₀ : M → ℝ}
    (hf₀ : IsTriadFunction I V₀ V₁ f₀) (hV : V₀ ∪ V₁ ⊆ I.boundary M)
    {f : M → ℝ} (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (heq : f =ᶠ[𝓝ˢ (I.boundary M)] f₀) (hgval : MapsTo f (I.interior M) (Ioo 0 1)) :
    IsTriadFunction I V₀ V₁ f :=
  hf₀.of_eventuallyEq_nhdsSet_boundary_of_mapsTo_interior_Ioo hV hfs heq hgval

/-- The interior Morse characterization uses the new global restriction equivalence. -/
theorem interior_morse {f : M → ℝ} :
    IsMorse 𝓘(ℝ, E) (f ∘ (Subtype.val : I.interior M → M)) ↔
      IsMorseOn I f (I.interior M) :=
  TauCeti.isMorse_comp_subtypeVal_interior_iff

end Replacement

section Support

/-- The support subtraction lemma has its intended ordinary-import form. -/
theorem support_eventually {Y M : Type*} [TopologicalSpace Y] [AddGroup M]
    {f g : Y → M} {s : Set Y} (h : tsupport (fun y ↦ f y - g y) ⊆ sᶜ)
    {x : Y} (hx : x ∈ s) : f =ᶠ[𝓝 x] g :=
  TauCeti.eventuallyEq_of_tsupport_sub_subset_compl h hx

end Support

section Existence

variable {n : ℕ} {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) W] [IsManifold (𝓡∂ (n + 1)) ∞ W]
  [T2Space W] [CompactSpace W]

/-- The public excellent-triad existence theorem remains available. -/
theorem general_existence {V₀ V₁ : Set W}
    (hV₀ : IsClosed V₀) (hV₁ : IsClosed V₁) (hd : Disjoint V₀ V₁)
    (hV : (𝓡∂ (n + 1)).boundary W = V₀ ∪ V₁) :
    ∃ f : C^∞⟮𝓡∂ (n + 1), W; 𝓘(ℝ), ℝ⟯,
      IsTriadFunction (𝓡∂ (n + 1)) V₀ V₁ f ∧ IsExcellent (𝓡∂ (n + 1)) f :=
  hV₀.exists_isTriadFunction_isExcellent hV₁ hd hV

/-- Empty ends are a concrete non-vacuous case of the public existence theorem. -/
theorem empty_existence (hb : (𝓡∂ (n + 1)).boundary W = ∅) :
    ∃ f : C^∞⟮𝓡∂ (n + 1), W; 𝓘(ℝ), ℝ⟯,
      IsTriadFunction (𝓡∂ (n + 1)) ∅ ∅ f ∧ IsExcellent (𝓡∂ (n + 1)) f :=
  IsClosed.exists_isTriadFunction_isExcellent isClosed_empty isClosed_empty
    (disjoint_empty ∅) (by simpa using hb)

/-- The finite-critical-set consequence still follows from the public API. -/
theorem finite_existence {V₀ V₁ : Set W}
    (hV₀ : IsClosed V₀) (hV₁ : IsClosed V₁) (hd : Disjoint V₀ V₁)
    (hV : (𝓡∂ (n + 1)).boundary W = V₀ ∪ V₁) :
    ∃ f : C^∞⟮𝓡∂ (n + 1), W; 𝓘(ℝ), ℝ⟯,
      IsTriadFunction (𝓡∂ (n + 1)) V₀ V₁ f ∧ IsExcellent (𝓡∂ (n + 1)) f ∧
        (criticalPoints (𝓡∂ (n + 1)) f).Finite := by
  obtain ⟨f, hf, hfe⟩ := hV₀.exists_isTriadFunction_isExcellent hV₁ hd hV
  exact ⟨f, hf, hfe, hfe.finite_criticalPoints
    (hf.contMDiff.of_le (by simp)) hf.disjoint_criticalPoints_boundary⟩

/-- The concrete interval witness remains available through the ordinary import. -/
theorem interval_nonvacuity {a b : ℝ} [Fact (a < b)] :
    IsTriadFunction (𝓡∂ 1) {z : Set.Icc a b | (z : ℝ) = a} {z | (z : ℝ) = b}
      (fun z : Set.Icc a b ↦ ((z : ℝ) - a) / (b - a)) ∧
      IsExcellent (𝓡∂ 1) (fun z : Set.Icc a b ↦ ((z : ℝ) - a) / (b - a)) :=
  ⟨isTriadFunction_Icc, isExcellent_Icc⟩

end Existence

end MorseTriadR3Consumer

#print axioms ModelWithCorners.contMDiffAt_comp_subtypeVal_interior_iff
#print axioms ModelWithCorners.contMDiff_comp_subtypeVal_interior_iff
#print axioms ContMDiff.extend_zero_of_tsupport_subset_interior
#print axioms TauCeti.criticalPoints_const_sub
#print axioms TauCeti.isMorse_comp_subtypeVal_interior_iff
#print axioms TauCeti.IsTriadFunction.of_eventuallyEq_nhdsSet_boundary_of_mapsTo_interior_Ioo
#print axioms IsClosed.exists_isTriadFunction
#print axioms TauCeti.IsTriadFunction.exists_isTriadFunction_isMorseOn_interior
#print axioms IsClosed.exists_isTriadFunction_isExcellent
#print axioms TauCeti.one_sub_mul_add_mul_one_sub_eq_zero_iff
#print axioms TauCeti.one_sub_mul_add_mul_one_sub_eq_one_iff
#print axioms TauCeti.eventuallyEq_of_tsupport_sub_subset_compl
#print axioms MorseTriadR3Consumer.general_existence
#print axioms MorseTriadR3Consumer.finite_existence
#print axioms MorseTriadR3Consumer.interval_nonvacuity
