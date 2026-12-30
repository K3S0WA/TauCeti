/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Principal.Classification
public import TauCeti.Topology.Homotopy.HurewiczFibration.ContractibleFiber
import TauCeti.Topology.FiberBundle.Associated.EquivariantMap
import TauCeti.Topology.Homotopy.Quotient

/-!
# Universal principal bundles

Let `G` be a topological group. A numerable principal `G`-bundle with contractible total space is
universal: Milnor's bundle `EG → BG` can be replaced by it in the classification of numerable
principal bundles.

The reason is that a contractible space `Z` with a continuous right action of `G` receives an
equivariant map from every numerable principal `G`-bundle `Q`, unique up to equivariant homotopy.
Equivariant maps `Q → Z` are the sections of the associated bundle `Q ×_G Z`, which is a numerable
bundle with contractible fibre, so Dold's theorem on such bundles applies.

## Main results

* `TauCeti.PrincipalBundle.IsNumerable.exists_equivariantMap` and
  `TauCeti.PrincipalBundle.IsNumerable.homotopicWith_of_equivariant`: existence and uniqueness of
  equivariant maps to a contractible space.
* `TauCeti.PrincipalBundle.IsNumerable.exists_homotopyEquiv_of_contractibleSpace`: the bases of any
  two numerable principal `G`-bundles with contractible total spaces are homotopy equivalent, by a
  map covered by an equivariant map.
* `TauCeti.PrincipalBundle.IsNumerable.exists_homotopyEquiv_milnorClassifyingSpace`: the base of a
  numerable principal `G`-bundle with contractible total space is homotopy equivalent to `BG`.
* `TauCeti.NumerablePrincipalBundle.pullbackClass_toClass_eq_iff` and
  `TauCeti.NumerablePrincipalBundle.exists_pullbackClass_toClass_eq`: the classification of
  numerable principal bundles by the base of any such bundle.

## References

* A. Dold, *Partitions of unity in the theory of fibrations*, Ann. of Math. (2) 78 (1963),
  223–255.
* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4, §§10–13.
-/

public section

open Bundle Function MulOpposite Set Topology
open scoped ContinuousMap

universe u v w

namespace TauCeti.PrincipalBundle

section Equivariant

variable {G : Type*} [Group G] [TopologicalSpace G]

variable {B : Type*} [TopologicalSpace B] {Q : B → Type*}
  [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle G Q]
  [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]
  {Z : Type*} [TopologicalSpace Z] [MulAction Gᵐᵒᵖ Z] [ContinuousSMul Gᵐᵒᵖ Z]

section

variable [ContinuousInv G]

attribute [local instance] AssociatedBundle.mulActionOfRight
  AssociatedBundle.continuousSMul_mulActionOfRight

/-- A numeration of `Q` trivializes the associated bundles. -/
private theorem exists_numeration_associatedBundle (h : IsNumerable G Q) :
    ∃ (ρ : PartitionOfUnity ℕ B) (e : ℕ → Trivialization Z (π Z (AssociatedBundle G Q Z))),
      ∀ n, support (ρ n) ⊆ (e n).baseSet := by
  obtain ⟨ρ, e, -, hρ⟩ := isNumerable_iff.1 h
  have := nonempty_fiber_of_nonempty G Q
  exact ⟨ρ, fun n ↦ AssociatedBundle.trivializationOfSection Z (fun b ↦ (e n).symm b 1)
    (e n).open_baseSet fun b hb ↦
      ((e n).continuousAt_totalSpaceMk_symm hb 1).continuousWithinAt,
    fun n ↦ (subset_tsupport _).trans <|
      (hρ n).trans (AssociatedBundle.baseSet_trivializationOfSection ..).superset⟩

/-- **Equivariant maps to a contractible space exist.** Let `Q` be a numerable principal
`G`-bundle and let `Z` be a contractible space with a continuous right action of `G`. There is a
continuous equivariant map from the total space of `Q` to `Z`. -/
theorem IsNumerable.exists_equivariantMap [ContractibleSpace Z] (h : IsNumerable G Q) :
    ∃ F : C(TotalSpace G Q, Z), ∀ (g : G) (q : TotalSpace G Q), F (op g • q) = op g • F q := by
  obtain ⟨ρ, e, he⟩ := exists_numeration_associatedBundle (Z := Z) h
  obtain ⟨S, hS⟩ := exists_lift_of_contractible_fiber ρ e he (.id B)
  choose s hs using fun b ↦ TotalSpace.exists_eq_mk (hS b)
  obtain ⟨F, hF, -⟩ :=
    AssociatedBundle.exists_equivariantMap_of_section s (S.continuous.congr hs)
  exact ⟨F, hF⟩

/-- **Extension of equivariant maps to a contractible space.** Let `Q` be a numerable principal
`G`-bundle over `B`, let `(B, A)` be an NDR pair and let `Z` be a contractible space with a
continuous right action of `G`. A continuous equivariant map to `Z` defined on the part of the
total space over `A` extends to a continuous equivariant map on the whole total space. -/
theorem IsNumerable.exists_equivariantMap_eqOn [ContractibleSpace Z] (h : IsNumerable G Q)
    {A : Set B} (N : NDRPair A) {F₀ : TotalSpace G Q → Z}
    (hc : ContinuousOn F₀ (π G Q ⁻¹' A))
    (hF₀ : ∀ (g : G) (q : TotalSpace G Q), q.proj ∈ A → F₀ (op g • q) = op g • F₀ q) :
    ∃ F : C(TotalSpace G Q, Z), (∀ (g : G) (q : TotalSpace G Q), F (op g • q) = op g • F q) ∧
      EqOn F F₀ (π G Q ⁻¹' A) := by
  obtain ⟨ρ, e, he⟩ := exists_numeration_associatedBundle (Z := Z) h
  obtain ⟨s, hsc, hs⟩ := AssociatedBundle.exists_section_of_equivariantOn hc hF₀
  obtain ⟨S, hS, hSA⟩ := exists_lift_of_ndrPair_of_contractible_fiber ρ e he N (.id B)
    ⟨_, hsc⟩ fun _ ↦ rfl
  choose t ht using fun b ↦ TotalSpace.exists_eq_mk (hS b)
  obtain ⟨F, hF, hFt⟩ :=
    AssociatedBundle.exists_equivariantMap_of_section t (S.continuous.congr ht)
  refine ⟨F, hF, fun q hq ↦ (AssociatedBundle.mk_bijective (G := G) (F := Z) q.snd).1 ?_⟩
  exact (hFt q).trans <| (TotalSpace.mk_injective _ ((hSA ⟨_, hq⟩).symm.trans (ht _))).symm.trans
    (hs q hq).symm

/-- **Equivariant maps to a contractible space are unique up to equivariant homotopy.** Let `Q` be a
numerable principal `G`-bundle and let `Z` be a contractible space with a continuous right action
of `G`. Any two continuous equivariant maps from the total space of `Q` to `Z` are homotopic
through equivariant maps. -/
theorem IsNumerable.homotopicWith_of_equivariant [ContractibleSpace Z] (h : IsNumerable G Q)
    {F₀ F₁ : C(TotalSpace G Q, Z)}
    (hF₀ : ∀ (g : G) (q : TotalSpace G Q), F₀ (op g • q) = op g • F₀ q)
    (hF₁ : ∀ (g : G) (q : TotalSpace G Q), F₁ (op g • q) = op g • F₁ q) :
    F₀.HomotopicWith F₁ fun F ↦ ∀ (g : G) (q : TotalSpace G Q), F (op g • q) = op g • F q := by
  obtain ⟨ρ, e, he⟩ := exists_numeration_associatedBundle (Z := Z) h
  have hF {F : C(TotalSpace G Q, Z)}
      (hF : ∀ (g : G) (q : TotalSpace G Q), F (op g • q) = op g • F q)
      (b : B) (q : Q b) (g : G) : F ⟨b, op g • q⟩ = g⁻¹ • F ⟨b, q⟩ :=
    (hF g ⟨b, q⟩).trans <| (congrArg (fun x : G ↦ op x • F ⟨b, q⟩) (inv_inv g).symm).trans
      (AssociatedBundle.mulActionOfRight_smul g⁻¹ (F ⟨b, q⟩)).symm
  let s₀ := AssociatedBundle.continuousSectionEquiv.symm ⟨F₀, hF hF₀⟩
  let s₁ := AssociatedBundle.continuousSectionEquiv.symm ⟨F₁, hF hF₁⟩
  obtain ⟨H, hH⟩ := exists_homotopy_lift_of_contractible_fiber ρ e he
    ⟨_, s₀.property⟩ ⟨_, s₁.property⟩ fun _ ↦ rfl
  choose s hs using fun y ↦ TotalSpace.exists_eq_mk (hH y)
  have hs₀ (b : B) : s (0, b) = s₀.val b :=
    TotalSpace.mk_injective b ((hs (0, b)).symm.trans (H.apply_zero b))
  have hs₁ (b : B) : s (1, b) = s₁.val b :=
    TotalSpace.mk_injective b ((hs (1, b)).symm.trans (H.apply_one b))
  refine ⟨⟨⟨⟨fun y ↦ AssociatedBundle.sectionFunction (fun b ↦ s (y.1, b)) y.2, ?_⟩,
    fun q ↦ ?_, fun q ↦ ?_⟩, fun t g q ↦ ?_⟩⟩
  · exact AssociatedBundle.continuous_of_mk_eq continuous_snd (e := fun y ↦ s (y.1, y.2.proj))
      ((H.continuous.comp (continuous_fst.prodMk
        ((FiberBundle.continuous_proj G Q).comp continuous_snd))).congr fun y ↦ hs _)
      fun y ↦ AssociatedBundle.mk_sectionFunction (fun b ↦ s (y.1, b)) y.2.snd
  · exact (AssociatedBundle.sectionFunction_eq_iff _ q.snd _).2
      ((AssociatedBundle.continuousSectionEquiv_symm_apply _ q.snd).symm.trans (hs₀ _).symm)
  · exact (AssociatedBundle.sectionFunction_eq_iff _ q.snd _).2
      ((AssociatedBundle.continuousSectionEquiv_symm_apply _ q.snd).symm.trans (hs₁ _).symm)
  · exact (AssociatedBundle.sectionFunction_smul _ q.snd g).trans
      ((AssociatedBundle.mulActionOfRight_smul _ _).trans (by rw [inv_inv]; rfl))

end

end Equivariant

/-! ### Universal bundles -/

section Universal

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Type*} [TopologicalSpace A] {P : A → Type*}
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

variable {A' : Type*} [TopologicalSpace A'] {P' : A' → Type*}
  [TopologicalSpace (TotalSpace G P')] [∀ b, TopologicalSpace (P' b)] [FiberBundle G P']
  [∀ b, MulAction Gᵐᵒᵖ (P' b)] [PrincipalBundle G P']

omit [IsTopologicalGroup G] in
private theorem exists_smul_eq {p q : TotalSpace G P} (h : p.proj = q.proj) :
    ∃ g : G, q = op g • p := by
  obtain ⟨b, p⟩ := p
  obtain ⟨b', q⟩ := q
  obtain rfl : b = b' := h
  exact ⟨division G p q, (smul_division_mk p q).symm⟩

omit [IsTopologicalGroup G] [PrincipalBundle G P'] in
/-- An equivariant map of total spaces covers a continuous map of the bases. -/
private theorem exists_baseMap {F : C(TotalSpace G P, TotalSpace G P')}
    (hF : ∀ (g : G) (p : TotalSpace G P), F (op g • p) = op g • F p) :
    ∃ f : C(A, A'), ∀ p, f p.proj = (F p).proj := by
  have hs := FiberBundle.surjective_proj G P
  have h {p q : TotalSpace G P} (hpq : p.proj = q.proj) : (F p).proj = (F q).proj := by
    obtain ⟨g, rfl⟩ := exists_smul_eq hpq
    exact (congrArg TotalSpace.proj (hF g p)).symm
  refine ⟨⟨fun a ↦ (F (surjInv hs a)).proj, ?_⟩, fun p ↦ h (surjInv_eq hs p.proj)⟩
  exact (FiberBundle.isQuotientMap_proj G P).continuous_iff.2 <|
    ((FiberBundle.continuous_proj G P').comp F.continuous).congr fun p ↦
      h (surjInv_eq hs p.proj).symm

omit [IsTopologicalGroup G] [PrincipalBundle G P'] in
/-- Equivariantly homotopic maps cover homotopic maps. -/
private theorem homotopic_of_homotopicWith {F₀ F₁ : C(TotalSpace G P, TotalSpace G P')}
    (h : F₀.HomotopicWith F₁ fun F ↦ ∀ (g : G) (p : TotalSpace G P), F (op g • p) = op g • F p)
    {f₀ f₁ : C(A, A')} (h₀ : ∀ p : TotalSpace G P, f₀ p.proj = (F₀ p).proj)
    (h₁ : ∀ p : TotalSpace G P, f₁ p.proj = (F₁ p).proj) : f₀.Homotopic f₁ := by
  obtain ⟨K⟩ := h
  let π' : C(TotalSpace G P', A') := ⟨_, FiberBundle.continuous_proj G P'⟩
  refine ⟨(FiberBundle.isQuotientMap_proj G P).liftHomotopy
    ((ContinuousMap.Homotopy.refl π').comp K.toHomotopy) ?_ h₀ h₁⟩
  intro t p q hpq
  obtain ⟨g, rfl⟩ := exists_smul_eq hpq
  exact (congrArg TotalSpace.proj (K.prop t g p)).symm

/-- **Universal bundles are unique up to homotopy equivalence of the bases.** Let `P` and `P'` be
numerable principal `G`-bundles with contractible total spaces. There are a homotopy equivalence of
their bases and an equivariant map `P → P'` which covers it. -/
theorem IsNumerable.exists_homotopyEquiv_of_contractibleSpace [ContractibleSpace (TotalSpace G P)]
    [ContractibleSpace (TotalSpace G P')] (h : IsNumerable G P) (h' : IsNumerable G P') :
    ∃ (c : A ≃ₕ A') (F : C(TotalSpace G P, TotalSpace G P')),
      (∀ (g : G) (p : TotalSpace G P), F (op g • p) = op g • F p) ∧
        ∀ p : TotalSpace G P, c.toFun p.proj = (F p).proj := by
  obtain ⟨F, hF⟩ := h.exists_equivariantMap (Z := TotalSpace G P')
  obtain ⟨F', hF'⟩ := h'.exists_equivariantMap (Z := TotalSpace G P)
  obtain ⟨f, hf⟩ := exists_baseMap hF
  obtain ⟨f', hf'⟩ := exists_baseMap hF'
  refine ⟨⟨f, f', ?_, ?_⟩, F, hF, hf⟩
  · exact homotopic_of_homotopicWith (h.homotopicWith_of_equivariant (F₀ := F'.comp F)
      (F₁ := .id _) (fun g p ↦ (congrArg F' (hF g p)).trans (hF' g _)) fun _ _ ↦ rfl)
      (fun p ↦ (congrArg f' (hf p)).trans (hf' _)) fun _ ↦ rfl
  · exact homotopic_of_homotopicWith (h'.homotopicWith_of_equivariant (F₀ := F.comp F')
      (F₁ := .id _) (fun g p ↦ (congrArg F (hF' g p)).trans (hF g _)) fun _ _ ↦ rfl)
      (fun p ↦ (congrArg f (hf' p)).trans (hf _)) fun _ ↦ rfl

/-- **A numerable principal bundle with contractible total space is universal**: its base is
homotopy equivalent to Milnor's classifying space `BG`, by a map that pulls back Milnor's bundle to
the given one. -/
theorem IsNumerable.exists_homotopyEquiv_milnorClassifyingSpace [ContractibleSpace (TotalSpace G P)]
    (h : IsNumerable G P) : ∃ c : A ≃ₕ MilnorClassifyingSpace G,
      Nonempty (PrincipalBundle.Equiv G P (⇑c.toFun *ᵖ (MilnorBundleFiber G))) := by
  let Φ := MilnorBundleFiber.totalSpaceHomeomorph G
  have := Φ.contractibleSpace
  obtain ⟨c, F, hF, hc⟩ :=
    h.exists_homotopyEquiv_of_contractibleSpace (isNumerable_milnorBundleFiber (G := G))
  have hΦ (g : G) (p : TotalSpace G P) : Φ (F (op g • p)) = op g • Φ (F p) := by
    rw [hF, MilnorBundleFiber.coe_totalSpaceHomeomorph, MilnorBundleFiber.totalSpaceEquiv_smul]
  have hcF : ⇑c.toFun = classifyingMap ((⟨Φ, Φ.continuous⟩ : C(_, _)).comp F) hΦ :=
    eq_classifyingMap _ _ fun p ↦ (hc p).trans
      ((MilnorBundleFiber.proj_totalSpaceEquiv_apply (F p)).symm.trans
        (congrArg (fun k ↦ milnorClassifyingSpaceProj G (k (F p)))
          (MilnorBundleFiber.coe_totalSpaceHomeomorph G).symm))
  exact ⟨c, hcF ▸ ⟨equivPullbackClassifyingMap _ hΦ⟩⟩

end Universal

end TauCeti.PrincipalBundle

namespace TauCeti.NumerablePrincipalBundle

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Type v} [TopologicalSpace A] {X : Type w} [TopologicalSpace X]

/-- **Classification by any universal bundle.** Let `U` be a numerable principal `G`-bundle over `A`
with contractible total space. Two maps `f g : X → A` are homotopic if and only if the pullbacks of
`U` along them are isomorphic. -/
theorem pullbackClass_toClass_eq_iff (U : NumerablePrincipalBundle G A)
    [ContractibleSpace (TotalSpace G U.Fiber)] {f g : C(X, A)} :
    pullbackClass f U.toClass = pullbackClass g U.toClass ↔ f.Homotopic g := by
  refine ⟨fun h ↦ ?_, fun h ↦ congrFun (pullbackClass_eq_of_homotopic h) _⟩
  obtain ⟨c, hc⟩ := U.isNumerable.exists_homotopyEquiv_milnorClassifyingSpace
  have hc := toClass_eq_ofHomotopyClass_mk_iff.2 hc
  rw [hc, ← ofHomotopyClass_mk_comp, ← ofHomotopyClass_mk_comp] at h
  have h := Quotient.exact (ofHomotopyClass_injective G X h)
  have key (k : C(X, A)) : (c.invFun.comp (c.toFun.comp k)).Homotopic k :=
    c.left_inv.comp (.refl k)
  exact (key f).symm.trans (((ContinuousMap.Homotopic.refl c.invFun).comp h).trans (key g))

/-- **Every numerable principal bundle is a pullback of any universal bundle**: if `U` is a
numerable principal `G`-bundle over `A` with contractible total space, then every isomorphism class
of numerable principal `G`-bundles over `X` is the class of the pullback of `U` along a map
`X → A`. -/
theorem exists_pullbackClass_toClass_eq (U : NumerablePrincipalBundle G A)
    [ContractibleSpace (TotalSpace G U.Fiber)] (d : IsoClass G X) :
    ∃ f : C(X, A), pullbackClass f U.toClass = d := by
  obtain ⟨c, hc⟩ := U.isNumerable.exists_homotopyEquiv_milnorClassifyingSpace
  have hc := toClass_eq_ofHomotopyClass_mk_iff.2 hc
  obtain ⟨d, rfl⟩ := ofHomotopyClass_surjective d
  induction d using Quotient.inductionOn with | h k
  refine ⟨c.invFun.comp k, ?_⟩
  rw [hc, ← ofHomotopyClass_mk_comp]
  exact congrArg _ (Quotient.sound (c.right_inv.comp (.refl k)))

end TauCeti.NumerablePrincipalBundle
