/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Principal.CWComplex
public import TauCeti.Topology.FiberBundle.Principal.Classification
import TauCeti.Topology.FiberBundle.Principal.MilnorJoin.Contractible

/-!
# Principal bundles over CW complexes

Let `X` be a Hausdorff space with the structure of a CW complex and let `G` be a topological group.
Every principal `G`-bundle over `X` has an equivariant map to Milnor's join `EG`, constructed cell
by cell, so it is the pullback of Milnor's bundle along a map `X → BG`. Therefore it is numerable
(`TauCeti.PrincipalBundle.isNumerable_of_cwComplex`), and the classification of numerable principal
bundles by homotopy classes of maps to `BG` holds for all principal `G`-bundles over `X`
(`TauCeti.PrincipalBundle.existsUnique_homotopyClass_of_cwComplex`). More generally an equivariant
map to `EG` given over the base `A` of a relative CW complex extends
(`TauCeti.PrincipalBundle.exists_milnorTotalSpace_eqOn_of_relCWComplex`).

Neither the paracompactness of CW complexes nor any hypothesis on `G` is used.

## References

* J. Milnor, *Construction of universal bundles, II*, Ann. of Math. (2) 63 (1956), 430–436, §3.
* T. tom Dieck, *Algebraic Topology*, EMS Textbooks in Mathematics, 2008, Section 14.4.
-/

public section

open Bundle MulOpposite Set Topology

universe u

namespace TauCeti.PrincipalBundle

variable {G : Type u} [Group G] [TopologicalSpace G]
  {X : Type*} [TopologicalSpace X] [T2Space X] {P : X → Type*}
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [IsTopologicalGroup G]

/-- **Equivariant maps to Milnor's join extend over a relative CW complex.** Let `P` be a principal
`G`-bundle over a Hausdorff CW complex `X` relative to `A`. Every equivariant map to `EG` defined on
the part of the total space over `A` extends to the whole total space. -/
theorem exists_milnorTotalSpace_eqOn_of_relCWComplex {A : Set X} [RelCWComplex (univ : Set X) A]
    {F₀ : TotalSpace G P → MilnorTotalSpace G} (hc : ContinuousOn F₀ (π G P ⁻¹' A))
    (hF₀ : ∀ (g : G) (p : TotalSpace G P), p.proj ∈ A → F₀ (op g • p) = op g • F₀ p) :
    ∃ F : C(TotalSpace G P, MilnorTotalSpace G),
      (∀ (g : G) (p : TotalSpace G P), F (op g • p) = op g • F p) ∧ EqOn F F₀ (π G P ⁻¹' A) :=
  exists_equivariantMap_eqOn_of_relCWComplex
    (fun _ _ g ↦ (id_nullhomotopic (MilnorTotalSpace G)).comp_left g) hc hF₀

variable [CWComplex (univ : Set X)]

variable (G P) in
/-- **Every principal bundle over a CW complex is a pullback of Milnor's bundle.** -/
theorem exists_equiv_pullback_of_cwComplex :
    ∃ f : C(X, MilnorClassifyingSpace G),
      Nonempty (PrincipalBundle.Equiv G P (f *ᵖ (MilnorBundleFiber G))) := by
  obtain ⟨F, hF⟩ := exists_equivariantMap_of_cwComplex (G := G) (Q := P) (Z := MilnorTotalSpace G)
  exact ⟨classifyingMap F hF, ⟨equivPullbackClassifyingMap F hF⟩⟩

variable (G P) in
/-- **Every principal bundle over a CW complex is numerable.** -/
theorem isNumerable_of_cwComplex : IsNumerable G P := by
  obtain ⟨f, ⟨ψ⟩⟩ := exists_equiv_pullback_of_cwComplex G P
  exact (isNumerable_milnorBundleFiber.pullback f).of_equiv ψ.symm

variable (G P) in
/-- **The classification of principal bundles over CW complexes.** For every principal `G`-bundle
`P` over a CW complex `X` there is exactly one homotopy class of maps `f : X → BG` such that `P` is
equivalent to the pullback `f^*EG` of Milnor's bundle. -/
theorem existsUnique_homotopyClass_of_cwComplex :
    ∃! c : Quotient (⟨_, ContinuousMap.Homotopic.equivalence⟩ :
        Setoid C(X, MilnorClassifyingSpace G)),
      ∃ f : C(X, MilnorClassifyingSpace G), Quotient.mk _ f = c ∧
        Nonempty (PrincipalBundle.Equiv G P (f *ᵖ (MilnorBundleFiber G))) := by
  obtain ⟨f, hf⟩ := exists_equiv_pullback_of_cwComplex G P
  refine ⟨Quotient.mk _ f, ⟨f, rfl, hf⟩, ?_⟩
  rintro _ ⟨g, rfl, ⟨φ⟩⟩
  exact Quotient.sound (homotopic_of_equiv φ hf.some)

end TauCeti.PrincipalBundle
