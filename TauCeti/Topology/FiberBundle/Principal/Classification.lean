/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Principal.IsoClass
import TauCeti.Topology.FiberBundle.Principal.MilnorJoin.EquivariantHomotopy

/-!
# The classification of numerable principal bundles

Let `G` be a topological group, `EG → BG` Milnor's universal bundle and `X` a space. Two continuous
maps `f, g : X → BG` are homotopic if and only if the principal bundles `f^*EG` and `g^*EG` are
equivalent (`TauCeti.PrincipalBundle.homotopic_iff_nonempty_equiv`); in particular the classifying
map of a numerable principal bundle is unique up to homotopy. Hence `f ↦ f^*EG` is a
bijection from the homotopy classes of maps `X → BG` to the isomorphism classes of numerable
principal `G`-bundles over `X` (`TauCeti.NumerablePrincipalBundle.homotopyClassEquiv`). There is no
condition on `X` or on `G`.

The bijection is natural in `X` and in `G`: this is shown for the underlying map in
`TauCeti.NumerablePrincipalBundle.ofHomotopyClass_mk_comp` and
`TauCeti.NumerablePrincipalBundle.ofHomotopyClass_mk_milnorClassifyingSpaceMap_comp`.

As a consequence, the structure group of a numerable principal `H`-bundle reduces along a continuous
homomorphism `φ : G → H` exactly when its classifying map lifts along `Bφ : BG → BH` up to homotopy
(`TauCeti.NumerablePrincipalBundle.exists_extendClass_eq_iff`).

## References

* J. Milnor, *Construction of universal bundles, II*, Ann. of Math. (2) 63 (1956), 430–436, §3.
* A. Dold, *Partitions of unity in the theory of fibrations*, Ann. of Math. (2) 78 (1963), 223–255.
* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4, §§10–13.
-/

public noncomputable section

open Bundle Function MulOpposite

universe u v w

namespace TauCeti

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace PrincipalBundle

section

variable {B : Type*} [TopologicalSpace B] {P : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

/-- **The classifying maps of any two equivariant maps `P → EG` are homotopic.** In particular the
homotopy class of the classifying map of a numeration of `P` does not depend on the numeration. -/
theorem classifyingMap_homotopic (F F' : C(TotalSpace G P, MilnorTotalSpace G))
    (hF : ∀ (g : G) (p : TotalSpace G P), F (op g • p) = op g • F p)
    (hF' : ∀ (g : G) (p : TotalSpace G P), F' (op g • p) = op g • F' p) :
    (classifyingMap F hF).Homotopic (classifyingMap F' hF') := by
  refine MilnorClassifyingSpace.homotopic_of_equivariant (FiberBundle.isQuotientMap_proj G P) ?_
    hF hF' (classifyingMap_proj F hF) (classifyingMap_proj F' hF')
  rintro ⟨b, p⟩ ⟨b', q⟩ h
  obtain rfl : b = b' := h
  exact ⟨division G p q, (smul_division_mk p q).symm⟩

/-- **Two maps classifying the same principal bundle are homotopic.** -/
theorem homotopic_of_equiv {f g : C(B, MilnorClassifyingSpace G)}
    (ψ : PrincipalBundle.Equiv G P (⇑f *ᵖ (MilnorBundleFiber G)))
    (φ : PrincipalBundle.Equiv G P (⇑g *ᵖ (MilnorBundleFiber G))) : f.Homotopic g := by
  have h := classifyingMap_homotopic _ _ ψ.toMilnorTotalSpace_op_smul φ.toMilnorTotalSpace_op_smul
  rwa [DFunLike.coe_injective ψ.classifyingMap_toMilnorTotalSpace,
    DFunLike.coe_injective φ.classifyingMap_toMilnorTotalSpace] at h

end

/-- **Homotopic maps to Milnor's classifying space are those with equivalent pullbacks of Milnor's
bundle.** -/
theorem homotopic_iff_nonempty_equiv [IsTopologicalGroup G] {X : Type*} [TopologicalSpace X]
    {f g : C(X, MilnorClassifyingSpace G)} :
    f.Homotopic g ↔ Nonempty (PrincipalBundle.Equiv G (⇑f *ᵖ (MilnorBundleFiber G))
      (⇑g *ᵖ (MilnorBundleFiber G))) :=
  ⟨isNumerable_milnorBundleFiber.nonempty_equiv_pullback, fun ⟨ψ⟩ ↦
    homotopic_of_equiv (.refl _ _) ψ⟩

end PrincipalBundle

namespace NumerablePrincipalBundle

variable (G) [IsTopologicalGroup G] (X : Type v) [TopologicalSpace X]

/-- If `f^*EG` and `g^*EG` are isomorphic, then `f` and `g` are homotopic. -/
theorem ofHomotopyClass_injective : Injective (ofHomotopyClass G X) := by
  refine fun c d ↦ Quotient.inductionOn₂ c d fun f g h ↦ Quotient.sound ?_
  exact PrincipalBundle.homotopic_iff_nonempty_equiv.2 (ofHomotopyClass_mk_eq_mk_iff.1 h)

/-- **The classification of numerable principal bundles.** For every topological group `G` and every
space `X`, sending a map `f : X → BG` to the pullback `f^*EG` of Milnor's universal bundle is a
bijection from the homotopy classes of maps `X → BG` to the isomorphism classes of numerable
principal `G`-bundles over `X`. -/
def homotopyClassEquiv :
    Quotient (⟨_, ContinuousMap.Homotopic.equivalence⟩ : Setoid C(X, MilnorClassifyingSpace G)) ≃
      IsoClass G X :=
  .ofBijective (ofHomotopyClass G X) ⟨ofHomotopyClass_injective G X, ofHomotopyClass_surjective⟩

/-- The bijection `homotopyClassEquiv` sends the class of `f` to the class of `f^*EG`. -/
@[simp]
theorem coe_homotopyClassEquiv : ⇑(homotopyClassEquiv G X) = ofHomotopyClass G X :=
  (rfl)

variable {G X} in
/-- **Reductions of the structure group are lifts of the classifying map up to homotopy.** Let
`φ : G → H` be a continuous homomorphism of topological groups. The numerable principal `H`-bundle
classified by `f : X → BH` is the extension along `φ` of a numerable principal `G`-bundle if and
only if there is a map `g : X → BG` such that `Bφ ∘ g` is homotopic to `f`. -/
theorem exists_extendClass_eq_iff {H : Type w} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (φ : G →ₜ* H) {f : C(X, MilnorClassifyingSpace H)} :
    (∃ c : IsoClass G X, extendClass φ c = ofHomotopyClass H X (Quotient.mk _ f)) ↔
      ∃ g : C(X, MilnorClassifyingSpace G), (φ.milnorClassifyingSpaceMap.comp g).Homotopic f := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ⟨ofHomotopyClass G X (Quotient.mk _ g), ?_⟩⟩
  · obtain ⟨c, rfl⟩ := ofHomotopyClass_surjective c
    induction c using Quotient.inductionOn with | h g
    rw [← ofHomotopyClass_mk_milnorClassifyingSpaceMap_comp] at hc
    exact ⟨g, Quotient.exact (ofHomotopyClass_injective H X hc)⟩
  · rw [← ofHomotopyClass_mk_milnorClassifyingSpaceMap_comp]
    exact congrArg _ (Quotient.sound hg)

end NumerablePrincipalBundle

end TauCeti
