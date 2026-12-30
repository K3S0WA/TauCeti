/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Principal.HomotopyInvariance
public import TauCeti.Topology.FiberBundle.Principal.MilnorJoin.ClassifyingMap

/-!
# Isomorphism classes of numerable principal bundles and maps to Milnor's classifying space

Let `G` be a topological group and `X` a space. The principal `G`-bundles over `X` which are
numerable form the type `TauCeti.NumerablePrincipalBundle G X`, and their isomorphism classes the
type `TauCeti.NumerablePrincipalBundle.IsoClass G X`. Pulling back along a continuous map depends
only on its homotopy class (`TauCeti.NumerablePrincipalBundle.pullbackClass_eq_of_homotopic`), so a
homotopy equivalence of base spaces gives a bijection of isomorphism classes
(`TauCeti.NumerablePrincipalBundle.pullbackClassEquiv`).

Milnor's bundle `EG` over the classifying space `BG` is numerable, and every numerable principal
`G`-bundle over `X`, for any space `X`, is the pullback of `EG` along a continuous map `X → BG`
(`TauCeti.PrincipalBundle.IsNumerable.exists_equiv_pullback`). So `f ↦ f^*EG` defines a surjection
from the homotopy classes of maps `X → BG` to the isomorphism classes of numerable principal
`G`-bundles over `X` (`TauCeti.NumerablePrincipalBundle.ofHomotopyClass_surjective`).

The surjection is natural in `X` (`TauCeti.NumerablePrincipalBundle.ofHomotopyClass_mk_comp`), and
in `G`: for a continuous homomorphism `φ : G → H`, extension of the structure group along `φ`
corresponds to composition with `Bφ : BG → BH`
(`TauCeti.NumerablePrincipalBundle.ofHomotopyClass_mk_milnorClassifyingSpaceMap_comp`). In
particular the extension of a numerable principal bundle is numerable.

The fibres of the bundles in `TauCeti.NumerablePrincipalBundle G X` lie in the universe of `G`. This
is no restriction: a numerable principal bundle with fibres in any universe is equivalent to a
pullback of `EG`, whose fibres lie in the universe of `G`.

## References

* J. Milnor, *Construction of universal bundles, II*, Ann. of Math. (2) 63 (1956), 430–436, §3.
* A. Dold, *Partitions of unity in the theory of fibrations*, Ann. of Math. (2) 78 (1963), 223–255.
* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4, §§10–12.
-/

public noncomputable section

open Bundle ContinuousMap Function MulOpposite Set Topology

universe u v w

namespace TauCeti

namespace PrincipalBundle

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Milnor's universal bundle is numerable.** -/
theorem isNumerable_milnorBundleFiber : IsNumerable G (MilnorBundleFiber G) :=
  .of_partitionOfUnity (milnorPartitionOfUnity G) (milnorTrivialization G) (fun _ ↦ inferInstance)
    fun i ↦ (subset_tsupport _).trans (baseSet_milnorTrivialization G i ▸
      isSubordinate_milnorPartitionOfUnity G i)

/-- **Every numerable principal bundle is a pullback of Milnor's universal bundle.** Nothing is
assumed about the base or about the topological group `G`. -/
theorem IsNumerable.exists_equiv_pullback {B : Type*} [TopologicalSpace B] {P : B → Type*}
    [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
    [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] (h : IsNumerable G P) :
    ∃ f : C(B, MilnorClassifyingSpace G),
      Nonempty (PrincipalBundle.Equiv G P (f *ᵖ (MilnorBundleFiber G))) := by
  obtain ⟨ρ, e, he, hρ⟩ := isNumerable_iff.1 h
  exact exists_equiv_pullback_milnorBundleFiber ρ e fun n ↦ (subset_tsupport _).trans (hρ n)

/-- **The extension of a numerable principal bundle along a homomorphism of the structure group is
numerable.** -/
theorem IsNumerable.extend {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {B : Type*} [TopologicalSpace B] {P : B → Type*} [TopologicalSpace (TotalSpace G P)]
    [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
    [PrincipalBundle G P] (h : IsNumerable G P) (φ : G →ₜ* H) :
    IsNumerable H (Extend P (φ : G →* H) φ.continuous) := by
  obtain ⟨f, ⟨ψ⟩⟩ := h.exists_equiv_pullback
  exact (isNumerable_milnorBundleFiber.pullback _).of_equiv (ψ.extendPullback φ).symm

end PrincipalBundle

open PrincipalBundle

/-- A numerable principal `G`-bundle over `X`, with fibres in the universe of `G`. -/
structure NumerablePrincipalBundle (G : Type u) [Group G] [TopologicalSpace G] (X : Type v)
    [TopologicalSpace X] where
  /-- The fibres of the bundle. -/
  Fiber : X → Type u
  [topologicalSpaceTotalSpace : TopologicalSpace (TotalSpace G Fiber)]
  [topologicalSpaceFiber : ∀ x, TopologicalSpace (Fiber x)]
  [fiberBundle : FiberBundle G Fiber]
  [mulAction : ∀ x, MulAction Gᵐᵒᵖ (Fiber x)]
  [principalBundle : PrincipalBundle G Fiber]
  /-- The bundle is numerable. -/
  isNumerable : IsNumerable G Fiber

namespace NumerablePrincipalBundle

attribute [instance] topologicalSpaceTotalSpace topologicalSpaceFiber fiberBundle mulAction
  principalBundle

variable (G : Type u) [Group G] [TopologicalSpace G] (X : Type v) [TopologicalSpace X]

/-- Two numerable principal bundles are related if they are equivalent as principal bundles. -/
instance setoid : Setoid (NumerablePrincipalBundle G X) where
  r P Q := Nonempty (PrincipalBundle.Equiv G P.Fiber Q.Fiber)
  iseqv := ⟨fun _ ↦ ⟨.refl _ _⟩, fun ⟨ψ⟩ ↦ ⟨ψ.symm⟩, fun ⟨ψ⟩ ⟨φ⟩ ↦ ⟨ψ.trans φ⟩⟩

/-- The isomorphism classes of numerable principal `G`-bundles over `X`. -/
def IsoClass : Type (max (u + 1) v) := Quotient (setoid G X)

variable {G X} {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

/-- The isomorphism class of a numerable principal bundle. -/
def toClass (P : NumerablePrincipalBundle G X) : IsoClass G X := Quotient.mk _ P

/-- Two numerable principal bundles have the same class exactly when they are equivalent. -/
theorem toClass_eq_iff {P Q : NumerablePrincipalBundle G X} :
    P.toClass = Q.toClass ↔ Nonempty (PrincipalBundle.Equiv G P.Fiber Q.Fiber) :=
  Quotient.eq

/-- Every isomorphism class is the class of a numerable principal bundle. -/
theorem toClass_surjective : Surjective (toClass : NumerablePrincipalBundle G X → IsoClass G X) :=
  Quotient.mk_surjective

/-- An invariant of numerable principal bundles under equivalence, as a function on isomorphism
classes. -/
def IsoClass.lift {α : Sort*} (f : NumerablePrincipalBundle G X → α)
    (hf : ∀ P Q, PrincipalBundle.Equiv G P.Fiber Q.Fiber → f P = f Q) (c : IsoClass G X) : α :=
  Quotient.lift (s := setoid G X) f (fun P Q ⟨ψ⟩ ↦ hf P Q ψ) c

/-- The value of `IsoClass.lift f` on the class of `P` is `f P`. -/
@[simp]
theorem IsoClass.lift_toClass {α : Sort*} (f : NumerablePrincipalBundle G X → α)
    (hf : ∀ P Q, PrincipalBundle.Equiv G P.Fiber Q.Fiber → f P = f Q)
    (P : NumerablePrincipalBundle G X) : P.toClass.lift f hf = f P :=
  (rfl)

/-- The pullback of a numerable principal bundle along a continuous map. -/
-- Exposed, like `milnor` and `extend` below, because equivalences are stated for the fibres.
@[expose] def pullback (P : NumerablePrincipalBundle G X) (f : C(Y, X)) :
    NumerablePrincipalBundle G Y :=
  have := nonempty_fiber_of_nonempty G P.Fiber
  { Fiber := (f : Y → X) *ᵖ P.Fiber
    isNumerable := P.isNumerable.pullback f }

/-- The pullback of isomorphism classes along a continuous map. -/
def pullbackClass (f : C(Y, X)) : IsoClass G X → IsoClass G Y :=
  IsoClass.lift (fun P ↦ (P.pullback f).toClass) fun _ _ ψ ↦ toClass_eq_iff.2 ⟨ψ.pullback f⟩

/-- The pullback of the class of `P` is the class of the pullback of `P`. -/
@[simp]
theorem pullbackClass_toClass (f : C(Y, X)) (P : NumerablePrincipalBundle G X) :
    pullbackClass f P.toClass = (P.pullback f).toClass :=
  (rfl)

/-- Pullback along the identity is the identity on isomorphism classes. -/
@[simp]
theorem pullbackClass_id (c : IsoClass G X) : pullbackClass (.id X) c = c := by
  obtain ⟨P, rfl⟩ := toClass_surjective c
  exact toClass_eq_iff.2 ⟨Equiv.pullbackId G P.Fiber (FiberBundle.continuous_proj G P.Fiber)⟩

/-- Pullback of isomorphism classes along a composite is the iterated pullback. -/
theorem pullbackClass_comp (f : C(Y, X)) (g : C(Z, Y)) (c : IsoClass G X) :
    pullbackClass (f.comp g) c = pullbackClass g (pullbackClass f c) := by
  obtain ⟨P, rfl⟩ := toClass_surjective c
  exact toClass_eq_iff.2 ⟨Equiv.pullbackComp G P.Fiber f g.continuous⟩

variable [IsTopologicalGroup G]

/-- **Homotopic maps pull back a numerable principal bundle to isomorphic bundles.** -/
theorem pullbackClass_eq_of_homotopic {f g : C(Y, X)} (h : f.Homotopic g) :
    (pullbackClass f : IsoClass G X → IsoClass G Y) = pullbackClass g := by
  funext c
  obtain ⟨P, rfl⟩ := toClass_surjective c
  exact toClass_eq_iff.2 (P.isNumerable.nonempty_equiv_pullback h)

variable (G) in
/-- **A homotopy equivalence `X ≃ Y` identifies the isomorphism classes of numerable principal
bundles over `Y` and over `X`.** -/
def pullbackClassEquiv (e : X ≃ₕ Y) : IsoClass G Y ≃ IsoClass G X where
  toFun := pullbackClass e.toFun
  invFun := pullbackClass e.invFun
  left_inv c := by
    rw [← pullbackClass_comp, pullbackClass_eq_of_homotopic e.right_inv, pullbackClass_id]
  right_inv c := by
    rw [← pullbackClass_comp, pullbackClass_eq_of_homotopic e.left_inv, pullbackClass_id]

/-- The bijection of a homotopy equivalence `e` is pullback along `e`. -/
@[simp]
theorem coe_pullbackClassEquiv (e : X ≃ₕ Y) :
    ⇑(pullbackClassEquiv G e) = pullbackClass e.toFun :=
  (rfl)

variable (G) in
/-- Milnor's universal bundle, as a numerable principal bundle over Milnor's classifying space. -/
@[expose] def milnor : NumerablePrincipalBundle G (MilnorClassifyingSpace G) where
  Fiber := MilnorBundleFiber G
  isNumerable := isNumerable_milnorBundleFiber

variable (G X) in
/-- The map from the homotopy classes of maps `X → BG` to the isomorphism classes of numerable
principal `G`-bundles over `X` sending the class of `f` to the class of `f^*EG`. -/
def ofHomotopyClass :
    Quotient (⟨_, ContinuousMap.Homotopic.equivalence⟩ : Setoid C(X, MilnorClassifyingSpace G)) →
      IsoClass G X :=
  Quotient.lift (fun f ↦ pullbackClass f (milnor G).toClass) fun _ _ h ↦
    congrFun (pullbackClass_eq_of_homotopic h) _

/-- The map `ofHomotopyClass` sends the homotopy class of `f` to the class of `f^*EG`. -/
theorem ofHomotopyClass_mk (f : C(X, MilnorClassifyingSpace G)) :
    ofHomotopyClass G X (Quotient.mk _ f) = pullbackClass f (milnor G).toClass :=
  (rfl)

/-- The class of `P` is the image of the homotopy class of `f` exactly when `P` is equivalent to
`f^*EG`. -/
theorem toClass_eq_ofHomotopyClass_mk_iff {P : NumerablePrincipalBundle G X}
    {f : C(X, MilnorClassifyingSpace G)} :
    P.toClass = ofHomotopyClass G X (Quotient.mk _ f) ↔
      Nonempty (PrincipalBundle.Equiv G P.Fiber (f *ᵖ (MilnorBundleFiber G))) :=
  toClass_eq_iff

/-- The homotopy classes of `f` and `g` have the same image exactly when `f^*EG` and `g^*EG` are
equivalent. -/
theorem ofHomotopyClass_mk_eq_mk_iff {f g : C(X, MilnorClassifyingSpace G)} :
    ofHomotopyClass G X (Quotient.mk _ f) = ofHomotopyClass G X (Quotient.mk _ g) ↔
      Nonempty (PrincipalBundle.Equiv G (⇑f *ᵖ (MilnorBundleFiber G))
        (⇑g *ᵖ (MilnorBundleFiber G))) :=
  toClass_eq_iff

/-- **Every isomorphism class of numerable principal bundles is the class of a pullback of Milnor's
bundle.** -/
theorem ofHomotopyClass_surjective : Surjective (ofHomotopyClass G X) := by
  intro c
  obtain ⟨P, rfl⟩ := toClass_surjective c
  obtain ⟨f, ⟨ψ⟩⟩ := P.isNumerable.exists_equiv_pullback
  exact ⟨Quotient.mk _ f, (toClass_eq_ofHomotopyClass_mk_iff.2 ⟨ψ⟩).symm⟩

/-- **Naturality in the base**: precomposition with `g : Y → X` on homotopy classes of maps to `BG`
corresponds to pullback of bundles along `g`. -/
theorem ofHomotopyClass_mk_comp (f : C(X, MilnorClassifyingSpace G)) (g : C(Y, X)) :
    ofHomotopyClass G Y (Quotient.mk _ (f.comp g)) =
      pullbackClass g (ofHomotopyClass G X (Quotient.mk _ f)) :=
  pullbackClass_comp f g _

section Extend

variable {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (φ : G →ₜ* H)

/-- The extension of a numerable principal `G`-bundle along a continuous homomorphism `φ : G → H`
of topological groups. -/
@[expose] def extend (P : NumerablePrincipalBundle G X) : NumerablePrincipalBundle H X where
  Fiber := Extend P.Fiber (φ : G →* H) φ.continuous
  isNumerable := P.isNumerable.extend φ

/-- The extension of isomorphism classes of numerable principal bundles along a continuous
homomorphism of topological groups. -/
def extendClass : IsoClass G X → IsoClass H X :=
  IsoClass.lift (fun P ↦ (P.extend φ).toClass) fun _ _ ψ ↦
    toClass_eq_iff.2 ⟨ψ.extend (φ : G →* H) φ.continuous⟩

/-- The extension of the class of `P` is the class of the extension of `P`. -/
@[simp]
theorem extendClass_toClass (P : NumerablePrincipalBundle G X) :
    extendClass φ P.toClass = (P.extend φ).toClass :=
  (rfl)

/-- **Naturality in the group**: composition with `Bφ : BG → BH` on homotopy classes of maps
corresponds to extension of the structure group along `φ`. -/
theorem ofHomotopyClass_mk_milnorClassifyingSpaceMap_comp (f : C(X, MilnorClassifyingSpace G)) :
    ofHomotopyClass H X (Quotient.mk _ (φ.milnorClassifyingSpaceMap.comp f)) =
      extendClass φ (ofHomotopyClass G X (Quotient.mk _ f)) := by
  have := nonempty_fiber_of_nonempty G (MilnorBundleFiber G)
  exact toClass_eq_iff.2 ⟨(Equiv.extendPullback φ
    (PrincipalBundle.Equiv.refl G ((f : X → MilnorClassifyingSpace G) *ᵖ
      (MilnorBundleFiber G)))).symm⟩

/-- Extension of the structure group commutes with pullback. -/
theorem extendClass_pullbackClass (g : C(Y, X)) (c : IsoClass G X) :
    extendClass φ (pullbackClass g c) = pullbackClass g (extendClass φ c) := by
  obtain ⟨⟨f⟩, rfl⟩ := ofHomotopyClass_surjective c
  exact (congrArg _ (ofHomotopyClass_mk_comp f g)).symm.trans <|
    (ofHomotopyClass_mk_milnorClassifyingSpaceMap_comp φ (f.comp g)).symm.trans <|
      (ofHomotopyClass_mk_comp (φ.milnorClassifyingSpaceMap.comp f) g).trans <|
        congrArg _ (ofHomotopyClass_mk_milnorClassifyingSpaceMap_comp φ f)

/-- Extension along the identity homomorphism is the identity on isomorphism classes. -/
@[simp]
theorem extendClass_id (c : IsoClass G X) : extendClass (.id G) c = c := by
  obtain ⟨⟨f⟩, rfl⟩ := ofHomotopyClass_surjective c
  refine (ofHomotopyClass_mk_milnorClassifyingSpaceMap_comp (.id G) f).symm.trans ?_
  rw [ContinuousMonoidHom.milnorClassifyingSpaceMap_id, ContinuousMap.id_comp]
  rfl

/-- Extension along a composite of homomorphisms is the iterated extension on isomorphism
classes. -/
theorem extendClass_comp {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    (χ : H →ₜ* K) (c : IsoClass G X) :
    extendClass (χ.comp φ) c = extendClass χ (extendClass φ c) := by
  obtain ⟨⟨f⟩, rfl⟩ := ofHomotopyClass_surjective c
  refine (ofHomotopyClass_mk_milnorClassifyingSpaceMap_comp (χ.comp φ) f).symm.trans ?_
  rw [ContinuousMonoidHom.milnorClassifyingSpaceMap_comp, ContinuousMap.comp_assoc]
  exact (ofHomotopyClass_mk_milnorClassifyingSpaceMap_comp χ _).trans <|
    congrArg _ (ofHomotopyClass_mk_milnorClassifyingSpaceMap_comp φ f)

end Extend

end NumerablePrincipalBundle

end TauCeti
