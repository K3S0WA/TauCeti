/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.PartitionOfUnity
public import TauCeti.Topology.FiberBundle.Principal.MilnorJoin.Bundle
public import TauCeti.Topology.FiberBundle.Principal.MilnorJoin.Coordinates
public import TauCeti.Topology.FiberBundle.Principal.Extension
public import TauCeti.Topology.FiberBundle.Principal.Pullback
import TauCeti.Topology.FiberBundle.Principal.Equivariant

/-!
# Classifying maps to Milnor's classifying space

Let `G` be a topological group, `EG → BG` Milnor's universal bundle and `P` a principal `G`-bundle
over a space `B`. This file translates between the ways to write `P` as a pullback of `EG` and the
continuous equivariant maps `F : P → EG`, and constructs such a map from a countable numeration
of `P`.

* An equivariant map `F` covers a unique map `f : B → BG`, its classifying map
  (`TauCeti.PrincipalBundle.classifyingMap`), and `P` is equivalent to `f^*EG` over `B`
  (`TauCeti.PrincipalBundle.equivPullbackClassifyingMap`).
* Conversely an equivalence `P ≃ f^*EG` gives an equivariant map `P → EG`
  (`TauCeti.PrincipalBundle.Equiv.toMilnorTotalSpace`) whose classifying map is `f`.
* A partition of unity `ρ` on `B` indexed by `ℕ`, with equivariant trivializations `e n` of `P`
  defined where `ρ n` does not vanish, gives the equivariant map
  `TauCeti.PrincipalBundle.milnorMap`: the point `p` over `b` has weight `ρ n b` and, as its label,
  the coordinate of `p` in the chart `e n`. So `P` is a pullback of `EG`
  (`TauCeti.PrincipalBundle.exists_equiv_pullback_milnorBundleFiber`). Nothing is assumed about
  `B`.
* The classifying map is natural in the base (`TauCeti.PrincipalBundle.classifyingMap_comp_lift`)
  and in the group: for a continuous homomorphism `φ : G → H`, if `P` is the pullback of `EG` along
  `f`, then the extension of `P` along `φ` is the pullback of `EH` along `Bφ ∘ f`
  (`TauCeti.PrincipalBundle.Equiv.extendPullback`).

## References

* J. Milnor, *Construction of universal bundles, II*, Ann. of Math. (2) 63 (1956), 430–436, §3.
* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4, §12.
-/

public section

noncomputable section

open Bundle Function MulOpposite Set Topology

universe u

namespace TauCeti

namespace MilnorBundleFiber

variable (G : Type u) [Group G] {X : Type*} (f : X → MilnorClassifyingSpace G)

/-- The canonical map from the pullback `f^*EG` of Milnor's bundle to `EG`. -/
def pullbackVal (z : TotalSpace G (f *ᵖ (MilnorBundleFiber G))) : MilnorTotalSpace G :=
  totalSpaceEquiv G (Pullback.lift f z)

variable {G}

/-- On a point of the fibre of `f^*EG` over `x`, the map to `EG` is the inclusion of the fibre of
`EG` over `f x`. -/
theorem pullbackVal_mk (x : X) (p : MilnorBundleFiber G (f x)) : pullbackVal G f ⟨x, p⟩ = p.val :=
  totalSpaceEquiv_apply _

/-- The canonical map `f^*EG → EG` covers `f`. -/
@[simp]
theorem proj_pullbackVal (z : TotalSpace G (f *ᵖ (MilnorBundleFiber G))) :
    milnorClassifyingSpaceProj G (pullbackVal G f z) = f z.proj :=
  proj_totalSpaceEquiv_apply _

/-- The canonical map `f^*EG → EG` is equivariant. -/
@[simp]
theorem pullbackVal_smul (g : Gᵐᵒᵖ) (z : TotalSpace G (f *ᵖ (MilnorBundleFiber G))) :
    pullbackVal G f (g • z) = g • pullbackVal G f z :=
  totalSpaceEquiv_smul g (Pullback.lift f z)

/-- The canonical map `f^*EG → EG` is continuous. -/
theorem continuous_pullbackVal [TopologicalSpace G] [TopologicalSpace X] :
    Continuous (pullbackVal G f) := by
  have h : ⇑(totalSpaceHomeomorph G) ∘ Pullback.lift f = pullbackVal G f := by
    rw [coe_totalSpaceHomeomorph]
    rfl
  exact h ▸ (totalSpaceHomeomorph G).continuous.comp (Pullback.continuous_lift _ _ f)

/-- A map to the total space of `f^*EG` is continuous if and only if its projection to the base and
its value in `EG` are. -/
theorem continuous_pullback_iff [TopologicalSpace G] [TopologicalSpace X] {Z : Type*}
    [TopologicalSpace Z] {h : Z → TotalSpace G (f *ᵖ (MilnorBundleFiber G))} :
    Continuous h ↔ Continuous (fun z ↦ (h z).proj) ∧ Continuous fun z ↦ pullbackVal G f (h z) :=
  Pullback.continuous_iff.trans <| and_congr_right fun _ ↦ by
    rw [← (totalSpaceHomeomorph G).comp_continuous_iff, coe_totalSpaceHomeomorph]
    rfl

end MilnorBundleFiber

namespace PrincipalBundle

variable {G : Type u} [Group G] [TopologicalSpace G] {B : Type*} [TopologicalSpace B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

section ClassifyingMap

variable (F : C(TotalSpace G P, MilnorTotalSpace G))
  (hF : ∀ (g : G) (p : TotalSpace G P), F (op g • p) = op g • F p)

include hF in
private theorem proj_map_eq {p q : TotalSpace G P} (h : p.proj = q.proj) :
    milnorClassifyingSpaceProj G (F p) = milnorClassifyingSpaceProj G (F q) := by
  obtain ⟨b, p⟩ := p
  obtain ⟨b', q⟩ := q
  obtain rfl : b = b' := h
  exact milnorClassifyingSpaceProj_eq_iff.2
    ⟨op (division G q p), (hF _ _).symm.trans (congrArg F (smul_division_mk q p))⟩

/-- **The classifying map of an equivariant map to Milnor's join.** A continuous equivariant map `F`
from the total space of a principal `G`-bundle over `B` to `EG` induces a continuous map
`B → BG`. -/
def classifyingMap : C(B, MilnorClassifyingSpace G) where
  toFun b := milnorClassifyingSpaceProj G (F (surjInv (FiberBundle.surjective_proj G P) b))
  continuous_toFun := (FiberBundle.isQuotientMap_proj G P).continuous_iff.2 <|
    ((continuous_milnorClassifyingSpaceProj G).comp F.continuous).congr fun _ ↦
      proj_map_eq F hF (surjInv_eq _ _).symm

/-- The classifying map of `F` is covered by `F`. -/
@[simp]
theorem classifyingMap_proj (p : TotalSpace G P) :
    classifyingMap F hF p.proj = milnorClassifyingSpaceProj G (F p) :=
  proj_map_eq F hF (surjInv_eq _ _)

/-- The classifying map of `F` is the only map of the bases covered by `F`. -/
theorem eq_classifyingMap {f : B → MilnorClassifyingSpace G}
    (hf : ∀ p : TotalSpace G P, f p.proj = milnorClassifyingSpaceProj G (F p)) :
    f = classifyingMap F hF := by
  refine funext fun b ↦ ?_
  obtain ⟨p, rfl⟩ := FiberBundle.surjective_proj G P b
  rw [hf, classifyingMap_proj]

/-- **Naturality of the classifying map in the base.** The composite of the canonical map
`g^*P → P` with `F` classifies the pullback `g^*P` along `f ∘ g`, where `f` is the classifying map
of `F`. -/
theorem classifyingMap_comp_lift [∀ b, Nonempty (P b)] {B' : Type*} [TopologicalSpace B']
    (g : C(B', B)) :
    classifyingMap (P := (g : B' → B) *ᵖ P)
      (F.comp ⟨Pullback.lift g, Pullback.continuous_lift G P g⟩)
      (fun h p ↦ hF h (Pullback.lift g p)) = (classifyingMap F hF).comp g :=
  DFunLike.coe_injective <| (eq_classifyingMap (P := (g : B' → B) *ᵖ P) _ _ fun p ↦
    classifyingMap_proj F hF (Pullback.lift g p)).symm

variable [IsTopologicalGroup G]

private def fiberMap (b : B) (p : P b) : MilnorBundleFiber G (classifyingMap F hF b) :=
  ⟨F ⟨b, p⟩, MulAction.orbitRel.Quotient.mem_orbit.2
    ((classifyingMap_proj F hF ⟨b, p⟩).trans (milnorClassifyingSpaceProj_def _)).symm⟩

/-- **A principal bundle is the pullback of Milnor's bundle along its classifying map**: for a
continuous equivariant map `F : P → EG` with classifying map `f : B → BG`, the equivalence
`P ≃ f^*EG` over `B` sending `p` to `(p.proj, F p)`. -/
def equivPullbackClassifyingMap :
    PrincipalBundle.Equiv G P (classifyingMap F hF *ᵖ (MilnorBundleFiber G)) :=
  .ofEquivariant (fun _ ↦ MonoidHom.id G) (fun _ p ↦ p)
    (fiberMap F hF) (fun _ _ _ ↦ rfl) (fun b p g ↦ Subtype.ext (hF g ⟨b, p⟩)) continuous_id
    ((MilnorBundleFiber.continuous_pullback_iff _).2
      ⟨FiberBundle.continuous_proj G P, F.continuous.congr fun p ↦
        (MilnorBundleFiber.pullbackVal_mk _ _ (fiberMap F hF p.proj p.snd)).symm⟩)

/-- The equivalence `P ≃ f^*EG` lies over the map `F : P → EG`. -/
@[simp]
theorem pullbackVal_equivPullbackClassifyingMap (b : B) (p : P b) :
    MilnorBundleFiber.pullbackVal G (classifyingMap F hF)
      ⟨b, (equivPullbackClassifyingMap F hF).toEquiv b p⟩ = F ⟨b, p⟩ :=
  (congrArg (fun q ↦ MilnorBundleFiber.pullbackVal G (classifyingMap F hF) ⟨b, q⟩)
    (Equiv.ofEquivariant_toEquiv_apply_map _ (fun _ p ↦ p) _ _ _ _ _ p)).trans <|
      MilnorBundleFiber.pullbackVal_mk _ _ (fiberMap F hF b p)

end ClassifyingMap

/-- The equivariant map `P → EG` defined by an equivalence of `P` with the pullback of Milnor's
bundle along a map `f`. -/
def Equiv.toMilnorTotalSpace {f : B → MilnorClassifyingSpace G}
    (ψ : PrincipalBundle.Equiv G P (f *ᵖ (MilnorBundleFiber G))) :
    C(TotalSpace G P, MilnorTotalSpace G) where
  toFun p := MilnorBundleFiber.pullbackVal G f ⟨p.proj, ψ.toEquiv p.proj p.snd⟩
  continuous_toFun := (MilnorBundleFiber.continuous_pullbackVal f).comp ψ.continuous_toFun

section Equiv

variable {f : B → MilnorClassifyingSpace G}
  (ψ : PrincipalBundle.Equiv G P (f *ᵖ (MilnorBundleFiber G)))

omit [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [PrincipalBundle G P] in
/-- The map `P → EG` defined by an equivalence `ψ : P ≃ f^*EG` is `ψ` followed by the canonical map
`f^*EG → EG`. -/
theorem Equiv.toMilnorTotalSpace_apply (p : TotalSpace G P) :
    ψ.toMilnorTotalSpace p =
      MilnorBundleFiber.pullbackVal G f ⟨p.proj, ψ.toEquiv p.proj p.snd⟩ :=
  (rfl)

omit [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [PrincipalBundle G P] in
/-- The map `P → EG` defined by an equivalence `P ≃ f^*EG` is equivariant. -/
theorem Equiv.toMilnorTotalSpace_op_smul (g : G) (p : TotalSpace G P) :
    ψ.toMilnorTotalSpace (op g • p) = op g • ψ.toMilnorTotalSpace p := by
  rw [toMilnorTotalSpace_apply, toMilnorTotalSpace_apply, ← MilnorBundleFiber.pullbackVal_smul]
  exact congrArg (fun q ↦ MilnorBundleFiber.pullbackVal G f ⟨p.proj, q⟩)
    (ψ.map_smul p.proj p.snd g)

omit [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [PrincipalBundle G P] in
/-- The map `P → EG` defined by an equivalence `P ≃ f^*EG` covers `f`. -/
@[simp]
theorem Equiv.proj_toMilnorTotalSpace (p : TotalSpace G P) :
    milnorClassifyingSpaceProj G (ψ.toMilnorTotalSpace p) = f p.proj :=
  MilnorBundleFiber.proj_pullbackVal f _

/-- **The maps classifying `P` are the maps covered by equivariant maps.** If `P` is equivalent to
`f^*EG`, then `f` is the classifying map of the corresponding equivariant map `P → EG`. -/
theorem Equiv.classifyingMap_toMilnorTotalSpace :
    ⇑(classifyingMap ψ.toMilnorTotalSpace ψ.toMilnorTotalSpace_op_smul) = f :=
  (eq_classifyingMap _ _ fun p ↦ (ψ.proj_toMilnorTotalSpace p).symm).symm

end Equiv

/-! ### Naturality in the group -/

section Extend

universe v

variable {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {f : C(B, MilnorClassifyingSpace G)} (φ : G →ₜ* H)
  (ψ : PrincipalBundle.Equiv G P (⇑f *ᵖ (MilnorBundleFiber G)))

private def extendFiberMap (b : B) (p : P b) :
    MilnorBundleFiber H (φ.milnorClassifyingSpaceMap (f b)) :=
  ⟨MilnorTotalSpace.map φ.toContinuousMap (ψ.toMilnorTotalSpace ⟨b, p⟩),
    MulAction.orbitRel.Quotient.mem_orbit.2 <| by
      rw [← milnorClassifyingSpaceProj_def, ← ContinuousMonoidHom.milnorClassifyingSpaceMap_proj,
        ψ.proj_toMilnorTotalSpace]⟩

/-- **Naturality of the classification in the group.** Let `φ : G → H` be a continuous homomorphism
of topological groups. If the principal `G`-bundle `P` is the pullback of `EG` along `f : B → BG`,
then the principal `H`-bundle obtained from `P` by extending the structure group along `φ` is the
pullback of `EH` along `Bφ ∘ f`. -/
def Equiv.extendPullback :
    PrincipalBundle.Equiv H (Extend P (φ : G →* H) φ.continuous)
      (⇑(φ.milnorClassifyingSpaceMap.comp f) *ᵖ (MilnorBundleFiber H)) :=
  Extend.principalEquivOfEquivariant
    (Q := ⇑(φ.milnorClassifyingSpaceMap.comp f) *ᵖ (MilnorBundleFiber H)) (φ : G →* H) φ.continuous
    (extendFiberMap φ ψ)
    (fun b p g ↦ Subtype.ext <| (congrArg (MilnorTotalSpace.map φ.toContinuousMap)
      (ψ.toMilnorTotalSpace_op_smul g ⟨b, p⟩)).trans (MilnorTotalSpace.map_op_smul φ g _))
    ((MilnorBundleFiber.continuous_pullback_iff _).2 ⟨FiberBundle.continuous_proj G P,
      ((MilnorTotalSpace.map φ.toContinuousMap).continuous.comp
        ψ.toMilnorTotalSpace.continuous).congr fun p ↦
          (MilnorBundleFiber.pullbackVal_mk _ _ (extendFiberMap φ ψ p.proj p.snd)).symm⟩)

/-- On the points `[p, 1]` of the extension, `extendPullback` lies over the composite
`P → EG → EH`. -/
theorem Equiv.pullbackVal_extendPullback_inl (b : B) (p : P b) :
    MilnorBundleFiber.pullbackVal H (φ.milnorClassifyingSpaceMap.comp f)
        ⟨b, (ψ.extendPullback φ).toEquiv b (Extend.inl (φ : G →* H) φ.continuous p)⟩ =
      MilnorTotalSpace.map φ.toContinuousMap (ψ.toMilnorTotalSpace ⟨b, p⟩) := by
  have h : (ψ.extendPullback φ).toEquiv b (Extend.inl (φ : G →* H) φ.continuous p) =
      extendFiberMap φ ψ b p :=
    (DFunLike.congr_fun (congrFun (Extend.principalEquivOfEquivariant_toEquiv
      (Q := ⇑(φ.milnorClassifyingSpaceMap.comp f) *ᵖ (MilnorBundleFiber H)) (φ : G →* H)
      φ.continuous (extendFiberMap φ ψ) _ _) b) _).trans <|
        Extend.equivOfEquivariant_inl (Q := ⇑(φ.milnorClassifyingSpaceMap.comp f) *ᵖ
          (MilnorBundleFiber H)) (φ : G →* H) φ.continuous (extendFiberMap φ ψ) _ p
  rw [h]
  exact MilnorBundleFiber.pullbackVal_mk _ _ (extendFiberMap φ ψ b p)

end Extend

/-! ### The classifying map of a numeration -/

section Numeration

variable (ρ : PartitionOfUnity ℕ B) (e : ℕ → Trivialization G (π G P))
  (hρ : ∀ n, support (ρ n) ⊆ (e n).baseSet)

/-- **The map to Milnor's join defined by a numeration.** Let `ρ` be a partition of unity on the
base of `P` and let `e n` be trivializations of `P` defined where `ρ n` does not vanish. The point
`p` over `b` is sent to the point of `EG` with weight `ρ n b` at the index `n`, labelled by the
coordinate of `p` in the chart `e n`. -/
def milnorMap : C(TotalSpace G P, MilnorTotalSpace G) :=
  MilnorTotalSpace.ofCoord (fun n ↦ (ρ n).comp ⟨π G P, FiberBundle.continuous_proj G P⟩)
    (fun n p ↦ (e n p).2) (fun n p ↦ ρ.nonneg n p.proj)
    (fun p ↦ ρ.locallyFinite.point_finite p.proj) (fun p ↦ ρ.sum_eq_one (mem_univ p.proj))
    fun n ↦ continuousOn_snd.comp (t := univ) ((e n).continuousOn.mono fun _ hp ↦
      (e n).mem_source.2 (hρ n hp.ne')) (mapsTo_univ _ _)

omit [Group G] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- The weight of `milnorMap ρ e` at `n` is `ρ n`. -/
@[simp]
theorem weight_milnorMap (n : ℕ) (p : TotalSpace G P) :
    MilnorTotalSpace.weight n (milnorMap ρ e hρ p) = ρ n p.proj :=
  MilnorTotalSpace.weight_ofCoord _ _ _ _ _ _ n p

omit [Group G] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- The label of `milnorMap ρ e` at `n`, where `ρ n` is positive, is the coordinate in the chart
`e n`. -/
@[simp]
theorem label_milnorMap {n : ℕ} {p : TotalSpace G P} (hp : 0 < ρ n p.proj) :
    MilnorTotalSpace.label n (milnorMap ρ e hρ p) = (e n p).2 :=
  MilnorTotalSpace.label_ofCoord _ _ _ _ _ _ hp

omit [PrincipalBundle G P] in
/-- The map to Milnor's join defined by a numeration with equivariant trivializations is
equivariant. -/
theorem milnorMap_op_smul [∀ n, (e n).IsEquivariant] (g : G) (p : TotalSpace G P) :
    milnorMap ρ e hρ (op g • p) = op g • milnorMap ρ e hρ p :=
  MilnorTotalSpace.ofCoord_op_smul (X := TotalSpace G P) _ _ _ _ _ _ (fun _ _ _ ↦ rfl)
    (fun n g p hp ↦ (e n).snd_apply_smul (hρ n hp.ne') p.snd g) g p

/-- The weight at `n` of the classifying map of a numeration is the `n`-th function of the partition
of unity. -/
theorem baseWeight_classifyingMap_milnorMap [∀ n, (e n).IsEquivariant] (n : ℕ) (b : B) :
    MilnorClassifyingSpace.baseWeight G n
      (classifyingMap (milnorMap ρ e hρ) (milnorMap_op_smul ρ e hρ) b) = ρ n b := by
  obtain ⟨p, rfl⟩ := FiberBundle.surjective_proj G P b
  rw [classifyingMap_proj, MilnorClassifyingSpace.baseWeight_proj, weight_milnorMap]

include hρ in
/-- **A principal bundle with a countable numeration is a pullback of Milnor's bundle.** -/
theorem exists_equiv_pullback_milnorBundleFiber [IsTopologicalGroup G]
    [∀ n, (e n).IsEquivariant] :
    ∃ f : C(B, MilnorClassifyingSpace G),
      Nonempty (PrincipalBundle.Equiv G P (f *ᵖ (MilnorBundleFiber G))) :=
  ⟨_, ⟨equivPullbackClassifyingMap (milnorMap ρ e hρ) (milnorMap_op_smul ρ e hρ)⟩⟩

end Numeration

end PrincipalBundle

end TauCeti
