/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.GapTrivialization
public import TauCeti.Topology.FiberBundle.Principal.Prod
public import TauCeti.Topology.FiberBundle.Principal.Pullback
public import TauCeti.Topology.FiberBundle.Principal.Trivialization.Basic
public import TauCeti.Topology.PartitionOfUnity.Basic
import TauCeti.Topology.PartitionOfUnity.Shrink

/-!
# Numerable principal bundles

A bundle `P` with right actions of `G` on its fibres is *numerable*
(`TauCeti.PrincipalBundle.IsNumerable`) if there are a partition of unity on the base and, for each
index, an equivariant trivialization of `P` over a neighbourhood of the closed support of the
weight. The partition may be indexed by `ℕ`: from any index set, and from supports that need not be
closed, one passes to a countable partition by grouping the gaps of the weights
(`TauCeti.PrincipalBundle.IsNumerable.of_partitionOfUnity`).

Numerability passes to pullbacks along continuous maps, to equivalent bundles and to fibre products,
and every principal bundle over a normal paracompact base is numerable.

## References

* A. Dold, *Partitions of unity in the theory of fibrations*, Ann. of Math. (2) 78 (1963), 223–255.
* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4, §9.
* J. Milnor, J. Stasheff, *Characteristic Classes*, Lemma 5.9 (countably many charts).
-/

public section

open Bundle Function MulOpposite Set

namespace PartitionOfUnity

variable {ι B G : Type*} {P : B → Type*} {s : Set B} [TopologicalSpace B] [Group G]
  [TopologicalSpace G] [TopologicalSpace (TotalSpace G P)] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [∀ b, Nonempty (P b)]

/-- The trivializations glued from equivariant ones over the gaps of a partition of unity are
equivariant. -/
instance isEquivariant_gapTrivialization (ρ : PartitionOfUnity ι B s)
    (e : ι → Trivialization G (π G P)) [∀ i, (e i).IsEquivariant] (n : ℕ) :
    (ρ.gapTrivialization e n).IsEquivariant where
  snd_apply_smul b hb p g := by
    obtain ⟨S, rfl, hpos, hmem⟩ := (ρ.mem_gapTrivialization_baseSet e).1 hb
    rw [ρ.gapTrivialization_apply e hpos hmem, ρ.gapTrivialization_apply e hpos hmem,
      Trivialization.snd_apply_smul _ hmem]

end PartitionOfUnity

namespace TauCeti.PrincipalBundle

variable (G : Type*) {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B'] [Group G]
  [TopologicalSpace G] (P : B → Type*) [TopologicalSpace (TotalSpace G P)]
  [∀ b, MulAction Gᵐᵒᵖ (P b)]

/-- A bundle `P` with model fibre `G` and right actions of `G` on its fibres is **numerable** if
there are a partition of unity `ρ` on the base, indexed by `ℕ`, and equivariant trivializations
`e n` of `P` such that the closed support of `ρ n` lies in the base set of `e n`. By
`TauCeti.PrincipalBundle.IsNumerable.of_partitionOfUnity`, neither the index set `ℕ` nor the closed
supports are a restriction. -/
def IsNumerable : Prop :=
  ∃ (ρ : PartitionOfUnity ℕ B) (e : ℕ → Trivialization G (π G P)),
    (∀ n, (e n).IsEquivariant) ∧ ρ.IsSubordinate fun n ↦ (e n).baseSet

variable {G P}

/-- The definition of a numerable bundle, unfolded. -/
theorem isNumerable_iff : IsNumerable G P ↔
    ∃ (ρ : PartitionOfUnity ℕ B) (e : ℕ → Trivialization G (π G P)),
      (∀ n, (e n).IsEquivariant) ∧ ρ.IsSubordinate fun n ↦ (e n).baseSet :=
  Iff.rfl

namespace IsNumerable

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] in
private theorem nonempty_of_mem_baseSet (e : Trivialization G (π G P)) {b : B}
    (hb : b ∈ e.baseSet) : Nonempty (P b) := by
  obtain ⟨p, -, rfl⟩ := e.proj_surjOn_baseSet hb
  exact ⟨p.snd⟩

/-- The fibres of a numerable bundle are nonempty. -/
theorem nonempty_fiber (h : IsNumerable G P) (b : B) : Nonempty (P b) := by
  obtain ⟨ρ, e, -, hρ⟩ := h
  obtain ⟨n, hn⟩ := ρ.exists_pos (mem_univ b)
  exact nonempty_of_mem_baseSet (e n) (hρ n (subset_tsupport _ hn.ne'))

/-- **A numeration with any index set.** A bundle is numerable if there are a partition of unity
`ρ` on the base, with an arbitrary index set, and equivariant trivializations `e i` whose base set
contains the points where `ρ i` does not vanish. -/
theorem of_partitionOfUnity {ι : Type*} (ρ : PartitionOfUnity ι B)
    (e : ι → Trivialization G (π G P)) (he : ∀ i, (e i).IsEquivariant)
    (hρ : ∀ i, support (ρ i) ⊆ (e i).baseSet) : IsNumerable G P := by
  have (b : B) : Nonempty (P b) := by
    obtain ⟨i, hi⟩ := ρ.exists_pos (mem_univ b)
    exact nonempty_of_mem_baseSet (e i) (hρ i hi.ne')
  refine ⟨ρ.gapPartition.shrink, ρ.gapTrivialization e, fun _ ↦ inferInstance,
    PartitionOfUnity.isSubordinate_shrink fun n b hb ↦ ?_⟩
  rw [ρ.gapTrivialization_baseSet e fun i b hb ↦ hρ i (ne_of_gt hb)]
  exact (ρ.gapPartition.nonneg n b).lt_of_ne' hb

/-- A bundle with a global equivariant trivialization is numerable. -/
theorem of_globalTrivialization (τ : GlobalTrivialization G P) : IsNumerable G P :=
  of_partitionOfUnity (BumpCovering.single () univ).toPartitionOfUnity (fun _ ↦ τ.toTrivialization)
    (fun _ ↦ inferInstance) fun _ b _ ↦ τ.mem_baseSet b

/-- **Every principal bundle over a normal paracompact base is numerable.** -/
theorem of_paracompactSpace [NormalSpace B] [ParacompactSpace B] [∀ b, TopologicalSpace (P b)]
    [FiberBundle G P] [PrincipalBundle G P] : IsNumerable G P := by
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun b ↦ (trivializationAt G P b).baseSet) (fun b ↦ (trivializationAt G P b).open_baseSet)
    fun b _ ↦ mem_iUnion.2 ⟨b, mem_baseSet_trivializationAt G P b⟩
  exact of_partitionOfUnity ρ (trivializationAt G P) (fun _ ↦ inferInstance)
    fun i ↦ (subset_tsupport _).trans (hρ i)

/-- **The pullback of a numerable bundle along a continuous map is numerable.** -/
theorem pullback (h : IsNumerable G P) (f : C(B', B)) :
    IsNumerable G ((f : B' → B) *ᵖ P) := by
  have := h.nonempty_fiber
  obtain ⟨ρ, e, he, hρ⟩ := h
  refine of_partitionOfUnity (ρ.compContinuousMap f) (fun n ↦ (e n).pullback f)
    (fun _ ↦ inferInstance) fun n x hx ↦ hρ n (subset_tsupport _ ?_)
  have hx : ρ.compContinuousMap f n x ≠ 0 := hx
  rwa [PartitionOfUnity.compContinuousMap_apply] at hx

/-- A bundle equivalent to a numerable one is numerable. -/
theorem of_equiv {Q : B → Type*} [TopologicalSpace (TotalSpace G Q)] [∀ b, MulAction Gᵐᵒᵖ (Q b)]
    (h : IsNumerable G P) (ψ : PrincipalBundle.Equiv G P Q) : IsNumerable G Q := by
  obtain ⟨ρ, e, he, hρ⟩ := h
  let Ψ : TotalSpace G Q ≃ₜ TotalSpace G P :=
    { toFun q := ⟨q.proj, (ψ.toEquiv q.proj).symm q.snd⟩
      invFun p := ⟨p.proj, ψ.toEquiv p.proj p.snd⟩
      left_inv q := by simp
      right_inv p := by simp
      continuous_toFun := ψ.continuous_invFun
      continuous_invFun := ψ.continuous_toFun }
  refine of_partitionOfUnity ρ (fun n ↦ (e n).compHomeomorphOfEq Ψ fun _ ↦ rfl)
    (fun n ↦ ⟨fun b hb q g ↦ ?_⟩) fun n b hb ↦ ?_
  swap
  · rw [Trivialization.compHomeomorphOfEq_baseSet]
    exact hρ n (subset_tsupport _ hb)
  rw [Trivialization.compHomeomorphOfEq_baseSet] at hb
  have h := (e n).snd_apply_smul hb ((ψ.toEquiv b).symm q) g
  rw [← ψ.map_smul_symm] at h
  rw [Trivialization.compHomeomorphOfEq_apply, Trivialization.compHomeomorphOfEq_apply]
  exact h

/-- **The fibre product of numerable principal bundles is numerable.** -/
theorem fiberProd {H : Type*} [Group H] [TopologicalSpace H] {Q : B → Type*}
    [TopologicalSpace (TotalSpace H Q)] [∀ b, MulAction Hᵐᵒᵖ (Q b)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle G P] [∀ b, TopologicalSpace (Q b)] [FiberBundle H Q]
    (hP : IsNumerable G P) (hQ : IsNumerable H Q) : IsNumerable (G × H) (FiberProd P Q) := by
  obtain ⟨ρ, e, he, hρ⟩ := hP
  obtain ⟨σ, e', he', hσ⟩ := hQ
  let _ : ∀ b, Zero (P b) := FiberProd.zeroFromOne G
  let _ : ∀ b, Zero (Q b) := FiberProd.zeroFromOne H
  let E (k : ℕ × ℕ) : Trivialization (G × H) (π (G × H) (FiberProd P Q)) := (e k.1).prod (e' k.2)
  refine of_partitionOfUnity (ρ.prod σ) E (fun k ↦ ⟨fun b hb z g ↦
      Prod.ext ((e k.1).snd_apply_smul hb.1 z.fst g.1) ((e' k.2).snd_apply_smul hb.2 z.snd g.2)⟩)
    fun k b hb ↦ ?_
  have hb : ρ k.1 b * σ k.2 b ≠ 0 := by simpa using hb
  exact ⟨hρ k.1 (subset_tsupport _ (left_ne_zero_of_mul hb)),
    hσ k.2 (subset_tsupport _ (right_ne_zero_of_mul hb))⟩

end IsNumerable

end TauCeti.PrincipalBundle
