/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Colimit.Module
public import TauCeti.Geometry.Manifold.Bordism.Relative.Group
import TauCeti.Algebra.Colimit.AddCommGroup

/-!
# Compact supports in unoriented bordism

Cycles and bordisms are compact, so each of them meets only a compact part of the space. Hence every
class of the bordism group of `X`, or of a pair `(X, A)`, comes from a compact subset of `X`, and if
a class of a subset becomes zero in `X`, then it does so after adding a compact set. It follows that
the bordism groups commute with directed unions, as long as every compact subset of `X` lies in one
of the members. No other condition on the topology is needed.

For a directed family of subcomplexes with union a Hausdorff CW complex, the condition on compact
subsets is `TauCeti.exists_subset_subcomplex_of_isCompact`.

## Main definitions

* `TauCeti.BordismGroup.directLimitEquiv`, `TauCeti.RelBordismGroup.directLimitEquiv`: the bordism
  groups of a directed union are the direct limits of the groups of the members.

## Main results

* `TauCeti.BordismGroup.exists_isCompact_map_eq`, `TauCeti.RelBordismGroup.exists_isCompact_map_eq`:
  every class comes from a compact subset.
* `TauCeti.BordismGroup.exists_isCompact_map_inclusion_eq_zero`,
  `TauCeti.RelBordismGroup.exists_isCompact_map_inclusion_eq_zero`: every relation comes from a
  compact subset.

## References

* P. E. Conner, E. E. Floyd, *Differentiable Periodic Maps*, Springer (1964), Chapter I, for the
  bordism groups of a pair.
-/

public section

noncomputable section

open Function Set

universe u v w

namespace TauCeti

variable {n : ℕ} {X : Type v} [TopologicalSpace X] {A S : Set X}
  {ι : Type w} [Preorder ι] [IsDirectedOrder ι] {U : ι → Set X}

/-! ### Closed manifolds -/

namespace BordismGroup

private theorem map_val_map_inclusion {S T : Set X} (h : S ⊆ T) (a : BordismGroup.{u} n S) :
    map (.subtypeVal _) (map (.inclusion h) a) =
      map (.subtypeVal _) a :=
  (DFunLike.congr_fun (map_comp _ _) a).symm

/-- **Compact support.** Every bordism class of `X` comes from a compact subset of `X`. -/
theorem exists_isCompact_map_eq (a : BordismGroup.{u} n X) :
    ∃ K : Set X, IsCompact K ∧
      ∃ b : BordismGroup.{u} n K, map (.subtypeVal _) b = a := by
  induction a with | _ s
  let t : BordismCycle.{u} n (range s.f) :=
    { M := s.M
      f := rangeFactorization s.f
      hf := s.hf.subtype_mk _
      t2Space := s.t2Space }
  exact ⟨range s.f, isCompact_range s.hf, .mk t, map_mk _ t⟩

/-- **Compact support of relations.** If the image in `X` of a bordism class of a subset `S` is
zero, then its image in the union of `S` and a compact set is zero. -/
theorem exists_isCompact_map_inclusion_eq_zero (a : BordismGroup.{u} n S)
    (ha : map (.subtypeVal _) a = 0) :
    ∃ K, IsCompact K ∧ map (.inclusion (subset_union_left (s := S) (t := K))) a = 0 := by
  induction a with | _ s
  rw [map_mk] at ha
  obtain ⟨W, _, _, _, _, _, F, φ, h⟩ := mk_eq_zero_iff.1 ha
  refine ⟨range F, isCompact_range F.continuous, ?_⟩
  rw [map_mk]
  exact mk_eq_zero_iff.2 ⟨W, _, _, ‹_›, ‹_›, ‹_›,
    ⟨fun x ↦ ⟨F x, .inr (mem_range_self x)⟩, F.continuous.subtype_mk _⟩, φ,
    fun x ↦ Subtype.ext (h x)⟩

/-- **Continuity.** Let `U` be a directed family of subsets of `X` such that every compact subset of
`X` lies in a member. Then the bordism group of `X` is the direct limit of those of the members. -/
def directLimitEquiv [DecidableEq ι] (hU : Monotone U)
    (hK : ∀ K : Set X, IsCompact K → ∃ i, K ⊆ U i) :
    AddCommGroup.DirectLimit (fun i ↦ BordismGroup.{u} n (U i))
      (fun _ _ hij ↦ map (.inclusion (hU hij))) ≃+ BordismGroup.{u} n X :=
  .ofBijective (AddCommGroup.DirectLimit.lift _ _ _
    (fun _ ↦ map (.subtypeVal _)) fun _ _ hij ↦
      map_val_map_inclusion (hU hij)) <| by
    have : Nonempty ι := ⟨(hK ∅ isCompact_empty).choose⟩
    refine AddCommGroup.DirectLimit.lift_bijective _ (fun p ↦ ?_) fun i a ha ↦ ?_
    · obtain ⟨K, hK', b, rfl⟩ := exists_isCompact_map_eq p
      obtain ⟨i, hi⟩ := hK K hK'
      exact ⟨i, map (.inclusion hi) b, map_val_map_inclusion hi b⟩
    · obtain ⟨K, hK', h⟩ := exists_isCompact_map_inclusion_eq_zero a ha
      obtain ⟨k, hk⟩ := hK K hK'
      obtain ⟨j, hij, hkj⟩ := exists_ge_ge i k
      have := congrArg (map (.inclusion (union_subset (hU hij) (hk.trans (hU hkj))))) h
      rw [map_zero, ← AddMonoidHom.comp_apply, ← map_comp] at this
      exact ⟨j, hij, this⟩

/-- On the group of a member of the family, the isomorphism `directLimitEquiv` is induced by the
inclusion. -/
@[simp] theorem directLimitEquiv_of [DecidableEq ι] (hU : Monotone U)
    (hK : ∀ K : Set X, IsCompact K → ∃ i, K ⊆ U i) (i : ι) (a : BordismGroup.{u} n (U i)) :
    directLimitEquiv hU hK (AddCommGroup.DirectLimit.of _ _ i a) =
      map (.subtypeVal _) a :=
  AddCommGroup.DirectLimit.lift_of _ _ (fun _ _ hij ↦ map_val_map_inclusion (hU hij)) _ _

end BordismGroup

/-! ### Pairs -/

namespace RelBordismGroup

/-- **Compact support.** Every bordism class of a pair `(X, A)` comes from a pair `(K, A ∩ K)` with
`K` a compact subset of `X`. -/
theorem exists_isCompact_map_eq (a : RelBordismGroup.{u} n X A) :
    ∃ K : Set X, IsCompact K ∧ ∃ b : RelBordismGroup.{u} n K (Subtype.val ⁻¹' A),
      map (.subtypeVal _) (fun _ hx ↦ hx) b = a := by
  induction a with | _ s
  let t : RelBordismCycle.{u} n (range s.f) (Subtype.val ⁻¹' A) :=
    { M := s.M
      f := ⟨rangeFactorization s.f, s.f.continuous.subtype_mk _⟩
      mapsTo_boundary := s.mapsTo_boundary }
  exact ⟨range s.f, isCompact_range s.f.continuous, mk t, map_mk _ _ t⟩

/-- **Compact support of relations.** If the image in `(X, A)` of a bordism class of the pair
`(S, A ∩ S)` is zero, then its image is zero for the union of `S` and a compact set instead of
`X`. -/
theorem exists_isCompact_map_inclusion_eq_zero
    (a : RelBordismGroup.{u} n S (Subtype.val ⁻¹' A))
    (ha : map (.subtypeVal _) (B := A) (fun _ hx ↦ hx) a = 0) :
    ∃ K, IsCompact K ∧ map (.inclusion (subset_union_left (s := S) (t := K)))
      (B := Subtype.val ⁻¹' A) (fun _ hx ↦ hx) a = 0 := by
  induction a with | _ s
  obtain ⟨b⟩ := (mk_eq_zero_iff _).1 ((map_mk _ _ s).symm.trans ha)
  refine ⟨range b.F, isCompact_range b.F.continuous, (map_mk _ _ s).trans ?_⟩
  exact (mk_eq_zero_iff _).2 ⟨{
    W := b.W
    F := ⟨fun x ↦ ⟨b.F x, .inr (mem_range_self x)⟩, b.F.continuous.subtype_mk _⟩
    incl := b.incl
    isSmoothEmbedding_incl := b.isSmoothEmbedding_incl
    F_inl := fun x ↦ Subtype.ext (b.F_inl x)
    F_inr := isEmptyElim
    F_mem := b.F_mem }⟩

/-- **Continuity.** Let `U` be a directed family of subsets of `X` such that every compact subset of
`X` lies in a member. Then the bordism group of a pair `(X, A)` is the direct limit of those of the
pairs `(U i, A ∩ U i)`. -/
def directLimitEquiv [DecidableEq ι] (A : Set X) (hU : Monotone U)
    (hK : ∀ K : Set X, IsCompact K → ∃ i, K ⊆ U i) :
    AddCommGroup.DirectLimit (fun i ↦ RelBordismGroup.{u} n (U i) (Subtype.val ⁻¹' A))
      (fun _ _ hij ↦ map (.inclusion (hU hij)) fun _ hx ↦ hx) ≃+ RelBordismGroup.{u} n X A :=
  .ofBijective (AddCommGroup.DirectLimit.lift _ _ _
    (fun _ ↦ map (.subtypeVal _) fun _ hx ↦ hx) fun _ _ _ ↦
      map_map (fun _ ↦ rfl)) <| by
    have : Nonempty ι := ⟨(hK ∅ isCompact_empty).choose⟩
    refine AddCommGroup.DirectLimit.lift_bijective _ (fun p ↦ ?_) fun i a ha ↦ ?_
    · obtain ⟨K, hK', b, rfl⟩ := exists_isCompact_map_eq p
      obtain ⟨i, hi⟩ := hK K hK'
      exact ⟨i, map (.inclusion hi) (fun _ hx ↦ hx) b, map_map (fun _ ↦ rfl) b⟩
    · obtain ⟨K, hK', h⟩ := exists_isCompact_map_inclusion_eq_zero a ha
      obtain ⟨k, hk⟩ := hK K hK'
      obtain ⟨j, hij, hkj⟩ := exists_ge_ge i k
      exact ⟨j, hij, (map_map (fun _ ↦ rfl) a).symm.trans <| (congrArg (map
        (.inclusion (union_subset (hU hij) (hk.trans (hU hkj)))) (B := Subtype.val ⁻¹' A)
          fun _ hx ↦ hx) h).trans (map_zero _)⟩

/-- On the group of a member of the family, the isomorphism `directLimitEquiv` is induced by the
inclusion. -/
@[simp] theorem directLimitEquiv_of [DecidableEq ι] (hU : Monotone U)
    (hK : ∀ K : Set X, IsCompact K → ∃ i, K ⊆ U i) (i : ι)
    (a : RelBordismGroup.{u} n (U i) (Subtype.val ⁻¹' A)) :
    directLimitEquiv A hU hK (AddCommGroup.DirectLimit.of _ _ i a) =
      map (.subtypeVal _) (fun _ hx ↦ hx) a :=
  AddCommGroup.DirectLimit.lift_of _ _ (fun _ _ _ ↦ map_map (fun _ ↦ rfl)) _ _

end RelBordismGroup

end TauCeti
