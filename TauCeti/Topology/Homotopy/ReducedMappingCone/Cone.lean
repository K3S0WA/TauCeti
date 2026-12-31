/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Homotopic.Rel
public import TauCeti.Topology.Homotopy.ReducedMappingCone.Basic
import TauCeti.Topology.Category.BasedTopologicalSpace.TrackSpace

/-!
# The reduced cone

The reduced cone `CX` on a based space `X` is the reduced mapping cone of the identity of `X`. It is
contractible relative to its basepoint
(`TauCeti.BasedTopologicalSpace.reducedMappingCone.homotopicRel_id_const`): every cone line is
contracted to the apex.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0 (cones).
-/

public section

noncomputable section

universe u

open CategoryTheory Set
open scoped unitInterval

namespace TauCeti.BasedTopologicalSpace.reducedMappingCone

variable (X : BasedTopologicalSpace.{u})

/-- The square formed by a based map and the identities. The map which it induces on mapping cones
is the map `CX ⟶ CY`, `(t, x) ↦ (t, g x)`, of reduced cones. -/
abbrev idSquare {X Y : BasedTopologicalSpace.{u}} (g : X ⟶ Y) :
    Arrow.mk (show X ⟶ X from Hom.id X) ⟶ Arrow.mk (show Y ⟶ Y from Hom.id Y) :=
  Arrow.homMk g g ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The track of a point of the reduced cone under the contraction to the apex: on the cone line
through `x` it runs from height `t` to the apex. -/
private def coneTrack :
    Hom (reducedMappingCone (Hom.id X)) (trackSpace (reducedMappingCone (Hom.id X))) :=
  desc (Hom.id X)
    { toContinuousMap := ((line (Hom.id X)).comp ⟨Prod.swap, continuous_swap⟩).curry
      map_basepoint := ContinuousMap.ext fun s ↦ line_basepoint _ s }
    { toContinuousMap := ((line (Hom.id X)).comp
        (⟨fun p : (I × X.carrier) × I ↦ (σ (σ p.1.1 * σ p.2), p.1.2), by fun_prop⟩ : C(_, _))).curry
      map_zero_left := fun x ↦ ContinuousMap.ext fun s ↦ by simp
      map_one_left := fun x ↦ ContinuousMap.ext fun s ↦ by simp
      prop' := fun t x hx ↦ by
        obtain rfl := mem_singleton_iff.1 hx
        exact ContinuousMap.ext fun s ↦ by simp }

/-- **The reduced cone is contractible** relative to its basepoint. -/
theorem homotopicRel_id_const :
    (ContinuousMap.id (reducedMappingCone (Hom.id X)).carrier).HomotopicRel
      (.const _ (reducedMappingCone (Hom.id X)).basepoint)
      {(reducedMappingCone (Hom.id X)).basepoint} := by
  rw [← Hom.toContinuousMap_id]
  refine ⟨trackSpace.homotopyRel (coneTrack X) (k₀ := Hom.id _) (k₁ := ⟨.const _ _, rfl⟩)
    (fun z ↦ ?_) fun z ↦ ?_⟩
  · induction z using ind with
    | target y => simp [coneTrack]
    | cone p => simp [coneTrack, ← ContinuousMap.HomotopyWith.coe_toContinuousMap]
  · induction z using ind with
    | target y => simp [coneTrack]; rfl
    | cone p => simp [coneTrack, ← ContinuousMap.HomotopyWith.coe_toContinuousMap]; rfl

end TauCeti.BasedTopologicalSpace.reducedMappingCone
