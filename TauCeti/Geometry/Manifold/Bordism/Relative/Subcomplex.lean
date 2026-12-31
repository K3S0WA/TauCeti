/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Bordism.Relative.Excision
public import TauCeti.Topology.CWComplex.Classical.Subcomplex
import TauCeti.Geometry.Manifold.Bordism.Relative.Isomorphism
import TauCeti.Topology.CWComplex.Classical.RadialNeighborhood
import TauCeti.Topology.Homotopy.DeformationRetract

/-!
# Excision in unoriented bordism for two subcomplexes

Let a Hausdorff CW complex `X` be the union of two subcomplexes `A` and `B`. The inclusion of `B`
induces an isomorphism from the unoriented bordism groups of `(B, A ∩ B)` to those of `(X, A)`. The
interiors of `A` and `B` need not cover `X`, so this is not a case of
`TauCeti.RelBordismGroup.mapSubtype_bijective`. It follows from it for the radial neighbourhoods of
`A` and `B`, which are open and have `A`, `B` and `A ∩ B` as deformation retracts.

## Main results

* `TauCeti.RelBordismGroup.mapSubtype_bijective_of_subcomplexes`: excision for two subcomplexes.

## References

* A. Hatcher, *Algebraic Topology*, Chapter 2, for the same statement in singular
  homology.
* P. E. Conner, E. E. Floyd, *Differentiable Periodic Maps*, Springer (1964), Chapter I,
  (5.7), p. 13, for excision in oriented bordism.
-/

public section

open Function Set Topology Topology.RelCWComplex

universe u v

namespace TauCeti

variable {n : ℕ} {X : Type v} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

/-- The inclusion of a subcomplex in its radial neighbourhood is a homotopy equivalence. The two
sets are variables, so that the statement applies to intersections. -/
private theorem exists_homotopyEquiv_radialNeighborhood (D : CWComplex.Subcomplex (univ : Set X))
    {S T : Set X} (hS : (D : Set X) = S) (hT : D.radialNeighborhood = T) (h : S ⊆ T) :
    ∃ e : ContinuousMap.HomotopyEquiv S T, e.toFun = .inclusion h := by
  subst hS hT
  exact ⟨ContinuousMap.HomotopyEquiv.ofDeformationRetraction
    (.inclusion D.subset_radialNeighborhood) D.radialNeighborhoodRetraction
    (Subcomplex.radialNeighborhoodRetraction_inclusion D)
    (ContinuousMap.HomotopicRel.homotopic ⟨D.radialNeighborhoodDeformation.symm⟩),
    ContinuousMap.HomotopyEquiv.ofDeformationRetraction_toFun ..⟩

/-- The part of `T` in the subspace `S` is homeomorphic to `S ∩ T`. -/
private def preimageHomeomorph (S T : Set X) : (Subtype.val ⁻¹' T : Set S) ≃ₜ (S ∩ T : Set X) where
  toFun x := ⟨x.val.val, x.val.property, x.property⟩
  invFun x := ⟨⟨x.val, x.property.1⟩, x.property.2⟩

/-- **Excision for two subcomplexes.** If a Hausdorff CW complex `X` is the union of subcomplexes
`A` and `B`, then the homomorphism from the bordism group of `(B, A ∩ B)` to that of `(X, A)` is
bijective. -/
theorem RelBordismGroup.mapSubtype_bijective_of_subcomplexes
    {A B : CWComplex.Subcomplex (univ : Set X)} (h : (A : Set X) ∪ B = univ) :
    Bijective (mapSubtype.{u} (n := n) (B : Set X) (A : Set X)) := by
  let A' : Set X := A.radialNeighborhood
  let B' : Set X := B.radialNeighborhood
  have hA : (A : Set X) ⊆ A' := A.subset_radialNeighborhood
  have hB : (B : Set X) ⊆ B' := B.subset_radialNeighborhood
  have hcov : interior A' ∪ interior B' = univ := by
    rw [(A.isOpen_radialNeighborhood isOpen_univ).interior_eq,
      (B.isOpen_radialNeighborhood isOpen_univ).interior_eq]
    exact univ_subset_iff.1 (h.symm.subset.trans (union_subset_union hA hB))
  obtain ⟨eA, heA⟩ := exists_homotopyEquiv_radialNeighborhood A rfl rfl hA
  obtain ⟨eB, heB⟩ := exists_homotopyEquiv_radialNeighborhood B rfl rfl hB
  obtain ⟨eI, heI⟩ := exists_homotopyEquiv_radialNeighborhood (B ⊓ A) (Subcomplex.coe_inf _ _)
    (Subcomplex.radialNeighborhood_inf _ _) (inter_subset_inter hB hA)
  -- thicken `(X, A)` to `(X, A')`, and `(B, A ∩ B)` to `(B', A' ∩ B')`
  have h₁ := map_bijective_of_homotopyEquiv.{u} (n := n) (.refl X) eA fun a ↦
    congrArg Subtype.val (DFunLike.congr_fun heA a)
  let eI' := ((preimageHomeomorph (B : Set X) A).toHomotopyEquiv.trans eI).trans
    (preimageHomeomorph B' A').symm.toHomotopyEquiv
  have h₂ := map_bijective_of_homotopyEquiv.{u} (n := n) (A := Subtype.val ⁻¹' (A : Set X))
    (B := Subtype.val ⁻¹' A') eB eI' fun a ↦ Subtype.ext <|
      (congrArg Subtype.val (DFunLike.congr_fun heI _)).trans
        (congrArg Subtype.val (DFunLike.congr_fun heB a.val)).symm
  refine (Bijective.of_comp_iff' h₁ _).1 ?_
  convert (mapSubtype_bijective.{u} (n := n) hcov).comp h₂ using 1
  ext a
  refine (mapSubtype_map (.id X) hB hA a).symm.trans (congrArg _ ?_)
  congr 2
  exact heB.symm

end TauCeti
