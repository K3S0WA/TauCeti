/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Boundary.FundamentalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Components
public import TauCeti.Geometry.Manifold.Bordism.Basic
public import TauCeti.Geometry.Manifold.Bordism.Group.Basic
public import TauCeti.Geometry.Manifold.Boundary.Collar.Existence

/-!
# Fundamental classes of unoriented bordism cycles

A closed `n`-manifold has a unique fundamental class with coefficients in a Dedekind-finite ring
whose only unit is `1`, such as `ZMod 2`. This file pushes that class forward along the reference
map of an absolute unoriented bordism cycle. The construction is natural in the target space,
additive on disjoint unions, and invariant under homeomorphisms over the target.

The connecting homomorphism of the long exact sequence proves that bordant cycles have the same
image in singular homology. A compact manifold with boundary has a unique relative fundamental
class whose boundary is the fundamental class of its boundary, and the next map in the exact
sequence kills that boundary class. In particular, the identity cycle of a nonempty closed
manifold is not null-bordant over itself.

## Main definitions and results

* `TauCeti.BordismCycle.fundamentalClass`: the pushforward of the unique fundamental class of a
  cycle's underlying closed manifold.
* `TauCeti.BordismCycle.fundamentalClass_map`, `fundamentalClass_sum`, `fundamentalClass_empty`,
  and `fundamentalClass_eq_of_homeomorph`: its computational and transport API.
* `TauCeti.Bordism.fundamentalClass_eq`: bordant cycles have equal fundamental classes.
* `TauCeti.BordismGroup.fundamentalClass`: the induced additive homomorphism on bordism classes,
  natural in the target space (WIP, not for submission).

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section 3.3,
  Theorem 3.26 and the long exact sequence of a pair.
* H. Miller, *Notes on Cobordism*, Chapter 1, Section 1: the witness-independence argument for
  the fundamental-class map on unoriented bordism.
-/

public section

noncomputable section

open CategoryTheory Module Set Topology AlgebraicTopology
open scoped Manifold ContDiff

universe w

namespace TauCeti

namespace BordismCycle

variable {n : ℕ} {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

@[instance_reducible] private def liftedChartedSpace (s : BordismCycle.{w} n X) :
    ChartedSpace (ULift.{w} (EuclideanSpace ℝ (Fin n))) s.M :=
  ChartedSpace.ofFinrankEq (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) s.M (by simp)

/-- The unique fundamental class of the closed manifold underlying a cycle, with coefficients in
a Dedekind-finite ring whose only unit is `1`. -/
def fundamentalClassOfManifold (K : Type w) [Ring K] [IsDedekindFiniteMonoid K] [Subsingleton Kˣ]
    (s : BordismCycle.{w} n X) :
    ((TopCat.toSSet.obj (TopCat.of s.M)).homology (ModuleCat.of K K) n : ModuleCat.{w} K) :=
  letI := liftedChartedSpace s
  (existsUnique_isFundamentalClass_of_subsingleton_units (M := s.M) K
    (E := ULift.{w} (EuclideanSpace ℝ (Fin n))) (by simp)).choose

/-- The manifold class used by `fundamentalClass` is fundamental. -/
theorem isFundamentalClass_fundamentalClass (K : Type w) [Ring K] [IsDedekindFiniteMonoid K]
    [Subsingleton Kˣ] (s : BordismCycle.{w} n X) :
    IsFundamentalClass (fundamentalClassOfManifold K s) := by
  let _ := liftedChartedSpace s
  exact (existsUnique_isFundamentalClass_of_subsingleton_units (M := s.M) K
    (E := ULift.{w} (EuclideanSpace ℝ (Fin n))) (by simp)).choose_spec.1

/-- The pushforward of the unique fundamental class of the closed manifold underlying a cycle,
with coefficients in a Dedekind-finite ring whose only unit is `1`. -/
def fundamentalClass (K : Type w) [Ring K] [IsDedekindFiniteMonoid K] [Subsingleton Kˣ]
    (s : BordismCycle.{w} n X) :
    (((singularHomologyFunctor (ModuleCat.{w} K) n).obj (ModuleCat.of K K)).obj (TopCat.of X)) :=
  (((singularHomologyFunctor (ModuleCat.{w} K) n).obj (ModuleCat.of K K)).map
    (TopCat.ofHom s.toContinuousMap)).hom (fundamentalClassOfManifold K s)

/-- The defining equation of `fundamentalClass`. -/
theorem fundamentalClass_def (K : Type w) [Ring K] [IsDedekindFiniteMonoid K] [Subsingleton Kˣ]
    (s : BordismCycle.{w} n X) : fundamentalClass K s =
      (((singularHomologyFunctor (ModuleCat.{w} K) n).obj (ModuleCat.of K K)).map
        (TopCat.ofHom s.toContinuousMap)).hom (fundamentalClassOfManifold K s) := (rfl)

/-- The fundamental class is natural in the target of a cycle. -/
@[simp] theorem fundamentalClass_map (K : Type w) [Ring K] [IsDedekindFiniteMonoid K]
    [Subsingleton Kˣ] (g : C(X, Y)) (s : BordismCycle.{w} n X) :
    fundamentalClass K (s.map g) =
      (((singularHomologyFunctor (ModuleCat.{w} K) n).obj (ModuleCat.of K K)).map
        (TopCat.ofHom g)).hom (fundamentalClass K s) := by
  have hmap : (s.map g).toContinuousMap = g.comp s.toContinuousMap := by
    ext x
    calc
      (s.map g).toContinuousMap x = (s.map g).f x := congrFun (coe_toContinuousMap _) _
      _ = g (s.f x) := by exact congrFun (map_f g s) x
      _ = g (s.toContinuousMap x) := congrArg g (congrFun (coe_toContinuousMap s) x).symm
      _ = (g.comp s.toContinuousMap) x := (ContinuousMap.comp_apply _ _ _).symm
  -- Rewrite the reference-map equality through the singular homology functor.
  erw [fundamentalClass_def, fundamentalClass_def, hmap, TopCat.ofHom_comp, Functor.map_comp]
  exact ModuleCat.comp_apply _ _ _

/-- The fundamental class of a disjoint union is the sum of the fundamental classes. -/
@[simp] theorem fundamentalClass_sum (K : Type w) [Ring K] [IsDedekindFiniteMonoid K]
    [Subsingleton Kˣ] (s t : BordismCycle.{w} n X) :
    fundamentalClass K (s.sum t) = fundamentalClass K s + fundamentalClass K t := by
  let _ := liftedChartedSpace s
  let _ := liftedChartedSpace t
  let _ := liftedChartedSpace (s.sum t)
  have hmap : (s.sum t).toContinuousMap =
      ⟨Sum.elim s.toContinuousMap t.toContinuousMap,
        s.toContinuousMap.continuous.sumElim t.toContinuousMap.continuous⟩ := by
    ext (x | x) <;> simp only [coe_toContinuousMap, sum_f, Sum.elim_inl, Sum.elim_inr] <;> rfl
  -- The general coproduct formula identifies the two cycle classes.
  erw [fundamentalClass_def, fundamentalClass_def, fundamentalClass_def, hmap]
  exact (isFundamentalClass_fundamentalClass K (s.sum t)
    |>.singularHomologyFunctor_map_sumElim_apply_eq_add
      (E := ULift.{w} (EuclideanSpace ℝ (Fin n))) (by simp)
      (isFundamentalClass_fundamentalClass K s) (isFundamentalClass_fundamentalClass K t)
      s.toContinuousMap t.toContinuousMap)

/-- The fundamental class of the empty cycle is zero. -/
@[simp] theorem fundamentalClass_empty (K : Type w) [Ring K] [IsDedekindFiniteMonoid K]
    [Subsingleton Kˣ] : fundamentalClass K (empty.{w} n X) = 0 := by
  have hz := isZero_singularHomology_of_isEmpty (ModuleCat.of K K)
    (TopCat.of (empty.{w} n X).M) n
  have hzero : fundamentalClassOfManifold K (empty.{w} n X) = 0 :=
    (ModuleCat.subsingleton_of_isZero hz).elim _ _
  rw [fundamentalClass_def, hzero]
  exact map_zero _

/-- Homeomorphic cycles over the same target have the same fundamental class. -/
theorem fundamentalClass_eq_of_homeomorph (K : Type w) [Ring K] [IsDedekindFiniteMonoid K]
    [Subsingleton Kˣ] {s t : BordismCycle.{w} n X} (e : s.M ≃ₜ t.M)
    (he : ∀ x, t.f (e x) = s.f x) : fundamentalClass K s = fundamentalClass K t := by
  let G := (singularHomologyFunctor (ModuleCat.{w} K) n).obj (ModuleCat.of K K)
  let _ := liftedChartedSpace t
  have hμ : (G.map (TopCat.ofHom e.toContinuousMap)).hom
      (fundamentalClassOfManifold K s) = fundamentalClassOfManifold K t :=
    ((isFundamentalClass_fundamentalClass K s).map_homeomorph e).eq_of_subsingleton_units
      (E := ULift.{w} (EuclideanSpace ℝ (Fin n))) (by simp)
      (isFundamentalClass_fundamentalClass K t)
  have hcomp : TopCat.ofHom e.toContinuousMap ≫ TopCat.ofHom t.toContinuousMap =
      TopCat.ofHom s.toContinuousMap := by
    ext x
    -- Unfold only categorical composition; reference maps use their public coercion lemmas.
    change t.toContinuousMap (e.toContinuousMap x) = s.toContinuousMap x
    simpa only [Homeomorph.coe_toContinuousMap, coe_toContinuousMap] using he x
  have h := congrArg (fun φ ↦ (G.map φ).hom (fundamentalClassOfManifold K s)) hcomp
  rw [G.map_comp] at h
  rw [fundamentalClass_def, fundamentalClass_def, ← hμ]
  exact h.symm

/-- A closed manifold as the identity bordism cycle over itself. Its carrier is exposed because
homology statements need it to be definitionally `M`. -/
@[expose] def refl (M : Type w) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡 n) M] : BordismCycle.{w} n M where
  toSingularManifold := { M := M, f := id, hf := continuous_id }

/-- The fundamental class of the identity cycle is the manifold's fundamental class. -/
@[simp] theorem fundamentalClass_refl (K : Type w) [Ring K] [IsDedekindFiniteMonoid K]
    [Subsingleton Kˣ] (M : Type w) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡 n) M] : fundamentalClass K (refl (n := n) M) =
      fundamentalClassOfManifold K (refl (n := n) M) := by
  have hid : (refl (n := n) M).toContinuousMap = ContinuousMap.id M := by
    ext x
    exact congrFun (coe_toContinuousMap _) _
  -- The identity continuous map acts trivially on singular homology.
  erw [fundamentalClass_def, hid,
    ← ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map]
  exact ContinuousMap.singularHomologyMap_id _

end BordismCycle

namespace Bordism

variable {n : ℕ} {X : Type w} [TopologicalSpace X] {s t : BordismCycle.{w} n X}

@[instance_reducible] private def liftedInteriorChartedSpace (B : Bordism s t) :
    ChartedSpace (ULift.{w} (EuclideanSpace ℝ (Fin (n + 1))))
      ((𝓡∂ (n + 1)).interior B.W) :=
  ChartedSpace.ofFinrankEq (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (n + 1))) _ (by simp)

@[instance_reducible] private def liftedBoundaryChartedSpace (B : Bordism s t) :
    ChartedSpace (ULift.{w} (EuclideanSpace ℝ (Fin n))) ((𝓡∂ (n + 1)).boundary B.W) :=
  ChartedSpace.ofFinrankEq (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) _ (by simp)

private theorem exists_isFundamentalClass_boundary (B : Bordism s t) (K : Type w) [Ring K]
    [IsDedekindFiniteMonoid K] [Subsingleton Kˣ] :
    ∃ γ : ((TopPair.ofSubset (X := TopCat.of B.W)
        (range (Subtype.val : (𝓡∂ (n + 1)).interior B.W → B.W))ᶜ).singularHomology
        (ModuleCat.of K K) (n + 1) : ModuleCat.{w} K),
      IsFundamentalClass ((TopPair.ofSubset (X := TopCat.of B.W)
        (range (Subtype.val : (𝓡∂ (n + 1)).interior B.W → B.W))ᶜ).singularHomologyδ
          (ModuleCat.of K K) (n + 1) n rfl γ) := by
  let c := Classical.choice (nonempty_smoothCollar (n := n) (M := B.W))
  let _ := liftedInteriorChartedSpace B
  let _ := liftedBoundaryChartedSpace B
  have hι := (𝓡∂ (n + 1)).isOpen_interior_of_finiteDimensional B.W |>.isOpenEmbedding_subtypeVal
  -- The manifold interior and boundary are complementary subsets.
  have hιf : range (Subtype.val : (𝓡∂ (n + 1)).interior B.W → B.W) =
      (range (Subtype.val : (𝓡∂ (n + 1)).boundary B.W → B.W))ᶜ := by
    rw [Subtype.range_coe, Subtype.range_coe, ModelWithCorners.compl_boundary]
  obtain ⟨γ, hγ, -⟩ := existsUnique_span_localHomologyRestriction_range_eq_top
    (n := n + 1) (E := ULift.{w} (EuclideanSpace ℝ (Fin (n + 1))))
    (by simp) hι hιf K c.isCollared
  have hboundary : (range (Subtype.val : (𝓡∂ (n + 1)).interior B.W → B.W))ᶜ =
      (𝓡∂ (n + 1)).boundary B.W := by
    rw [hιf, compl_compl, Subtype.range_coe]
  have hcoll : IsCollared (Subtype.val :
      ↥((range (Subtype.val : (𝓡∂ (n + 1)).interior B.W → B.W))ᶜ) → B.W) := by
    rw [hboundary]
    exact c.isCollared
  have hδ := isFundamentalClass_singularHomologyδ_of_forall_span_eq_top
    (ModuleCat.of K K) hcoll (fun p hp ↦ by
      obtain ⟨x, rfl⟩ := hp
      exact hγ x)
  exact ⟨γ, hδ⟩

private theorem boundarySet_eq (B : Bordism s t) :
    (range (Subtype.val : (𝓡∂ (n + 1)).interior B.W → B.W))ᶜ =
      (𝓡∂ (n + 1)).boundary B.W := by
  -- Rewrite the interior as the complement of the boundary, then simplify both complements.
  rw [show range (Subtype.val : (𝓡∂ (n + 1)).interior B.W → B.W) =
    (range (Subtype.val : (𝓡∂ (n + 1)).boundary B.W → B.W))ᶜ by
      rw [Subtype.range_coe, Subtype.range_coe, ModelWithCorners.compl_boundary],
    compl_compl, Subtype.range_coe]

private abbrev boundaryHomeomorph (B : Bordism s t) :
    s.M ⊕ t.M ≃ₜ ↥((range (Subtype.val : (𝓡∂ (n + 1)).interior B.W → B.W))ᶜ) :=
  B.boundaryDiffeomorph.toHomeomorph.trans (Homeomorph.setCongr (boundarySet_eq B)).symm

private theorem map_boundary_fundamentalClassOfManifold_eq_zero
    (B : Bordism s t) (K : Type w) [Ring K] [IsDedekindFiniteMonoid K] [Subsingleton Kˣ]
    (μst : ((TopCat.toSSet.obj (TopCat.of (s.M ⊕ t.M))).homology (ModuleCat.of K K) n :
      ModuleCat.{w} K))
    (hμst : μst = BordismCycle.fundamentalClassOfManifold K (s.sum t)) :
    (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom B.F)) (ModuleCat.of K K) n).hom
      ((SSet.homologyMap (TopCat.toSSet.map (TopPair.ofSubset (X := TopCat.of B.W)
    (range (Subtype.val : (𝓡∂ (n + 1)).interior B.W → B.W))ᶜ).map) (ModuleCat.of K K) n).hom
        ((SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (boundaryHomeomorph B).toContinuousMap))
          (ModuleCat.of K K) n).hom μst)) = 0 := by
  let _ : ChartedSpace (ULift.{w} (EuclideanSpace ℝ (Fin n)))
      ↥((range (Subtype.val : (𝓡∂ (n + 1)).interior B.W → B.W))ᶜ) :=
    (boundarySet_eq B) ▸ liftedBoundaryChartedSpace B
  -- Transport compactness to the complementary boundary subtype.
  let _ : CompactSpace ↥((range (Subtype.val : (𝓡∂ (n + 1)).interior B.W → B.W))ᶜ) :=
    (boundarySet_eq B) ▸ inferInstanceAs (CompactSpace ((𝓡∂ (n + 1)).boundary B.W))
  -- Hausdorffness is transported along the same set equality.
  let _ : T2Space ↥((range (Subtype.val : (𝓡∂ (n + 1)).interior B.W → B.W))ᶜ) :=
    (boundarySet_eq B) ▸ inferInstanceAs (T2Space ((𝓡∂ (n + 1)).boundary B.W))
  let _ := BordismCycle.liftedChartedSpace s
  let _ := BordismCycle.liftedChartedSpace t
  let _ := BordismCycle.liftedChartedSpace (s.sum t)
  obtain ⟨γ, hδ⟩ := B.exists_isFundamentalClass_boundary K
  have hclass : (SSet.homologyMap (TopCat.toSSet.map
      (TopCat.ofHom (boundaryHomeomorph B).toContinuousMap)) (ModuleCat.of K K) n).hom μst =
        (TopPair.ofSubset (X := TopCat.of B.W)
    (range (Subtype.val : (𝓡∂ (n + 1)).interior B.W → B.W))ᶜ).singularHomologyδ
      (ModuleCat.of K K) (n + 1) n rfl γ := by
    rw [← singularHomologyFunctor_obj_map_hom_apply]
    rw [hμst]
    exact ((BordismCycle.isFundamentalClass_fundamentalClass K (s.sum t)).map_homeomorph
      (boundaryHomeomorph B)).eq_of_subsingleton_units
        (E := ULift.{w} (EuclideanSpace ℝ (Fin n))) (by simp) hδ
  have hzero : (SSet.homologyMap (TopCat.toSSet.map (TopPair.ofSubset (X := TopCat.of B.W)
    (range (Subtype.val : (𝓡∂ (n + 1)).interior B.W → B.W))ᶜ).map) (ModuleCat.of K K) n).hom
      ((TopPair.ofSubset (X := TopCat.of B.W)
    (range (Subtype.val : (𝓡∂ (n + 1)).interior B.W → B.W))ᶜ).singularHomologyδ
      (ModuleCat.of K K) (n + 1) n rfl γ) = 0 := by
    have h := ConcreteCategory.congr_hom
      ((TopPair.ofSubset (X := TopCat.of B.W)
    (range (Subtype.val : (𝓡∂ (n + 1)).interior B.W → B.W))ᶜ).singularHomologyδ_comp
      (ModuleCat.of K K) (n + 1) n rfl) γ
    exact (ModuleCat.comp_apply _ _ _).symm.trans h
  rw [← hclass] at hzero
  -- Apply the reference map to the zero image of the boundary class.
  exact (congrArg
    (fun z ↦ (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom B.F))
      (ModuleCat.of K K) n).hom z) hzero).trans (map_zero _)

private theorem boundary_comp (B : Bordism s t) :
    TopCat.ofHom (boundaryHomeomorph B).toContinuousMap ≫
      (TopPair.ofSubset (X := TopCat.of B.W)
        (range (Subtype.val : (𝓡∂ (n + 1)).interior B.W → B.W))ᶜ).map ≫
      TopCat.ofHom B.F = TopCat.ofHom
        ⟨Sum.elim s.toContinuousMap t.toContinuousMap,
          s.toContinuousMap.continuous.sumElim t.toContinuousMap.continuous⟩ := by
  ext (x | x)
  · simp only [boundaryHomeomorph, Homeomorph.trans_apply, Homeomorph.setCongr,
      ConcreteCategory.comp_apply, TopPair.ofSubset_map, TopCat.hom_ofHom,
      ContinuousMap.subtypeVal, ContinuousMap.coe_mk, Homeomorph.coe_toContinuousMap,
      Diffeomorph.coe_toHomeomorph, BordismCycle.coe_toContinuousMap, Sum.elim_inl]
    exact (congrArg B.F (congrArg Subtype.val
      (Set.equivOfEq_symm_apply (boundarySet_eq B) (B.boundaryDiffeomorph (.inl x))))).trans
      (B.F_inl x)
  · simp only [boundaryHomeomorph, Homeomorph.trans_apply, Homeomorph.setCongr,
      ConcreteCategory.comp_apply, TopPair.ofSubset_map, TopCat.hom_ofHom,
      ContinuousMap.subtypeVal, ContinuousMap.coe_mk, Homeomorph.coe_toContinuousMap,
      Diffeomorph.coe_toHomeomorph, BordismCycle.coe_toContinuousMap, Sum.elim_inr]
    exact (congrArg B.F (congrArg Subtype.val
      (Set.equivOfEq_symm_apply (boundarySet_eq B) (B.boundaryDiffeomorph (.inr x))))).trans
      (B.F_inr x)

private theorem boundary_transport (B : Bordism s t) (K : Type w) [Ring K]
    (μst : ((TopCat.toSSet.obj (TopCat.of (s.M ⊕ t.M))).homology (ModuleCat.of K K) n :
      ModuleCat.{w} K)) :
    (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom
      ⟨Sum.elim s.toContinuousMap t.toContinuousMap,
        s.toContinuousMap.continuous.sumElim t.toContinuousMap.continuous⟩))
      (ModuleCat.of K K) n).hom μst =
      (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom B.F)) (ModuleCat.of K K) n).hom
        ((SSet.homologyMap (TopCat.toSSet.map (TopPair.ofSubset (X := TopCat.of B.W)
          (range (Subtype.val : (𝓡∂ (n + 1)).interior B.W → B.W))ᶜ).map)
          (ModuleCat.of K K) n).hom
        ((SSet.homologyMap (TopCat.toSSet.map
          (TopCat.ofHom (boundaryHomeomorph B).toContinuousMap)) (ModuleCat.of K K) n).hom
          μst)) := by
  have hcomp := B.boundary_comp
  have h := congrArg (fun φ ↦ (SSet.homologyMap (TopCat.toSSet.map φ)
    (ModuleCat.of K K) n).hom μst) hcomp
  rw [TopCat.toSSet.map_comp, TopCat.toSSet.map_comp,
    SSet.homologyMap_comp, SSet.homologyMap_comp,
    ModuleCat.comp_apply, ModuleCat.comp_apply] at h
  exact h.symm

private theorem fundamentalClass_add_eq_zero (B : Bordism s t) (K : Type w) [Ring K]
    [IsDedekindFiniteMonoid K] [Subsingleton Kˣ] :
    BordismCycle.fundamentalClass K s + BordismCycle.fundamentalClass K t = 0 := by
  let μst : ((TopCat.toSSet.obj (TopCat.of (s.M ⊕ t.M))).homology (ModuleCat.of K K) n :
    ModuleCat.{w} K) := BordismCycle.fundamentalClassOfManifold K (s.sum t)
  let _ := BordismCycle.liftedChartedSpace s
  let _ := BordismCycle.liftedChartedSpace t
  let _ := BordismCycle.liftedChartedSpace (s.sum t)
  -- `μst` is definitionally the manifold class of the disjoint union.
  have hzeroF := B.map_boundary_fundamentalClassOfManifold_eq_zero K μst rfl
  have hadd := (BordismCycle.isFundamentalClass_fundamentalClass K (s.sum t)
    |>.singularHomologyFunctor_map_sumElim_apply_eq_add
      (E := ULift.{w} (EuclideanSpace ℝ (Fin n))) (by simp)
      (BordismCycle.isFundamentalClass_fundamentalClass K s)
      (BordismCycle.isFundamentalClass_fundamentalClass K t)
      s.toContinuousMap t.toContinuousMap)
  have htransport := B.boundary_transport K μst
  rw [singularHomologyFunctor_obj_map_hom_apply] at hadd
  exact hadd.symm.trans (htransport.trans hzeroF)

/-- Bordant cycles have the same fundamental class in every coefficient ring whose only unit is
`1`. -/
theorem fundamentalClass_eq (B : Bordism s t) (K : Type w) [Ring K] [IsDedekindFiniteMonoid K]
    [Subsingleton Kˣ] : BordismCycle.fundamentalClass K s = BordismCycle.fundamentalClass K t := by
  have hsum := B.fundamentalClass_add_eq_zero K
  have hneg : -BordismCycle.fundamentalClass K t = BordismCycle.fundamentalClass K t := by
    have h1 : (-1 : K) = 1 := congrArg Units.val (Subsingleton.elim (-1 : Kˣ) 1)
    rw [← neg_one_smul K (BordismCycle.fundamentalClass K t), h1, one_smul]
  exact (eq_neg_of_add_eq_zero_left hsum).trans hneg

end Bordism

/-! ### The induced homomorphism on bordism groups (WIP, not for submission) -/

namespace BordismGroup

variable {n : ℕ} {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

/-- The fundamental-class homomorphism from unoriented bordism to singular homology. -/
def fundamentalClass (K : Type w) [Ring K] [IsDedekindFiniteMonoid K] [Subsingleton Kˣ] :
    BordismGroup.{w} n X →+
      (((singularHomologyFunctor (ModuleCat.{w} K) n).obj (ModuleCat.of K K)).obj
        (TopCat.of X)) where
  toFun := lift (BordismCycle.fundamentalClass K) fun _ _ h ↦
    h.elim fun B ↦ B.fundamentalClass_eq K
  map_zero' := by
    change BordismCycle.fundamentalClass K (BordismCycle.empty n X) = 0
    exact BordismCycle.fundamentalClass_empty K
  map_add' a b := by
    induction a with | _ s
    induction b with | _ t
    change BordismCycle.fundamentalClass K (s.sum t) =
      BordismCycle.fundamentalClass K s + BordismCycle.fundamentalClass K t
    exact BordismCycle.fundamentalClass_sum K s t

/-- The fundamental-class homomorphism on the class of a cycle. -/
@[simp] theorem fundamentalClass_mk (K : Type w) [Ring K] [IsDedekindFiniteMonoid K]
    [Subsingleton Kˣ] (s : BordismCycle.{w} n X) :
    fundamentalClass K (mk s) = BordismCycle.fundamentalClass K s :=
  lift_mk _ _ _

/-- The fundamental-class homomorphism is natural in the target space. -/
@[simp] theorem fundamentalClass_map (K : Type w) [Ring K] [IsDedekindFiniteMonoid K]
    [Subsingleton Kˣ] (g : C(X, Y)) (a : BordismGroup.{w} n X) :
    fundamentalClass K (map g a) =
      (((singularHomologyFunctor (ModuleCat.{w} K) n).obj (ModuleCat.of K K)).map
        (TopCat.ofHom g)).hom (fundamentalClass K a) := by
  induction a with | _ s
  rw [map_mk, fundamentalClass_mk, fundamentalClass_mk, BordismCycle.fundamentalClass_map]

end BordismGroup

/-- The identity cycle of a nonempty closed manifold is not null-bordant over itself with mod-2
coefficients. -/
theorem not_nonempty_bordism_refl_empty (M : Type w) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡 n) M] [Nonempty M] :
    ¬ Nonempty (Bordism (BordismCycle.refl (n := n) M) (BordismCycle.empty n M)) := by
  let K := ULift.{w} (ZMod 2)
  have : Subsingleton Kˣ :=
    (Units.mapEquiv (ULift.ringEquiv (R := ZMod 2)).toMulEquiv).toEquiv.subsingleton
  rintro ⟨B⟩
  have h := B.fundamentalClass_eq K
  rw [BordismCycle.fundamentalClass_refl, BordismCycle.fundamentalClass_empty] at h
  let _ : ChartedSpace (ULift.{w} (EuclideanSpace ℝ (Fin n))) M :=
    ChartedSpace.ofFinrankEq (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) M (by simp)
  have hz : IsFundamentalClass (0 : ((TopCat.toSSet.obj (TopCat.of M)).homology
      (ModuleCat.of K K) n : ModuleCat.{w} K)) :=
    h ▸ BordismCycle.isFundamentalClass_fundamentalClass K (BordismCycle.refl M)
  exact not_isFundamentalClass_zero (M := M) (n := n)
    (E := ULift.{w} (EuclideanSpace ℝ (Fin n))) (by simp) (ModuleCat.of K K) hz

end TauCeti
