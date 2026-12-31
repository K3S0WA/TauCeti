/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Connected.PathConnected
public import TauCeti.Geometry.Manifold.Bordism.Group.Basic
import TauCeti.Geometry.Manifold.Boundary.OneDimensional
import TauCeti.Topology.PathComponent

/-!
# Unoriented bordism in dimension zero

A closed `0`-manifold is a finite discrete space, so the class of a cycle `s` of dimension zero is
the sum of the classes of its points, and the class of a point of `X` depends only on its path
component. The zeroth bordism group of `X` is the free `ℤ/2`-module on the path components of `X`.
The input is that a compact Hausdorff `1`-manifold has an even number of boundary points.

## Main definitions

* `TauCeti.BordismCycle.ofFinite`, `TauCeti.BordismCycle.point`: finite families of points, and a
  single point, as zero-dimensional cycles.
* `TauCeti.BordismGroup.point`: the class of a point.
* `TauCeti.BordismGroup.zeroEquiv`: the isomorphism of the zeroth bordism group of `X` with the
  free `ℤ/2`-module on the path components of `X`.
* `TauCeti.BordismGroup.zeroEquivZMod`: the zeroth bordism group of a path-connected space, for
  instance of a point, is `ℤ/2`.

## Main results

* `TauCeti.BordismGroup.mk_eq_sum_point`: a class is the sum of the classes of its points.
* `TauCeti.BordismGroup.zeroEquiv_point`: the class of `x` goes to the basis vector of its
  component.
* `TauCeti.BordismGroup.point_eq_point_iff`: two points have the same class exactly when a path
  joins them.
* `TauCeti.BordismGroup.mk_eq_zero_iff_even_card`: over a path-connected space, a zero-dimensional
  cycle bounds exactly when it has an even number of points.

## References

* P. E. Conner, E. E. Floyd, *Differentiable Periodic Maps*, Springer (1964), Chapter I, for the
  bordism groups of a space.
* J. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia (1965),
  Appendix, for the classification of `1`-manifolds, on which the parity of the number of boundary
  points rests.
-/

public section

noncomputable section

open Set Topology
open scoped Manifold ContDiff

universe u v w

namespace TauCeti

variable {X : Type v} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y]

namespace BordismCycle

/-- A zero-dimensional closed manifold is discrete. -/
instance (s : BordismCycle.{u} 0 X) : DiscreteTopology s.M :=
  ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) s.M

/-- A zero-dimensional closed manifold is finite. -/
instance (s : BordismCycle.{u} 0 X) : Finite s.M := finite_of_compact_of_discrete

/-- A finite family of points of `X`, as a zero-dimensional cycle. -/
@[expose] def ofFinite (ι : Type u) [Finite ι] (f : ι → X) : BordismCycle.{u} 0 X :=
  letI : TopologicalSpace ι := ⊥
  haveI : DiscreteTopology ι := ⟨rfl⟩
  letI := ChartedSpace.ofDiscreteTopology (M := ι) (H := EuclideanSpace ℝ (Fin 0))
  haveI : IsManifold (𝓡 0) ∞ ι := .of_discreteTopology _
  { M := ι, f, hf := continuous_of_discreteTopology }

/-- A point of `X`, as a zero-dimensional cycle. -/
@[expose] def point (x : X) : BordismCycle.{u} 0 X := ofFinite PUnit fun _ ↦ x

end BordismCycle

namespace BordismGroup

open BordismCycle

/-- Zero-dimensional cycles between which there is a bijection over `X` have the same class. -/
private theorem mk_eq_mk_of_equiv {s t : BordismCycle.{u} 0 X} (e : s.M ≃ t.M)
    (h : ∀ x, t.f (e x) = s.f x) : mk s = mk t :=
  mk_eq_mk_of_diffeomorph
    ⟨e, contMDiff_of_discreteTopology, contMDiff_of_discreteTopology⟩ h

/-- The class in `Ω₀(X)` of a point of `X`. -/
def point (x : X) : BordismGroup.{u} 0 X := mk (.point x)

/-- The class of a point goes to the class of its image. -/
@[simp]
theorem map_point (g : C(X, Y)) (x : X) : map g (point.{u} x) = point (g x) :=
  (map_mk _ _).trans (mk_eq_mk_of_equiv (.refl _) fun _ ↦ rfl)

/-- Points joined by a path have the same class. -/
theorem point_eq_of_joined {x y : X} (h : Joined x y) : point.{u} x = point y := by
  have h' := DFunLike.congr_fun (map_eq_of_homotopic.{u} (n := 0)
    (ContinuousMap.homotopic_const_iff (Y := Unit).2 h)) (point ())
  rwa [map_point, map_point] at h'

/-- The class of a zero-dimensional cycle is the sum of the classes of its points. -/
theorem mk_eq_sum_point (s : BordismCycle.{u} 0 X) [Fintype s.M] :
    mk s = ∑ x, point (s.f x) := by
  suffices H : ∀ (ι : Type u) [Finite ι] (f : ι → X),
      mk (ofFinite ι f) = ∑ᶠ i, point.{u} (f i) by
    rw [← finsum_eq_sum_of_fintype, ← H]
    exact mk_eq_mk_of_equiv (.refl _) fun _ ↦ rfl
  intro ι hι
  refine Finite.induction_empty_option (P := fun ι ↦ ∀ [Finite ι] (f : ι → X),
    mk (ofFinite ι f) = ∑ᶠ i, point.{u} (f i)) ?_ ?_ ?_ ι
  · intro α β e ih _ f
    have := Finite.of_equiv _ e.symm
    rw [← finsum_comp_equiv e]
    refine .trans ?_ (ih (f ∘ e))
    exact mk_eq_mk_of_equiv e.symm fun x ↦ congrArg f (e.apply_symm_apply x)
  · intro _ f
    rw [finsum_of_isEmpty]
    have : IsEmpty (ofFinite PEmpty f).M := inferInstanceAs (IsEmpty PEmpty)
    exact mk_eq_zero_of_isEmpty _
  · intro ι _ ih _ f
    rw [finsum_eq_sum_of_fintype, Fintype.sum_option, ← finsum_eq_sum_of_fintype, ← ih, add_comm,
      point, ← mk_sum]
    refine mk_eq_mk_of_equiv (s := ofFinite _ f) (Equiv.optionEquivSumPUnit ι) ?_
    rintro (_ | _) <;> rfl

/-- The number modulo two of points of a zero-dimensional cycle in each path component of `X`. -/
private def count (s : BordismCycle.{u} 0 X) : ZerothHomotopy X →₀ ZMod 2 :=
  ∑ᶠ x : s.M, .single (.mk (s.f x)) 1

/-- For a map `F : W → X` on a compact Hausdorff `1`-manifold, the preimage of every path component
of `X` contains an even number of boundary points of `W`. -/
theorem even_ncard_boundary_inter {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 1) W] [CompactSpace W] [T2Space W] (F : C(W, X))
    (c : ZerothHomotopy X) : Even ((𝓡∂ 1).boundary W ∩ {p | .mk (F p) = c}).ncard := by
  have hloc : IsLocallyConstant fun p ↦ ZerothHomotopy.mk (F p) := by
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 1) W
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun p ↦ ?_
    filter_upwards [(IsOpen.pathComponent p).mem_nhds (mem_pathComponent_self p)] with q hq
    exact ZerothHomotopy.mk_eq_mk_iff.2 (Joined.map hq F.continuous).symm
  let A : TopologicalSpace.Opens W := ⟨{p | .mk (F p) = c}, hloc.isOpen_fiber c⟩
  have : CompactSpace A := isCompact_iff_compactSpace.1 (hloc.isClosed_fiber c).isCompact
  have h := ModelWithCorners.even_ncard_boundary_euclideanHalfSpace_one (M := A)
  rw [ModelWithCorners.boundary_open, ← ncard_image_of_injective _ Subtype.val_injective] at h
  rwa [inter_comm, ← Subtype.image_preimage_coe]

private theorem count_eq_of_bordism {s t : BordismCycle.{u} 0 X} (B : Bordism s t) :
    count s = count t := by
  classical
  have := Fintype.ofFinite s.M
  have := Fintype.ofFinite t.M
  have := Fintype.ofEquiv _ B.boundaryDiffeomorph.toEquiv
  have h2 (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero a
  suffices h : count s + count t = 0 by
    rw [eq_neg_of_add_eq_zero_left h, neg_eq_iff_add_eq_zero]
    ext c
    exact h2 _
  have h : count s + count t =
      ∑ b : ↥((𝓡∂ (0 + 1)).boundary B.W), .single (.mk (B.F b)) 1 := by
    rw [count, count, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      ← B.boundaryDiffeomorph.toEquiv.sum_comp, Fintype.sum_sum_type]
    congr 1 <;> refine Fintype.sum_congr _ _ fun x ↦ ?_
    · exact congrArg (fun y ↦ Finsupp.single (ZerothHomotopy.mk y) (1 : ZMod 2)) (B.F_inl x).symm
    · exact congrArg (fun y ↦ Finsupp.single (ZerothHomotopy.mk y) (1 : ZMod 2)) (B.F_inr x).symm
  rw [h]
  ext c
  rw [sum_apply]
  simp only [Finsupp.single_apply, Finset.sum_boole, FunLike.coe_zero, Pi.zero_apply]
  rw [ZMod.natCast_eq_zero_iff_even]
  convert even_ncard_boundary_inter B.F c
  rw [← Subtype.image_preimage_coe, ncard_image_of_injective _ Subtype.val_injective,
    ← Set.ncard_coe_finset]
  congr 1
  ext
  simp [eq_comm]

private theorem count_sum (s t : BordismCycle.{u} 0 X) :
    count (s.sum t) = count s + count t := by
  have := Fintype.ofFinite s.M
  have := Fintype.ofFinite t.M
  let : Fintype (s.sum t).M := inferInstanceAs (Fintype (s.M ⊕ t.M))
  simp only [count, finsum_eq_sum_of_fintype]
  exact Fintype.sum_sum_type fun x : s.M ⊕ t.M ↦
    Finsupp.single (ZerothHomotopy.mk ((s.sum t).f x)) (1 : ZMod 2)

/-- The homomorphism that counts points modulo two in each path component. -/
private def countHom : BordismGroup.{u} 0 X →+ (ZerothHomotopy X →₀ ZMod 2) :=
  AddMonoidHom.mk' (lift count fun _ _ h ↦ (bordant_iff.1 h).elim count_eq_of_bordism)
    fun a b ↦ by
      induction a with | _ s
      induction b with | _ t
      rw [← mk_sum, lift_mk, lift_mk, lift_mk, count_sum]

/-- The homomorphism from the free `ℤ/2`-module on the path components, sending the basis vector of
the component of `x` to the class of `x`. -/
private def ofComponents : (ZerothHomotopy X →₀ ZMod 2) →+ BordismGroup.{u} 0 X :=
  Finsupp.liftAddHom fun c ↦ ZMod.lift 2 ⟨zmultiplesHom _
    (ZerothHomotopy.lift point (fun _ _ h ↦ point_eq_of_joined ⟨h⟩) c),
    by simp [two_zsmul]⟩

private theorem ofComponents_single (x : X) :
    ofComponents.{u} (.single (.mk x) 1) = point x := by
  rw [ofComponents, Finsupp.liftAddHom_apply_single]
  exact (ZMod.lift_coe 2 _ 1).trans (one_zsmul _)

private theorem countHom_point (x : X) : countHom (point.{u} x) = .single (.mk x) 1 :=
  (lift_mk _ _ _).trans (finsum_unique (α := PUnit.{u + 1}) _)

variable (X) in
/-- **The zeroth unoriented bordism group** of any space `X` is the free `ℤ/2`-module on the path
components of `X`. A cycle goes to the number modulo two of its points in each component. -/
def zeroEquiv : BordismGroup.{u} 0 X ≃+ (ZerothHomotopy X →₀ ZMod 2) :=
  countHom.toAddEquiv ofComponents
    (by
      ext a
      induction a with | _ s
      have := Fintype.ofFinite s.M
      simp [mk_eq_sum_point, countHom_point, ofComponents_single])
    (by
      refine Finsupp.addHom_ext fun c a ↦ ?_
      induction c with | _ x
      obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
      · simp
      · simp [ofComponents_single, countHom_point])

/-- The class of a point goes to the basis vector of its path component. -/
@[simp]
theorem zeroEquiv_point (x : X) : zeroEquiv X (point.{u} x) = .single (.mk x) 1 :=
  countHom_point x

/-- Two points have the same bordism class exactly when a path joins them. -/
theorem point_eq_point_iff {x y : X} : point.{u} x = point y ↔ Joined x y := by
  refine ⟨fun h ↦ ?_, point_eq_of_joined⟩
  have h := congrArg (zeroEquiv X) h
  rw [zeroEquiv_point, zeroEquiv_point] at h
  exact ZerothHomotopy.mk_eq_mk_iff.1 (Finsupp.single_left_injective one_ne_zero h)

/-- The class of a cycle goes to the sum of the basis vectors of the components of its
points. -/
theorem zeroEquiv_mk (s : BordismCycle.{u} 0 X) [Fintype s.M] :
    zeroEquiv X (mk s) = ∑ x, .single (.mk (s.f x)) 1 := by
  simp [mk_eq_sum_point]

variable (X) in
/-- The zeroth unoriented bordism group of a path-connected space, for instance of a point, is
`ℤ/2`, by the number of points modulo two. -/
def zeroEquivZMod [PathConnectedSpace X] : BordismGroup.{u} 0 X ≃+ ZMod 2 :=
  (zeroEquiv X).trans (Finsupp.uniqueAddEquiv (.mk (Classical.arbitrary X)))

/-- The isomorphism `zeroEquivZMod` counts points modulo two. -/
@[simp] theorem zeroEquivZMod_mk [PathConnectedSpace X] (s : BordismCycle.{u} 0 X) :
    zeroEquivZMod X (mk s) = Nat.card s.M := by
  have := Fintype.ofFinite s.M
  simp [zeroEquivZMod, zeroEquiv_mk,
    Subsingleton.elim _ (ZerothHomotopy.mk (Classical.arbitrary X))]

/-- Over a path-connected space, a zero-dimensional cycle bounds exactly when it has an even number
of points. -/
theorem mk_eq_zero_iff_even_card [PathConnectedSpace X] (s : BordismCycle.{u} 0 X) :
    mk s = 0 ↔ Even (Nat.card s.M) := by
  rw [← ZMod.natCast_eq_zero_iff_even, ← zeroEquivZMod_mk, EmbeddingLike.map_eq_zero_iff]

end BordismGroup

end TauCeti
