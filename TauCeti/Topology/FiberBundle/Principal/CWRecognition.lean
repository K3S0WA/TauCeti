/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Principal.CWComplex
public import Mathlib.Topology.Homotopy.HomotopyGroup
import TauCeti.Topology.CWComplex.Classical.Disk
import TauCeti.Topology.Homotopy.Extension.Ball
import TauCeti.Topology.MappingSpace.Sphere.Nullhomotopic

/-!
# Recognition of universal bundles over CW complexes

Let `Z` be a nonempty space with a continuous right action of a topological group `G`, such as the
total space of a principal `G`-bundle. Every equivariant map to `Z` from a principal `G`-bundle over
a relative CW complex `(X, A)`, given over `A`, extends over `X` if and only if `Z` is path
connected with trivial homotopy groups
(`TauCeti.PrincipalBundle.forall_subsingleton_homotopyGroup_iff_forall_exists_equivariantMap`).
The condition on `Z` says that every map from a sphere to `Z` is null-homotopic
(`TauCeti.forall_nullhomotopic_sphere_iff`).

One direction is the extension over cells of
`TauCeti.PrincipalBundle.exists_equivariantMap_eqOn_of_relCWComplex`. For the other it suffices to
test trivial bundles over disks relative to their boundary spheres: an equivariant map from the
trivial bundle is a map from its base.

## References

* T. tom Dieck, *Algebraic Topology*, EMS Textbooks in Mathematics, 2008, Section 14.4.
-/

public section

open Bundle Function Metric MulOpposite Set Topology

universe u v

namespace TauCeti.PrincipalBundle

variable {G : Type u} [Group G] [TopologicalSpace G] [ContinuousInv G]
  {Z : Type*} [TopologicalSpace Z] [MulAction Gᵐᵒᵖ Z] [ContinuousSMul Gᵐᵒᵖ Z]

omit [ContinuousInv G] in
/-- If equivariant maps from the trivial principal bundle over `X` to `Z` extend from `A` to `X`,
then so do maps from the base to `Z`. -/
private theorem exists_eqOn_of_trivial {X : Type*} [TopologicalSpace X] {A : Set X}
    (h : ∀ F₀ : TotalSpace G (Trivial X G) → Z, ContinuousOn F₀ (π G (Trivial X G) ⁻¹' A) →
      (∀ (g : G) (q : TotalSpace G (Trivial X G)), q.proj ∈ A → F₀ (op g • q) = op g • F₀ q) →
        ∃ F : C(TotalSpace G (Trivial X G), Z), EqOn F F₀ (π G (Trivial X G) ⁻¹' A))
    {f : X → Z} (hf : ContinuousOn f A) : ∃ F : C(X, Z), EqOn F f A := by
  let Φ := Trivial.homeomorphProd X G
  obtain ⟨F, hF⟩ := h (fun q ↦ op (Φ q).2 • f (Φ q).1)
    ((continuous_op.comp (continuous_snd.comp Φ.continuous)).continuousOn.smul
      (hf.comp (continuous_fst.comp Φ.continuous).continuousOn fun _ hq ↦ hq))
    fun g q _ ↦ mul_smul (op g) (op (Φ q).2) (f (Φ q).1)
  exact ⟨⟨fun x ↦ F (Φ.symm (x, 1)), by fun_prop⟩, fun x hx ↦
    (hF (x := Φ.symm (x, 1)) hx).trans (one_smul Gᵐᵒᵖ (f x))⟩

/-- **Recognition of universal bundles over CW complexes.** Let `Z` be a nonempty space with a
continuous right action of `G`. Then `Z` is path connected with all homotopy groups trivial if and
only if equivariant maps to `Z` have the relative extension property over CW complexes: for every
principal `G`-bundle `Q` over a Hausdorff space `X` with the structure of a CW complex relative to
`A`, every equivariant map to `Z` defined on the part of `Q` over `A` extends to `Q`. -/
theorem forall_subsingleton_homotopyGroup_iff_forall_exists_equivariantMap [Nonempty Z] :
    (PathConnectedSpace Z ∧ ∀ (k : ℕ) (z : Z), Subsingleton (HomotopyGroup (Fin k) Z z)) ↔
      ∀ (X : Type v) [TopologicalSpace X] [T2Space X] (A : Set X) [RelCWComplex (univ : Set X) A]
        (Q : X → Type u) [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)]
        [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]
        (F₀ : TotalSpace G Q → Z), ContinuousOn F₀ (π G Q ⁻¹' A) →
        (∀ (g : G) (q : TotalSpace G Q), q.proj ∈ A → F₀ (op g • q) = op g • F₀ q) →
        ∃ F : C(TotalSpace G Q, Z),
          (∀ (g : G) (q : TotalSpace G Q), F (op g • q) = op g • F q) ∧
            EqOn F F₀ (π G Q ⁻¹' A) := by
  rw [← forall_nullhomotopic_sphere_iff]
  refine ⟨fun h X _ _ A _ Q _ _ _ _ _ F₀ hc hF₀ ↦
    exists_equivariantMap_eqOn_of_relCWComplex (fun n _ ↦ h n) hc hF₀, fun h n g ↦ ?_⟩
  classical
  let _ := diskRelCWComplex.{v} n
  let e := diskHomeomorphClosedBall.{v} n
  have he (y : TopCat.disk.{v} n) :
      y ∈ range (TopCat.diskBoundaryInclusion.{v} n) ↔ (e y : Fin n → ℝ) ∈ sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm, norm_diskHomeomorphClosedBall_eq_one_iff]
  -- Extend `g` over the disk by equivariant maps on the trivial bundle.
  let g' (y : TopCat.disk.{v} n) : Z :=
    if hy : (e y : Fin n → ℝ) ∈ sphere 0 1 then g ⟨e y, hy⟩ else Classical.arbitrary Z
  have hg'g {y : TopCat.disk.{v} n} (hy : (e y : Fin n → ℝ) ∈ sphere 0 1) :
      g' y = g ⟨e y, hy⟩ := dite_eq_left hy
  have hg' : ContinuousOn g' (range (TopCat.diskBoundaryInclusion.{v} n)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun y : range (TopCat.diskBoundaryInclusion.{v} n) ↦
        g ⟨e y, (he y).1 y.property⟩ := by fun_prop
    exact hc.congr fun y ↦ (hg'g ((he y).1 y.property)).symm
  obtain ⟨K, hK⟩ := exists_eqOn_of_trivial (G := G)
    (fun F₀ hc hF₀ ↦ (h _ _ _ F₀ hc hF₀).imp fun _ hF ↦ hF.2) hg'
  refine (ContinuousMap.nullhomotopic_iff_exists_extension_closedBall g).2
    ⟨K.comp ⟨e.symm, e.symm.continuous⟩, fun y ↦ ?_⟩
  have hy : (e (e.symm ⟨y, sphere_subset_closedBall y.property⟩) : Fin n → ℝ) ∈ sphere 0 1 := by
    simp
  refine (hK ((he _).2 hy)).trans ((hg'g hy).trans (congrArg g (Subtype.ext ?_)))
  simp

end TauCeti.PrincipalBundle
