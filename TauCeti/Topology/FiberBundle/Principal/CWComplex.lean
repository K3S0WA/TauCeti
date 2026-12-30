/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CWComplex.Classical.Lift
public import TauCeti.Topology.FiberBundle.Associated.EquivariantMap
public import Mathlib.Topology.Homotopy.Contractible
import TauCeti.Topology.Homotopy.Extension.Ball
import TauCeti.Topology.Homotopy.SerreFibration.CWComplex
import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle

/-!
# Extending equivariant maps over relative CW complexes

Let `Q` be a principal `G`-bundle over a relative CW complex `(X, A)`, and let `Z` be a space with a
continuous right action of `G`. If every map from the boundary sphere of a cell to `Z` is
null-homotopic, then every equivariant map to `Z` defined over `A` extends over `X`
(`TauCeti.PrincipalBundle.exists_equivariantMap_eqOn_of_relCWComplex`). In particular a
contractible `Z` receives an equivariant map from every principal `G`-bundle over a CW complex
(`TauCeti.PrincipalBundle.exists_equivariantMap_of_cwComplex`).

Equivariant maps to `Z` are sections of the associated bundle `Q ×_G Z`, which are constructed cell
by cell. The characteristic map of a cell lifts to `Q`, because closed balls are contractible, and
the sections over the cell then correspond to maps from the closed ball to `Z`. Working with
sections over the base avoids a cell structure on the total space of `Q`, whose topology need not be
the weak topology of its products of cells with `G`.

## References

* J. Milnor, *Construction of universal bundles, II*, Ann. of Math. (2) 63 (1956), 430–436, §3.
* T. tom Dieck, *Algebraic Topology*, EMS Textbooks in Mathematics, 2008, Section 14.4.
-/

public section

open Bundle Function Metric MulOpposite Set Topology unitInterval

namespace TauCeti.PrincipalBundle

/-- A map from a closed ball to the base of a fibre bundle lifts to the total space. -/
private theorem exists_lift_closedBall {X F : Type*} [TopologicalSpace X] [TopologicalSpace F]
    {E : X → Type*}
    [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
    [Nonempty F] {n : ℕ} (φ : C(closedBall (0 : Fin n → ℝ) 1, X)) :
    ∃ q : C(closedBall (0 : Fin n → ℝ) 1, TotalSpace F E), ∀ y, (q y).proj = φ y := by
  have hlift : HasHomotopyLiftingProperty (π F E) (closedBall (0 : Fin n → ℝ) 1) :=
    (cubeHomeomorphClosedBall (Fin n)).hasHomotopyLiftingProperty_iff.1
      (FiberBundle.hasHomotopyLiftingProperty_proj_cube F E (Fin n))
  have : ContractibleSpace (closedBall (0 : Fin n → ℝ) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨y₀, ⟨c⟩⟩ := id_nullhomotopic (closedBall (0 : Fin n → ℝ) 1)
  obtain ⟨z, hz⟩ := FiberBundle.surjective_proj F E (φ y₀)
  obtain ⟨L, hL, -⟩ := hlift (.const _ z) (φ.comp c.symm.toContinuousMap) fun y ↦ by
    simp [hz]
  exact ⟨⟨fun y ↦ L (1, y), by fun_prop⟩, fun y ↦ (congrFun hL (1, y)).trans (by simp)⟩

variable {G : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G]
  {X : Type*} [TopologicalSpace X] {Q : X → Type*}
  [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle G Q]
  [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]
  {Z : Type*} [TopologicalSpace Z] [MulAction Gᵐᵒᵖ Z] [ContinuousSMul Gᵐᵒᵖ Z]

attribute [local instance] AssociatedBundle.mulActionOfRight
  AssociatedBundle.continuousSMul_mulActionOfRight

/-- **Equivariant maps extend over a relative CW complex.** Let `Q` be a principal `G`-bundle over a
Hausdorff space `X` with the structure of a CW complex relative to `A`. Let `Z` be a space with a
continuous right action of `G` such that every map from the unit sphere of `Fin n → ℝ` to `Z` is
null-homotopic, for every `n` for which there are `n`-cells. Then an equivariant map to `Z` defined
on the part of the total space of `Q` over `A` extends to an equivariant map on the whole total
space. -/
theorem exists_equivariantMap_eqOn_of_relCWComplex [T2Space X] {A : Set X}
    [RelCWComplex (univ : Set X) A]
    (hZ : ∀ n, Nonempty (RelCWComplex.cell (univ : Set X) n) →
      ∀ g : C(sphere (0 : Fin n → ℝ) 1, Z), g.Nullhomotopic)
    {F₀ : TotalSpace G Q → Z} (hc : ContinuousOn F₀ (π G Q ⁻¹' A))
    (hF₀ : ∀ (g : G) (q : TotalSpace G Q), q.proj ∈ A → F₀ (op g • q) = op g • F₀ q) :
    ∃ F : C(TotalSpace G Q, Z), (∀ (g : G) (q : TotalSpace G Q), F (op g • q) = op g • F q) ∧
      EqOn F F₀ (π G Q ⁻¹' A) := by
  obtain ⟨s, hsc, hs⟩ := AssociatedBundle.exists_section_of_equivariantOn hc hF₀
  -- Over a cell choose a section of `Q`; then sections of the associated bundle are maps to `Z`.
  obtain ⟨S, hS, hSA⟩ := exists_lift_of_forall_closedBall (C := (univ : Set X)) (D := A)
    (p := π Z (AssociatedBundle G Q Z)) (fun n hn φ g hg ↦ by
      obtain ⟨q, hq⟩ := exists_lift_closedBall (F := G) (E := Q) φ
      let ι : C(sphere (0 : Fin n → ℝ) 1, closedBall (0 : Fin n → ℝ) 1) :=
        ⟨fun y ↦ ⟨y, sphere_subset_closedBall y.property⟩, by fun_prop⟩
      choose e he using fun y ↦ TotalSpace.exists_eq_mk ((hg y).trans (hq (ι y)).symm)
      choose v hv using fun y ↦ (AssociatedBundle.mk_bijective (F := Z) (q (ι y)).snd).2 (e y)
      have hvc : Continuous v := AssociatedBundle.continuous_of_mk_eq
        (q.continuous.comp ι.continuous) (g.continuous.congr he) hv
      obtain ⟨V, hV⟩ := (ContinuousMap.nullhomotopic_iff_exists_extension_closedBall
        (⟨v, hvc⟩ : C(sphere (0 : Fin n → ℝ) 1, Z))).1 (hZ n hn _)
      refine ⟨⟨fun y ↦ ⟨(q y).proj, .mk G (q y).snd (V y)⟩,
        q.continuous.totalSpaceMk_associatedBundleMk V.continuous⟩, hq, fun y ↦ ?_⟩
      refine (congrArg (TotalSpace.mk (q (ι y)).proj) ?_).trans (he y).symm
      exact (congrArg (AssociatedBundle.mk G (q (ι y)).snd) (hV y)).trans (hv y))
    ⟨Subtype.val, continuous_subtypeVal⟩ ⟨_, hsc⟩ fun _ ↦ rfl
  choose t ht using fun b ↦ TotalSpace.exists_eq_mk (hS ⟨b, mem_univ b⟩)
  obtain ⟨F, hF, hFt⟩ := AssociatedBundle.exists_equivariantMap_of_section t
    ((S.continuous.comp (continuous_id.subtype_mk mem_univ)).congr ht)
  refine ⟨F, hF, fun q hq ↦ (AssociatedBundle.mk_bijective (G := G) (F := Z) q.snd).1 ?_⟩
  exact (hFt q).trans <| (TotalSpace.mk_injective _ ((hSA ⟨_, hq⟩).symm.trans (ht _))).symm.trans
    (hs q hq).symm

/-- **Equivariant maps to a contractible space exist over a CW complex.** -/
theorem exists_equivariantMap_of_cwComplex [T2Space X] [CWComplex (univ : Set X)]
    [ContractibleSpace Z] :
    ∃ F : C(TotalSpace G Q, Z), ∀ (g : G) (q : TotalSpace G Q), F (op g • q) = op g • F q := by
  obtain ⟨z⟩ := (inferInstance : Nonempty Z)
  obtain ⟨F, hF, -⟩ := exists_equivariantMap_eqOn_of_relCWComplex (G := G) (Q := Q) (A := ∅)
    (fun _ _ g ↦ (id_nullhomotopic Z).comp_left g) (F₀ := fun _ ↦ z)
    continuousOn_const fun _ _ h ↦ h.elim
  exact ⟨F, hF⟩

end TauCeti.PrincipalBundle
