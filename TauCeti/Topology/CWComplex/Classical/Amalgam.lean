/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CWComplex.Classical.Pushout
public import TauCeti.Topology.CWComplex.Classical.Subcomplex
import TauCeti.Topology.CWComplex.Classical.Map

/-!
# Gluing two CW complexes along a common subcomplex

Let `A` be a subcomplex of a CW complex `M`, and `g : A → N` a cellular map to a CW complex. The
pushout of `M ← A → N` is a CW complex (`CategoryTheory.IsPushout.cwComplexOfSubcomplex`): this is
`CategoryTheory.IsPushout.cwComplexOfMapsToSkeletonLT` for `M` as a CW complex relative to `A`. Its
cells are those of `N` and those of `M` not in `A`
(`CategoryTheory.IsPushout.cwComplexOfSubcomplexCellEquiv`).

The image of `N` is a subcomplex
(`CategoryTheory.IsPushout.exists_subcomplex_coe_eq_range_inr`). If the image of `g` is a
subcomplex of `N`, the image of `M` is a subcomplex as well
(`CategoryTheory.IsPushout.exists_subcomplex_coe_eq_range_inl`). When `g` is moreover a closed
embedding, the pushout is the union of `M` and `N`, glued along a common subcomplex. In this way
the double mapping cylinder of two maps is a union of two mapping cylinders.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Chapter 0, for attaching one CW complex to another along a subcomplex.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Metric Set Topology Topology.RelCWComplex

namespace CategoryTheory.IsPushout

open TauCeti

variable {M N : Type u} [TopologicalSpace M] [T2Space M] [CWComplex (univ : Set M)]
  [TopologicalSpace N] {A : CWComplex.Subcomplex (univ : Set M)}
  {g : TopCat.of (A : Set M) ⟶ TopCat.of N} {P : TopCat.{u}} {p : TopCat.of M ⟶ P}
  {q : TopCat.of N ⟶ P}
  (h : IsPushout (TopCat.ofHom (ContinuousMap.subtypeVal (A : Set M))) g p q)

include h in
/-- The square of `h`, with the inclusion of `A` read as the inclusion of the base of the CW complex
`M` relative to `A`. -/
private theorem subcomplex_relCWBaseInclusion :
    IsPushout (@relCWBaseInclusion M _ univ A A.relCWComplex) g
      ((TopCat.isoOfHomeo (Homeomorph.Set.univ M)).hom ≫ p) q :=
  h.of_iso' (Iso.refl _) (TopCat.isoOfHomeo (Homeomorph.Set.univ M)) (Iso.refl _) (Iso.refl _)
    (by ext; rfl) (by ext; rfl) (by ext; rfl) (by ext; rfl)

include h in
/-- A space obtained by gluing a Hausdorff CW complex to a Hausdorff space along a subcomplex is
Hausdorff. -/
theorem t2Space_of_subcomplex [T2Space N] : T2Space P :=
  have : T2Space (TopCat.of N) := ‹_›
  @IsPushout.t2Space _ _ _ _ _ A.relCWComplex _ _ _ _ _ h.subcomplex_relCWBaseInclusion _

variable [T2Space N] [CWComplex (univ : Set N)]
  (hg : ∀ (n : ℕ) (x : A), x.val ∈ skeletonLT (univ : Set M) n →
    g x ∈ skeletonLT (univ : Set N) n)

include hg in
private theorem attachingMap_mem_skeletonLT (n : ℕ) (c : @cell _ _ _ _ A.relCWComplex n)
    (x : (A : Set M)) (hx : x.val ∈ @cellFrontier _ _ _ _ A.relCWComplex n c) :
    g x ∈ (skeletonLT (univ : Set N) n : Set N) := by
  rw [RelCWComplex.Subcomplex.cellFrontier_relCWComplex] at hx
  exact hg n x (cellFrontier_subset_skeletonLT n _ hx)

/-- **Gluing a CW complex to another along a subcomplex.** Let `A` be a subcomplex of the CW complex
`M`, and let `g : A → N` be a cellular map to a CW complex. Then the pushout of the inclusion
`A → M` along `g` is a CW complex, whose cells are those of `N` and those of `M` not in `A`
(`CategoryTheory.IsPushout.cwComplexOfSubcomplexCellEquiv`). -/
@[instance_reducible]
def cwComplexOfSubcomplex : CWComplex (univ : Set P) :=
  @cwComplexOfMapsToSkeletonLT _ _ _ _ _ A.relCWComplex _ _ _ _ _ _ _
    h.subcomplex_relCWBaseInclusion _ (attachingMap_mem_skeletonLT hg)

/-- The `n`-cells of a pushout of the inclusion of a subcomplex `A` of `M` along a cellular map to
`N` are the `n`-cells of `N` and the `n`-cells of `M` not in `A`. -/
def cwComplexOfSubcomplexCellEquiv (n : ℕ) :
    letI := h.cwComplexOfSubcomplex hg
    cell (univ : Set P) n ≃ cell (univ : Set N) n ⊕ ↥(A.I n)ᶜ :=
  (@cwComplexOfMapsToSkeletonLTCellEquiv _ _ _ _ _ A.relCWComplex _ _ _ _ _ _ _
    h.subcomplex_relCWBaseInclusion _ (attachingMap_mem_skeletonLT hg) n).trans
      (Equiv.sumCongr (.refl _) (A.relCWComplexCellEquiv n))

/-- The characteristic map of a cell of `N`, as a cell of the pushout, is followed by `q`. -/
@[simp]
theorem cwComplexOfSubcomplex_map_inl {n : ℕ} (c : cell (univ : Set N) n) (x : Fin n → ℝ) :
    letI := h.cwComplexOfSubcomplex hg
    RelCWComplex.map n ((h.cwComplexOfSubcomplexCellEquiv hg n).symm (.inl c)) x =
      q (RelCWComplex.map n c x) :=
  @cwComplexOfMapsToSkeletonLT_map_inl _ _ _ _ _ A.relCWComplex _ _ _ _ _ _ _
    h.subcomplex_relCWBaseInclusion _ (attachingMap_mem_skeletonLT hg) n c x

/-- The characteristic map of a cell of `M` not in `A`, as a cell of the pushout, is followed
by `p`. -/
@[simp]
theorem cwComplexOfSubcomplex_map_inr {n : ℕ} (c : ↥(A.I n)ᶜ)
    (x : closedBall (0 : Fin n → ℝ) 1) :
    letI := h.cwComplexOfSubcomplex hg
    RelCWComplex.map n ((h.cwComplexOfSubcomplexCellEquiv hg n).symm (.inr c)) x =
      p (RelCWComplex.map n c.val x) := by
  refine (@cwComplexOfMapsToSkeletonLT_map_inr _ _ _ _ _ A.relCWComplex _ _ _ _ _ _ _
    h.subcomplex_relCWBaseInclusion _ (attachingMap_mem_skeletonLT hg) n
    ((A.relCWComplexCellEquiv n).symm c) x).trans ?_
  exact congrArg (fun e : PartialEquiv _ _ ↦ p (e x.val))
    ((A.map_relCWComplex n _).trans (by rw [Equiv.apply_symm_apply]))

/-- The open cells of the pushout coming from `N` are the images of the open cells of `N`. -/
@[simp]
theorem cwComplexOfSubcomplex_openCell_inl {n : ℕ} (c : cell (univ : Set N) n) :
    letI := h.cwComplexOfSubcomplex hg
    openCell n ((h.cwComplexOfSubcomplexCellEquiv hg n).symm (.inl c)) = q '' openCell n c := by
  let := h.cwComplexOfSubcomplex hg
  rw [openCell, openCell, image_image]
  exact image_congr fun x _ ↦ h.cwComplexOfSubcomplex_map_inl hg c x

/-- The open cells of the pushout coming from `M` are the images of the open cells of `M`. -/
@[simp]
theorem cwComplexOfSubcomplex_openCell_inr {n : ℕ} (c : ↥(A.I n)ᶜ) :
    letI := h.cwComplexOfSubcomplex hg
    openCell n ((h.cwComplexOfSubcomplexCellEquiv hg n).symm (.inr c)) =
      p '' openCell n c.val := by
  let := h.cwComplexOfSubcomplex hg
  rw [openCell, openCell, image_image]
  exact image_congr fun x hx ↦
    h.cwComplexOfSubcomplex_map_inr hg c ⟨x, ball_subset_closedBall hx⟩

/-- The skeleta of `N` are the traces on it of the skeleta of the pushout. -/
theorem mem_skeletonLT_cwComplexOfSubcomplex_iff {n : ℕ∞} {y : N} :
    haveI := h.t2Space_of_subcomplex
    letI := h.cwComplexOfSubcomplex hg
    q y ∈ skeletonLT (univ : Set P) n ↔ y ∈ skeletonLT (univ : Set N) n :=
  haveI := h.t2Space_of_subcomplex
  letI := h.cwComplexOfSubcomplex hg
  mem_skeletonLT_iff_of_map_eq (mapsTo_empty _ _) fun _ c ↦
    ⟨_, fun x _ ↦ (h.cwComplexOfSubcomplex_map_inl hg c x).symm⟩

/-- The image of `N` is a subcomplex of the pushout. -/
theorem exists_subcomplex_coe_eq_range_inr :
    letI := h.cwComplexOfSubcomplex hg
    ∃ B : CWComplex.Subcomplex (univ : Set P), (B : Set P) = range q :=
  haveI := h.t2Space_of_subcomplex
  letI := h.cwComplexOfSubcomplex hg
  ⟨rangeSubcomplex q _ (fun _ c x _ ↦ (h.cwComplexOfSubcomplex_map_inl hg c x).symm)
    (image_empty _), coe_rangeSubcomplex _ _ _ _⟩

/-- If the image of `A` in `N` is a subcomplex, then the image of `M` is a subcomplex of the
pushout. -/
theorem exists_subcomplex_coe_eq_range_inl {B : CWComplex.Subcomplex (univ : Set N)}
    (hB : range g = B) :
    letI := h.cwComplexOfSubcomplex hg
    ∃ A' : CWComplex.Subcomplex (univ : Set P), (A' : Set P) = range p := by
  have := h.t2Space_of_subcomplex
  let := h.cwComplexOfSubcomplex hg
  -- The image of `M` meets `N` in `B`.
  have hpB : q ⁻¹' range p = B := by
    rw [← hB]
    ext y
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨a, -, ha⟩ := (TopCat.inl_eq_inr_iff_of_isPushout h Subtype.val_injective x y).1 hx
      exact ⟨a, ha⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, h.w_apply a⟩
  have hclosed : IsClosed (range p) := by
    refine (TopCat.isClosed_iff_of_isPushout h _).2 ⟨?_, hpB ▸ B.closed⟩
    rw [preimage_range]
    exact isClosed_univ
  refine (RelCWComplex.Subcomplex.exists_coe_eq_base_union hclosed (subset_univ _) ?_).imp
    fun A' hA' ↦ hA'.trans (empty_union _)
  intro n c hc
  obtain ⟨c | c, rfl⟩ := (h.cwComplexOfSubcomplexCellEquiv hg n).symm.surjective c
  · -- An open cell of `N` meeting `M` meets the subcomplex `B`, so it lies in `B`.
    rw [cwComplexOfSubcomplex_openCell_inl] at hc ⊢
    obtain ⟨_, ⟨y, hy, rfl⟩, hyM⟩ := hc
    exact image_subset_iff.2 ((B.openCell_subset_of_mem
      ((B.mem_I_iff_of_mem_openCell hy).2 (hpB.subset hyM))).trans hpB.superset)
  · rw [cwComplexOfSubcomplex_openCell_inr]
    exact image_subset_range _ _

end CategoryTheory.IsPushout
